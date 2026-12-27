import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s32117 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408183) (lf 7674755355251759988778) (lf 155653)) (node (lf 10625756967207516225552) (lf 1080989264223535204) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691421881) (lf 139652608032832) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913153249393488019486) (lf 7969732104954111623176) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 221195) (lf 3449251) (lf 8781623065464292442182) (lf 221195)) (node (lf 11879637157) (lf 8855355975473992138780) (lf 11879637157) (lf 11879637157)) (node (lf 8486430125394151096454) (lf 8855464088253328293964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 6272568601973985820684) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456909) (lf 918833289358835764) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 1008900880974135340) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301381) (lf 114358336749576) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 792714905257377812) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1270031589472165898) (lf 1035937874518523976) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 12416639157) (lf 139650057027636) (lf 12416639157) (lf 12416639157)) (node (lf 8855446076609772716176) (lf 5682227753418909384712) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3211529) (lf 7674737332057157451802) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3293511) (lf 909831590682116158) (lf 1204359)) (node (lf 123708011454609) (lf 139653412601867) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033730115) (lf 918844280918343752) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 765686710423339016) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95118293082253) (lf 774704900767711243) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994466657705893576714) (lf 9150593952646429409308) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874309) (lf 1035953265466703958) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960227) (lf 720652913172807692) (lf 16040960227) (lf 16040960227))) (node (node (lf 14161207443) (lf 1080962875676033076) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 1144037462197927980) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989319) (lf 118756651761676) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 7010456384819777716246) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 1035940073541779532) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819341467) (lf 8855473082258443518004) (lf 12819341467) (lf 12819341467)) (node (lf 52232775721031) (lf 6124985639985762959368) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277077) (lf 8191246169420499304480) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 111063023288394) (lf 4630683653)) (node (lf 29140078338083) (lf 8855211860285916020764) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953832472922519257092) (lf 1080983770759037000) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976714764448) (lf 7305766411889671651336) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 647179) (lf 139648445939723) (lf 647179) (lf 647179)) (node (lf 1351106279510458404) (lf 8264952087519248678956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 972891882211819716) (lf 139653279334500) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941677) (lf 7969786150348663422988) (lf 1941677) (lf 1941677))) (node (node (lf 1482901) (lf 1026920777309929483) (lf 1482901) (lf 1482901)) (node (lf 1482931) (lf 9150404814656219037748) (lf 1482931) (lf 1482931)) (node (lf 53331750395977) (lf 108862389141536) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307046488) (lf 936849887629803542) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 8117414155484147122316) (lf 17046757462) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 1080983769551077430) (lf 12953559213) (lf 12953559213)) (node (lf 1777865) (lf 7010438362724686807048) (lf 1777865) (lf 1777865)) (node (lf 3522845) (lf 7674737337554715590692) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3539301) (lf 8191246189211708604484) (lf 581639)) (node (lf 125906229436549) (lf 8412535038512355262492) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369543813) (lf 1144046260170129480) (lf 15369543813) (lf 15369543813)) (node (lf 195719848296484) (lf 7674755336560062316552) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1695903) (lf 1035922479140667403) (lf 1695903) (lf 1695903)) (node (lf 8707709974640019669132) (lf 1144019870011621420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8043708269824413548682) (lf 1144050659827318880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 891789699013197836) (lf 16175194319) (lf 16175194319))) (node (node (lf 14564139159) (lf 1035933474257109003) (lf 14564139159) (lf 14564139159)) (node (lf 1499191) (lf 9150485879449511854132) (lf 1499191) (lf 1499191)) (node (lf 132506252353743) (lf 1507432) (lf 132506252353743) (lf 132506252353743)) (node (lf 140204243140798) (lf 999881587628425238) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14966595743) (lf 17047437451) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117039) (lf 9150485886046581620800) (lf 140200686117039) (lf 140200686117039)) (node (lf 990912328639266970) (lf 693629116385280008) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244331) (lf 7674737338654227218470) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286731) (lf 3375425) (lf 999900284157935664) (lf 286731)) (node (lf 12953329823) (lf 139653278367751) (lf 12953329823) (lf 12953329823)) (node (lf 106115691323553) (lf 9150593972437638709312) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862863) (lf 828753600028393480) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1269899) (lf 3187075) (lf 972888577166475338) (lf 1269899)) (node (lf 11879637129) (lf 1026906483659030556) (lf 11879637129) (lf 11879637129)) (node (lf 1646665) (lf 9150621000632472748108) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 6272586616372495335436) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879587985) (lf 119858848129076) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 1116987273641639980) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323533) (lf 82472767504396) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657386792259289136) (lf 7305793440084505690132) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 120407194837147) (lf 1080973869248479243) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515703) (lf 1080983769416859700) (lf 1515703) (lf 1515703)) (node (lf 14698569923) (lf 828739306377019400) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 747685506053357600) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3162443) (lf 891820490707484740) (lf 1335435)) (node (lf 2885984291) (lf 1117024658312331376) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 8486421118188385828936) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 7453277314084833198088) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112711552835717) (lf 900805696441352220) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611234467) (lf 9150611967044938924060) (lf 11611234467) (lf 11611234467)) (node (lf 57729259970569) (lf 1080990361923141718) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040878283) (lf 7305658327697637818380) (lf 16040878283) (lf 16040878283))) (node (node (lf 1220629) (lf 1116991671687872523) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 8855473077860397006892) (lf 12953460909) (lf 12953460909)) (node (lf 14027448519) (lf 12349243412) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 7305631311597431685142) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1279039888305586188) (lf 1117004865827602443) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819259547) (lf 1144046258827952180) (lf 12819259547) (lf 12819259547)) (node (lf 1540282755513507910) (lf 7453151213295266594824) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3227927) (lf 972865487422292000) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 999917876880851032) (lf 13221568645)) (node (lf 11611185315) (lf 7084360458003596869660) (lf 11611185315) (lf 11611185315)) (node (lf 13758931139) (lf 8486511190180933402696) (lf 13758931139) (lf 13758931139)) (node (lf 15504023779) (lf 855758702970912776) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187979) (lf 864785690750451723) (lf 1187979) (lf 1187979)) (node (lf 103915728511147) (lf 9150395803058917769260) (lf 103915728511147) (lf 103915728511147)) (node (lf 972891882211819656) (lf 1117024663613931632) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906676941) (lf 909828289194442764) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 1116992772206690358) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 8265006135112823734324) (lf 1466531) (lf 1466531)) (node (lf 62128917192777) (lf 12349390886) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905708208312) (lf 7305766419586253045782) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 4228128799) (lf 125358956118023) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 8855464076158700388406) (lf 12684992669) (lf 12684992669)) (node (lf 16711950553) (lf 7674521149379438624776) (lf 16711950553) (lf 16711950553)) (node (lf 3244321) (lf 936838889426518052) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3285391) (lf 936856481612562500) (lf 1630343)) (node (lf 56628540137507) (lf 9150449837458353291292) (lf 56628540137507) (lf 56628540137507)) (node (lf 56629748359235) (lf 1117004865827684428) (lf 56629748359235) (lf 56629748359235)) (node (lf 129757741859012) (lf 7969930263337716285448) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1140957193) (lf 1116987273641295883) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 8412616112101741101100) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 9150666049822886068324) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 999876090070286348) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14564139157) (lf 1116998270033264704) (lf 14564139157) (lf 14564139157)) (node (lf 170427993604118) (lf 8265060178308352278580) (lf 170427993604118) (lf 170427993604118)) (node (lf 132506252353741) (lf 130854635290686) (lf 132506252353741) (lf 132506252353741)) (node (lf 3187075) (lf 720660609754202138) (lf 3187075) (lf 3187075))) (node (node (lf 12819095703) (lf 1035951066443415563) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 8486421113790339317824) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 828750301493461000) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 7674755353052736733222) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3506497) (lf 7674737344151785357360) (lf 548899)) (node (lf 12953329821) (lf 1080990361923141639) (lf 12953329821) (lf 12953329821)) (node (lf 106115288670369) (lf 9150611986836148224064) (lf 106115288670369) (lf 106115288670369)) (node (lf 1144037465621479630) (lf 7674593206973476683784) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 24740957921293) (lf 85770966892555) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416589961) (lf 1008926173768187932) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 1144050658485141580) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498697) (lf 7453178237092054122508) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1543675923) (lf 1008905281637974068) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 1035947772606201900) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898083468) (lf 91268860657676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057660081) (lf 8191246162823429537812) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120407194820755) (lf 1117002668079775816) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526453) (lf 8486511179185817124916) (lf 12953526453) (lf 12953526453)) (node (lf 14832836805) (lf 7674476113383164837896) (lf 14832836805) (lf 14832836805)) (node (lf 3211535) (lf 891813892027105312) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3293515) (lf 107764488405060) (lf 1597603)) (node (lf 12013838499) (lf 139654620831864) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 1008916274136924232) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212113) (lf 855785093397463048) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 7527046280383705464964) (lf 1026906483658555403) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452195) (lf 1144040759659118620) (lf 11745452195) (lf 11745452195)) (node (lf 57730333745161) (lf 139654620708950) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857723248842) (lf 828755799320117260) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10537312403) (lf 139650056749067) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607917) (lf 1144046258291081260) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972619) (lf 10067181590) (lf 14966972619) (lf 14966972619)) (node (lf 17114783975) (lf 828753600967917590) (lf 17114783975) (lf 17114783975))) (node (node (lf 103914386186381) (lf 125353386082390) (lf 103914386186381) (lf 103914386186381)) (node (lf 104466222563482) (lf 8412580088802280210486) (lf 104466222563482) (lf 104466222563482)) (node (lf 53332287348809) (lf 666607518621007880) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 7969759141945038684196) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 7969876249829001691198) (lf 11074183301)) (node (lf 125906229436579) (lf 8264952078723155656732) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840344261) (lf 8486529204579442917448) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 7969876220142187741192) (lf 1892579) (lf 1892579))) (node (node (lf 1695889) (lf 94567060389932) (lf 1695889) (lf 1695889)) (node (lf 103915460059277) (lf 8412535047308448284716) (lf 103915460059277) (lf 103915460059277)) (node (lf 1486230763019452426) (lf 8855464099248444571744) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 62129856897103) (lf 7305766414088694906892) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10256777044239291965446) (lf 105562176667712) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 20669964308) (lf 9150449850652492824628) (lf 20669964308) (lf 20669964308)) (node (lf 101553310987325458780586000) (lf 11409358890) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1810621) (lf 882787997316579350) (lf 1810621) (lf 1810621))) (node (node (lf 6375596059) (lf 126458467762187) (lf 6375596059) (lf 6375596059)) (node (lf 1432179319744348190) (lf 1144046258962169910) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 121510733373595) (lf 5903651732698609958920) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 972878685722574886) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 999906876395864132) (lf 9740205138888510980100)) (node (lf 11745419427) (lf 8412616103305648078876) (lf 11745419427) (lf 11745419427)) (node (lf 56630687948871) (lf 1080983771027472460) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 972852293282758664) (lf 1892455) (lf 1892455))) (node (node (lf 2214731785) (lf 819754097556504628) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 1144024268058198060) (lf 4228243495) (lf 4228243495)) (node (lf 1495239061920104460) (lf 1144046262183395430) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17114718415) (lf 7305604288900155785236) (lf 17114718415) (lf 17114718415))) (node (node (lf 972865490509791368) (lf 109960223178824) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015642841255) (lf 9150503893848021368884) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085524113) (lf 13556842570) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293443) (lf 7305676349792728727578) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 1117015862219309152) (lf 1318945) (lf 1318945)) (node (lf 140200551833759) (lf 1035933474257289280) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101304989) (lf 7453205256490795139080) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 7305703380186586021930) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 909823888732012592) (lf 1204357)) (node (lf 123708011454621) (lf 1117019160485757030) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194036617376) (lf 1144040762075037760) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1144037465621381278) (lf 7305676339897124077576) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 81000833945388945089052676) (lf 9060401163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101166882275464) (lf 1117012564825276444) (lf 101166882275464) (lf 101166882275464)) (node (lf 57730333745223) (lf 17047437398) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642341) (lf 828750301761896460) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403094675) (lf 1026919677798285323) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 8412724198492798189612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449747535) (lf 104463000387596) (lf 7449747535) (lf 7449747535)) (node (lf 132507124760752) (lf 936830093333495828) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1286173) (lf 139651399639112) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 8486529193584326639668) (lf 16711688377) (lf 16711688377)) (node (lf 120960776290452) (lf 8781280757807751200776) (lf 120960776290452) (lf 120960776290452)) (node (lf 3326223) (lf 855771897110446112) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 999907981276201030) (lf 1409359877)) (node (lf 15235080355) (lf 7527046286976412385308) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 139651399204936) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 936849886690279432) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 385041) (lf 1080949681536499740) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 6715425585324827770924) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 139653010899040) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857051963562) (lf 7969759128750899150860) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10537312389) (lf 918834388602028086) (lf 10537312389) (lf 10537312389)) (node (lf 16174686353) (lf 981884786404933684) (lf 16174686353) (lf 16174686353)) (node (lf 16040845519) (lf 111061009776666) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 747680008495218710) (lf 2039929) (lf 2039929))) (node (node (lf 6936696433977169445004) (lf 126450683002891) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581245) (lf 1026920777310191670) (lf 1581245) (lf 1581245)) (node (lf 15101272265) (lf 6124994647185017716744) (lf 15101272265) (lf 15101272265)) (node (lf 3391773) (lf 7969786163542802956324) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3391845) (lf 909831585313407038) (lf 1105927)) (node (lf 12148056197) (lf 9150395794262824747036) (lf 12148056197) (lf 12148056197)) (node (lf 125907571875973) (lf 8855473093253559795784) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859747) (lf 7969885227341442498568) (lf 1859747) (lf 1859747))) (node (node (lf 1302663) (lf 1008900880973791243) (lf 1302663) (lf 1302663)) (node (lf 6936768500368374268044) (lf 981890283426283564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980291) (lf 9150621011627589025888) (lf 13758980291) (lf 13758980291)) (node (lf 13503521126143398363182) (lf 7453376395475658784780) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 100615985488019) (lf 1026926277217255488) (lf 100615985488019) (lf 100615985488019)) (node (lf 846777897163571364) (lf 981894682009731124) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123709085573325) (lf 13289062470) (lf 123709085573325) (lf 123709085573325)) (node (lf 140204310257855) (lf 891795196571336726) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 86441664369572614550798358) (lf 136354072559627) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114341567) (lf 8265042170506912530496) (lf 17114341567) (lf 17114341567)) (node (lf 120410684874907) (lf 7305604282303086018568) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 8191210143922015158310) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187977) (lf 3252619) (lf 7969930297422576746566) (lf 1187977)) (node (lf 15503581351) (lf 1144024266984456220) (lf 15503581351) (lf 15503581351)) (node (lf 113812943986883) (lf 8486511192379956658252) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029808136231) (lf 828743704692031500) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436088337) (lf 900818890580885556) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 8855355984270085161004) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 82472499068936) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762097385646) (lf 7305631310497920057364) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 972878685320413320) (lf 119860190339144) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9076653869361651925142) (lf 1026919677798563892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8265082710607389065360) (lf 130856380121176) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3449251) (lf 8191210137324945391642) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293661) (lf 1035953265466703883) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028272) (lf 1026940574693621824) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 720650714149552136) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 7969876238833885413418) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 972870984980430890) (lf 286725)) (node (lf 10805829789) (lf 1117018060974129252) (lf 10805829789) (lf 10805829789)) (node (lf 106115691421857) (lf 8412724209487914467392) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025195727) (lf 8191093033839028895752) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 352267) (lf 3473785) (lf 999907975907491910) (lf 352267)) (node (lf 12416508069) (lf 9150503880653881835548) (lf 12416508069) (lf 12416508069)) (node (lf 1035937878814244998) (lf 9150611993433217990732) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108016365720846534) (lf 7305586270103599759372) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14026940557) (lf 98965106901044) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 1026915279752052780) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323589) (lf 118756383326216) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792662138960) (lf 891813891221798932) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1270031589404983306) (lf 1035937872303685643) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953526455) (lf 1008926175378800692) (lf 12953526455) (lf 12953526455)) (node (lf 1794259) (lf 5903588682303826657288) (lf 1794259) (lf 1794259)) (node (lf 3227913) (lf 8191246166121964421146) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3342663) (lf 936853188446388286) (lf 1335431)) (node (lf 8265006124671624773776) (lf 139653412905062) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 981896882375196744) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 7010555456314998652936) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552868493) (lf 810733703893778460) (lf 112711552868493) (lf 112711552868493)) (node (lf 1342097980609806346) (lf 1144037461124186140) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 44535120437257) (lf 1080989262411497558) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960203) (lf 7305649320498383061004) (lf 16040960203) (lf 16040960203))) (node (node (lf 12013756563) (lf 1080962874132037643) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 8855464070661142249516) (lf 12953460911) (lf 12953460911)) (node (lf 7449731143) (lf 122055186694156) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7305604289999667413014) (lf 1859795) (lf 1859795))) (node (node (lf 1279039888305635348) (lf 1035940071326973963) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685041819) (lf 9150620987438333214772) (lf 12685041819) (lf 12685041819)) (node (lf 52232775720983) (lf 828743704423596040) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293461) (lf 891800694129475616) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 972891881070067792) (lf 9463472261)) (node (lf 55528894275619) (lf 9150359765465805717532) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342723) (lf 1117012567778066504) (lf 112713432342723) (lf 112713432342723)) (node (lf 1013431976714698912) (lf 7453340364479616499720) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 385055) (lf 810742494416699403) (lf 385055) (lf 385055)) (node (lf 1351106279510458380) (lf 8412526040109193527340) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7969930299079227113608) (lf 1080990369036763238) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175177957) (lf 792710507210866700) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537312389) (lf 1026920779927552054) (lf 10537312389) (lf 10537312389)) (node (lf 1499315) (lf 7379562419573154644020) (lf 1499315) (lf 1499315)) (node (lf 62127843418185) (lf 114359947362336) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905775325369) (lf 972878684648833046) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8117414157133615890572) (lf 123159932829703) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559197) (lf 1117012566570106934) (lf 12953559197) (lf 12953559197)) (node (lf 2040025) (lf 7231799291609604079624) (lf 2040025) (lf 2040025)) (node (lf 3490079) (lf 7969885242734605287460) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122439) (lf 3359079) (lf 891820485338775620) (lf 1122439)) (node (lf 8412526040113556504708) (lf 981890282352541724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1144050658216706120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727093284) (lf 7969903241739952013320) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1695919) (lf 1080958476085461003) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 7527172396562072010796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 8855473108646722584676) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 909804097522712588) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416458901) (lf 1080969472745799744) (lf 12416458901) (lf 12416458901)) (node (lf 34638307581975) (lf 1144024268595068980) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556937) (lf 15973417070) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203706269886) (lf 828750302701420570) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10671579287) (lf 1026943869403299936) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117023) (lf 1144024269400375360) (lf 140200686117023) (lf 140200686117023)) (node (lf 999919527894007962) (lf 6125039683181291503624) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 7969885243834116915238) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548875) (lf 3408193) (lf 7305766433879904206896) (lf 548875)) (node (lf 15100813471) (lf 139653278654564) (lf 15100813471) (lf 15100813471)) (node (lf 106115557171377) (lf 1144037463540105280) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202833862815) (lf 7231871349203642138632) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1400971) (lf 3219847) (lf 972891875701358672) (lf 1400971)) (node (lf 12416589989) (lf 1080949679992782876) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 1144040762880344140) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 828747003226963980) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14027071633) (lf 119858847449099) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 139649520156716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 84671790792716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107217) (lf 882786897804951572) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537361555) (lf 1117002666804314119) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 1117012566435889204) (lf 16711622839) (lf 16711622839)) (node (lf 14698569875) (lf 7231754255613330292744) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 765699904562872352) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3195211) (lf 909834889216999492) (lf 1597579)) (node (lf 2886000675) (lf 139654083960944) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 9150503904843137646664) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457250336) (lf 7674638242969750470664) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112711552966797) (lf 918820094950866972) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234467) (lf 1144039660147474460) (lf 11611234467) (lf 11611234467)) (node (lf 57730333810761) (lf 139653412601942) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040878251) (lf 7453232280287582666764) (lf 16040878251) (lf 16040878251))) (node (node (lf 29139004465171) (lf 1116991672963498036) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 9150620983040286703660) (lf 11879686289) (lf 11879686289)) (node (lf 14966989007) (lf 108861583835156) (lf 14966989007) (lf 14966989007)) (node (lf 17114800375) (lf 720658410730946582) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521223397525) (lf 14630838358) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819194011) (lf 1144050656874528820) (lf 12819194011) (lf 12819194011)) (node (lf 1540282755513507862) (lf 7674512142180183867400) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3277079) (lf 828753601907441700) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 118759604682840) (lf 10000375941)) (node (lf 12148056227) (lf 7527082315773431414812) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 8855446071655795523656) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 7305793433487435923464) (lf 1876195) (lf 1876195))) (node (node (lf 1187975) (lf 900814492534374444) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 1144013272941756460) (lf 97318390292621) (lf 97318390292621)) (node (lf 972891882211803272) (lf 139654084640880) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906676909) (lf 936849886958714892) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832447049751) (lf 139650190983179) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466515) (lf 8412580087702768582708) (lf 1466515) (lf 1466515)) (node (lf 53331750363153) (lf 11140923430) (lf 53331750363153) (lf 53331750363153)) (node (lf 16711876792) (lf 8191210135125922136086) (lf 16711876792) (lf 16711876792))) (node (node (lf 6375612447) (lf 125358956404836) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 9150611981338590085174) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 7969669054559328321544) (lf 16711885001) (lf 16711885001)) (node (lf 3277089) (lf 972867686445547556) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3309935) (lf 8191327254005001420868) (lf 1122313)) (node (lf 56628540203047) (lf 900805693153017884) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 139651667640396) (lf 47834058006599) (lf 47834058006599)) (node (lf 129757741858980) (lf 8191291192222633558024) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 8486403088396713525292) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 1144046262049177700) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 7305586274501646270484) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942537) (lf 139650862735424) (lf 14563942537) (lf 14563942537)) (node (lf 105015777091751) (lf 8412634130898297126964) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 13154189380) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 6272631660065350516762) (lf 3195139) (lf 3195139))) (node (node (lf 14966579351) (lf 1080987064931844192) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 9150503900445091135552) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 7010483398720960593928) (lf 14832853149) (lf 14832853149)) (node (lf 3506477) (lf 909818391173873702) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 7969885249331675054128) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 1080990363466727526) (lf 15100813469) (lf 15100813469)) (node (lf 869299194305118384) (lf 1144039662563393600) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1008928926708908190) (lf 7969741112153366380552) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 42333143965709) (lf 98965106622475) (lf 42333143965709) (lf 42333143965709)) (node (lf 828759099600830600) (lf 1026940572277702684) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852103) (lf 125358956118102) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642343) (lf 7674539165976971395084) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 1008905279020367883) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 1080983768879988780) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465227) (lf 93467883945996) (lf 5436465227) (lf 5436465227)) (node (lf 132507124990160) (lf 891794097059708948) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14698143899) (lf 139651399090183) (lf 14698143899) (lf 14698143899)) (node (lf 1515701) (lf 8855446060660679245876) (lf 1515701) (lf 1515701)) (node (lf 14564237461) (lf 7969624018563054534664) (lf 14564237461) (lf 14564237461)) (node (lf 3244303) (lf 909828290536620064) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 909835988728627270) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 139654620708875) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1035937872303800392) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179345) (lf 882806691161735176) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046286980976582794) (lf 1026906486276390940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433771) (lf 9150666010240467468316) (lf 1433771) (lf 1433771)) (node (lf 99135754527527676485877828) (lf 1026943874973335648) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 130857723248810) (lf 7010528436916257636364) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 12147925139) (lf 139650057461812) (lf 12147925139) (lf 12147925139)) (node (lf 132503030833297) (lf 1144050656337657900) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714443) (lf 93468823470106) (lf 16040714443) (lf 16040714443)) (node (lf 17114783927) (lf 7305658333195195957270) (lf 17114783927) (lf 17114783927))) (node (node (lf 121506572230797) (lf 125351037157387) (lf 121506572230797) (lf 121506572230797)) (node (lf 104466222497946) (lf 8855301946572114755638) (lf 104466222497946) (lf 104466222497946)) (node (lf 66526963769431) (lf 8781316786604770230280) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 8191120070829955956772) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 7674737351848366751806) (lf 13221666949)) (node (lf 12148121765) (lf 8412526031313100505116) (lf 12148121765) (lf 12148121765)) (node (lf 112713432342661) (lf 8855464086054305038408) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007363) (lf 882780300735184904) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302667) (lf 119858310512651) (lf 1302667) (lf 1302667)) (node (lf 103915728511141) (lf 9150404810258172526636) (lf 103915728511141) (lf 103915728511141)) (node (lf 120410416455883) (lf 9150612004428334268512) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856897071) (lf 855760901994168332) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546515) (lf 119859653435456) (lf 10671546515) (lf 10671546515)) (node (lf 169328347742228) (lf 1144019870548492340) (lf 169328347742228) (lf 169328347742228)) (node (lf 101553901283135817486237712) (lf 114361021104176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15839494332) (lf 7674737329858134196246) (lf 15839494332) (lf 15839494332))) (node (node (lf 4228112407) (lf 131956025982987) (lf 4228112407) (lf 4228112407)) (node (lf 12953575607) (lf 7527172407557188288576) (lf 12953575607) (lf 12953575607)) (node (lf 122610245066955) (lf 6125012661583527231496) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 999900283486847014) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989885118226438) (lf 3457393) (lf 1071964470836527172) (lf 1188989885118226438)) (node (lf 12282290339) (lf 8486403079600620503068) (lf 12282290339) (lf 12282290339)) (node (lf 98530627489893313900199942) (lf 1117012568046501964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616135) (lf 8781623031379431981064) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473609) (lf 864790093561856052) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 981896880496148524) (lf 7449468967) (lf 7449468967)) (node (lf 1495237412451287052) (lf 1144050660229972070) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17114718383) (lf 7674539170375017906196) (lf 17114718383) (lf 17114718383))) (node (node (lf 972878685320429716) (lf 119860189790215) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015642742935) (lf 1144026467618357300) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178546321) (lf 118761215164496) (lf 132505178546321) (lf 132505178546321)) (node (lf 3318163) (lf 7453250302382673575962) (lf 3318163) (lf 3318163))) (node (node (lf 35736342749213) (lf 139653010219104) (lf 35736342749213) (lf 35736342749213)) (node (lf 9371810785588483047582) (lf 1080969471202082880) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810637) (lf 7674566185375712411656) (lf 1810637) (lf 1810637)) (node (lf 3375413) (lf 7969786166841337839658) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 936845486496284720) (lf 1335429)) (node (lf 12953329809) (lf 1117019159478976523) (lf 12953329809) (lf 12953329809)) (node (lf 869298094524989600) (lf 9150666030031676768320) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1144036915530023070) (lf 7674611221371986198536) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 81000834017446539126980612) (lf 123154362793995) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166882259080) (lf 139652607737884) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933166964745) (lf 1026943867054456918) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454227529) (lf 7305631306099873546252) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12013707411) (lf 1026919680415924276) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 8486511174787770613804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5302214727) (lf 108861046964236) (lf 5302214727) (lf 5302214727)) (node (lf 132506990543024) (lf 972858890352525332) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 18143888236565) (lf 112159246434380) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 8855464075059188760628) (lf 16711688377) (lf 16711688377)) (node (lf 118761350267028) (lf 5534689829625983565832) (lf 118761350267028) (lf 118761350267028)) (node (lf 3178773) (lf 7969876233336327274528) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 108864000032838) (lf 2483101701)) (node (lf 15235113123) (lf 981879287236100124) (lf 15235113123) (lf 15235113123)) (node (lf 55530505150531) (lf 1008926176720977992) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890896033) (lf 972878683709308936) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 647185) (lf 1080949679992307723) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 7527082324569524437036) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013063) (lf 1035953273251348580) (lf 119311039013063) (lf 119311039013063)) (node (lf 1974509) (lf 8191120057635816423436) (lf 1974509) (lf 1974509))) (node (node (lf 12147990677) (lf 100061329932299) (lf 12147990677) (lf 12147990677)) (node (lf 132504104607889) (lf 8264961099116549947444) (lf 132504104607889) (lf 132504104607889)) (node (lf 1712209) (lf 90170691190816) (lf 1712209) (lf 1712209)) (node (lf 206716307046488) (lf 7305703369191469744150) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 8117288054694580748428) (lf 131950455947350) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548469) (lf 1035927976699150390) (lf 1548469) (lf 1548469)) (node (lf 16711950553) (lf 6272568599774962565128) (lf 16711950553) (lf 16711950553)) (node (lf 3440925) (lf 792723701350400036) (lf 3440925) (lf 3440925)))) (node (node (node (lf 73735) (lf 3424613) (lf 972881980096708670) (lf 73735)) (node (lf 15369412773) (lf 1144013271868014620) (lf 15369412773) (lf 15369412773)) (node (lf 15369609413) (lf 9150620998433449492552) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 8191246156226359771144) (lf 1876069) (lf 1876069))) (node (node (lf 1433735) (lf 1026915282100977708) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 8412580083304722071596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698520779) (lf 1144040764222521440) (lf 14698520779) (lf 14698520779)) (node (lf 1648378493358686254) (lf 7674737324360576057356) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 819742003734659206) (lf 1026926274868150283) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846777897163571348) (lf 8265042163909842763828) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 132505178595533) (lf 13960151120) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773386943) (lf 8781541974282720559126) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805829787) (lf 136354072715384) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 8412616123096857378880) (lf 106115691372719) (lf 106115691372719)) (node (lf 999920078253867210) (lf 7674539163777948139528) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 7674728331454972461094) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646729) (lf 3375481) (lf 936857581124190278) (lf 1646729)) (node (lf 15503646887) (lf 981896879422406684) (lf 15503646887) (lf 15503646887)) (node (lf 127007083520195) (lf 9150593979034708475980) (lf 127007083520195) (lf 127007083520195)) (node (lf 1612349146718330918) (lf 7305577262904345001996) (lf 1612349146718330918) (lf 1612349146718330918))) (node (node (lf 5436219409) (lf 900818886352863243) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 9150503889449974857772) (lf 12819243183) (lf 12819243183)) (node (lf 121509793849541) (lf 87970057289736) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 7674566191972782178324) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1035926877187522612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855378520966094717072) (lf 15972810856) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3482023) (lf 7305793443383040573466) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293649) (lf 1035953267949748324) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028256) (lf 1035947773948379200) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690001999) (lf 8781370829800298774536) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506485) (lf 7674737340853250474026) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 548869) (lf 3309887) (lf 891813893100847152) (lf 548869)) (node (lf 106113677910173) (lf 1117018059967332363) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389105) (lf 8486511185782886891584) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862875) (lf 738665112659066888) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 614411) (lf 3506553) (lf 1071965570348154950) (lf 614411)) (node (lf 11208532105) (lf 119857237114908) (lf 11208532105) (lf 11208532105)) (node (lf 1035941177416278150) (lf 1144039663368699980) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108016365720846502) (lf 675616916899020812) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10805715081) (lf 98961818288139) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 1035922479141011500) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 9127657480) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662138928) (lf 101165002719252) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 87421711769747) (lf 1035937874786959432) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526455) (lf 1026940573888315444) (lf 12953526455) (lf 12953526455)) (node (lf 1728707) (lf 6124949611188743929864) (lf 1728707) (lf 1728707)) (node (lf 3260681) (lf 891797395594592282) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3457353) (lf 972881985465417790) (lf 1597575)) (node (lf 1335331) (lf 1117024658043895920) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 8265060189303468556360) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 7231916385199915925512) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 95118293049477) (lf 810733698323546123) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 8486529180390187106332) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 1117018059967332438) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960171) (lf 7969732107153134878732) (lf 16040960171) (lf 16040960171))) (node (node (lf 14161240211) (lf 1080962875944468532) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 9150611975841031946284) (lf 16174686383) (lf 16174686383)) (node (lf 7449862223) (lf 9396092940) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 8191048005539336503318) (lf 1859763) (lf 1859763))) (node (node (lf 1279039888305635340) (lf 1080976069815566412) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12684976283) (lf 1144040761269731380) (lf 12684976283) (lf 12684976283)) (node (lf 48934106488855) (lf 7231790284410349322248) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 909815092638990368) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 114361558171728) (lf 10000343173)) (node (lf 55528894341157) (lf 1144008873821437980) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495683) (lf 139652608098376) (lf 13490495683) (lf 13490495683)) (node (lf 1013431976446263456) (lf 7674701293364533772296) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 647215) (lf 819749699241558060) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 8486313016404165951532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 936859236700815496) (lf 1117019166055792742) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177933) (lf 882806691430170636) (lf 16175177933) (lf 16175177933))) (node (node (lf 12147990677) (lf 1080963975187660854) (lf 12147990677) (lf 12147990677)) (node (lf 12282388643) (lf 7527136372163099492404) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192781) (lf 111061680865316) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712122584) (lf 999900282413105174) (lf 16712122584) (lf 16712122584))) (node (node (lf 2214846491) (lf 123159933149280) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 139652607950902) (lf 12685058221) (lf 12685058221)) (node (lf 136904298930377) (lf 7305586267904576503816) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178785) (lf 8191246171619522560036) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3457383) (lf 909834883848290372) (lf 1237127)) (node (lf 1368103) (lf 8412580074508629049372) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1026932871938097228) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 8191264170624869285896) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7600842271574581133446) (lf 1080958477897957420) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 981894681472860204) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921925) (lf 9150621013826612281444) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735783) (lf 936825695286984716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14563942549) (lf 1116998269764829248) (lf 14563942549) (lf 14563942549)) (node (lf 170428463505446) (lf 918833285802065972) (lf 170428463505446) (lf 170428463505446)) (node (lf 132505178579145) (lf 114361960628286) (lf 132505178579145) (lf 132505178579145)) (node (lf 1148553160883421374) (lf 7305631313796454940698) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819095707) (lf 1026943867054456843) (lf 12819095707) (lf 12819095707)) (node (lf 12819292335) (lf 981896881838325824) (lf 12819292335) (lf 12819292335)) (node (lf 15101305051) (lf 6272613635771236352008) (lf 15101305051) (lf 15101305051)) (node (lf 3391789) (lf 8191246172719034187814) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 7969876242132420296752) (lf 286739)) (node (lf 123708011454623) (lf 139653278367755) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171361) (lf 8486529200181396406336) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202699612367) (lf 7305658325498614562824) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1663115) (lf 3416479) (lf 999917871512141912) (lf 1663115)) (node (lf 11879620745) (lf 1116978477548617756) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964805) (lf 9150666036628746534988) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454243941) (lf 7010456379322219577356) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027202705) (lf 119858848161844) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 1008926174841929772) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 87970325725196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107185) (lf 7674737328758622568468) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14698127515) (lf 1117002667811340360) (lf 14698127515) (lf 14698127515)) (node (lf 16711622839) (lf 139652607934516) (lf 16711622839) (lf 16711622839)) (node (lf 14564352197) (lf 7305541231908302716936) (lf 14564352197) (lf 14564352197)) (node (lf 3244301) (lf 792721502327144480) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3244363) (lf 936856486981271620) (lf 1335443)) (node (lf 11208532131) (lf 139654083772427) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1144026468960534600) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738332016672) (lf 7969786148149640167432) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 6346382602072256233604) (lf 85770967367708) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417387) (lf 8855473069064303984668) (lf 1417387) (lf 1417387)) (node (lf 48933703852041) (lf 1117024657037197398) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040681643) (lf 747674510937079820) (lf 16040681643) (lf 16040681643))) (node (node (lf 29139004465157) (lf 139650056749063) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686381) (lf 1144040760732860460) (lf 16174686381) (lf 16174686381)) (node (lf 16040730831) (lf 12349259798) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 828752501456273430) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397517) (lf 14630871126) (lf 88521223397517) (lf 88521223397517)) (node (lf 12013887643) (lf 7379562420672666271798) (lf 12013887643) (lf 12013887643)) (node (lf 1540279456911376406) (lf 7969660047360073564168) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3293463) (lf 7305676355290286866468) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 122058139566174) (lf 11074117765)) (node (lf 15369281699) (lf 810733700605444124) (lf 15369281699) (lf 15369281699)) (node (lf 15369543875) (lf 9150593976835685220424) (lf 15369543875) (lf 15369543875)) (node (lf 15369789635) (lf 7453367386077380771848) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302673) (lf 900814488306286603) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 981884785868062764) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 139654621511800) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 101164465848332) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256632915856606773254) (lf 900825487650652224) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1482805) (lf 8486367063997741006900) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 12349423658) (lf 62127843385361) (lf 62127843385361)) (node (lf 1941725) (lf 7305793441184017317910) (lf 1941725) (lf 1941725))) (node (node (lf 2080595991) (lf 125358956118027) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211759) (lf 1144039661892304950) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610379350219) (lf 8191029983444245594120) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195173) (lf 891813892429758502) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188959098322862084) (lf 3342703) (lf 972885278631592004) (lf 1188959098322862084)) (node (lf 10846928735012479320070) (lf 981894680399118364) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687899719) (lf 1008926176989413452) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062975421309026468) (lf 936823496263729160) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 3288473613) (lf 139649519812619) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 8855337969871575646252) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920104516) (lf 1144050660095754340) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911055) (lf 675621314945531924) (lf 16040911055) (lf 16040911055))) (node (node (lf 14564139169) (lf 139650862153739) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091735) (lf 8486421107193269551156) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178579089) (lf 114362497499206) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227907) (lf 7305649328194964455450) (lf 3227907) (lf 3227907))) (node (node (lf 14966841503) (lf 1117015861950873696) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 1144026468423663680) (lf 17114325151) (lf 17114325151)) (node (lf 1843421) (lf 7231844327605877866504) (lf 1843421) (lf 1843421)) (node (lf 3522861) (lf 8191327237512327004198) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8191246178216592326704) (lf 1106053)) (node (lf 106113677893777) (lf 1080990361923141643) (lf 106113677893777) (lf 106113677893777)) (node (lf 869299194305118368) (lf 8855473088855513284672) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1144037465621479582) (lf 747672311913824264) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 42334217805837) (lf 105562176487435) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768164659336) (lf 1035947771532460060) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874311) (lf 131956025983062) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243913) (lf 6272613637970259607564) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812127763) (lf 1008905281906409524) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 1117012565899018284) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465223) (lf 96766418878476) (lf 5436465223) (lf 5436465223)) (node (lf 132507124990128) (lf 909808495569223700) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14698111123) (lf 139651399606344) (lf 14698111123) (lf 14698111123)) (node (lf 16711622837) (lf 9150593965840568942644) (lf 16711622837) (lf 16711622837)) (node (lf 14832672917) (lf 8190984947447971807240) (lf 14832672917) (lf 14832672917)) (node (lf 3260687) (lf 999900283084193824) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3391821) (lf 936857586492899398) (lf 1089541)) (node (lf 11476983971) (lf 139654620864632) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1080973869248593992) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179297) (lf 891813890416492552) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7527046286980775231620) (lf 1035913685262712860) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400995) (lf 1144046257217339420) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 1080987070501879904) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857723052202) (lf 7305676342096147333132) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1220755) (lf 864791193073483830) (lf 1220755) (lf 1220755)) (node (lf 12953460881) (lf 7084369478396991160372) (lf 12953460881) (lf 12953460881)) (node (lf 14966972615) (lf 12349292570) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 7969741119849947774998) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223348365) (lf 125353654517846) (lf 88521223348365) (lf 88521223348365)) (node (lf 103366039781530) (lf 981894682143948854) (lf 103366039781530) (lf 103366039781530)) (node (lf 66526426882121) (lf 5682272789415183171592) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 765702103586127908) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 7969885257028256448574) (lf 13221798021)) (node (lf 11611185285) (lf 8486313007608072929308) (lf 11611185285) (lf 11611185285)) (node (lf 15369576645) (lf 9150611991234194735176) (lf 15369576645) (lf 15369576645)) (node (lf 15504007331) (lf 8781532959386884407304) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433739) (lf 119858311290924) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 7379562415175108132908) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 1144039664710877280) (lf 13893214411) (lf 13893214411)) (node (lf 13503521126143398363182) (lf 7305793435686459179020) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12282159251) (lf 119859652853771) (lf 12282159251) (lf 12282159251)) (node (lf 169328347742228) (lf 7527172400960118521908) (lf 169328347742228) (lf 169328347742228)) (node (lf 101553901350691461298487312) (lf 11812012080) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140204310388959) (lf 7969885235038023893014) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596055) (lf 131956026204272) (lf 6375596055) (lf 6375596055)) (node (lf 12953575599) (lf 900825484362317888) (lf 12953575599) (lf 12953575599)) (node (lf 122610245066907) (lf 6493947543058389352456) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 101166210678822) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122437) (lf 3482023) (lf 7969903275824812474438) (lf 1122437)) (node (lf 15503515811) (lf 8855337961075482624028) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 139652608131148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616103) (lf 999873891047030792) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957257) (lf 864790088797028363) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 8265060173910305767468) (lf 7449600047) (lf 7449600047)) (node (lf 1495239061920055308) (lf 1144050660901060720) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203773452495) (lf 693635713455046676) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972878684649324680) (lf 119860190306376) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 7010591510958326464662) (lf 119858847727668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353681) (lf 122059750096976) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326211) (lf 891813891624452122) (lf 3326211) (lf 3326211))) (node (node (lf 53330676293663) (lf 139653009899531) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 139650862334016) (lf 1581121) (lf 1581121)) (node (lf 1810589) (lf 7969714090555602108424) (lf 1810589) (lf 1810589)) (node (lf 3391797) (lf 792726999885283370) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 972874283515314224) (lf 1597573)) (node (lf 15100813457) (lf 1117019160754192486) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 1144046259633258560) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 7969759126551875895304) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743109) (lf 126452897726475) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400875) (lf 8412724189696705167388) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 1117015860944044118) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 7674566187574735667212) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 1035926879402246196) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 8855446056262632734764) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 111060070252556) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 999880488116797460) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 1008918475777507404) (lf 18143888236557) (lf 18143888236557)) (node (lf 2039993) (lf 9150611980239078457396) (lf 2039993) (lf 2039993)) (node (lf 120960373522580) (lf 5682263782215928414216) (lf 120960373522580) (lf 120960373522580)) (node (lf 3195157) (lf 882793494874718240) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 1071965575314260038) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 8412490002516081475612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 1026940575230492744) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709622460577) (lf 999900281473581064) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 253963) (lf 1116978478555529244) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 810742496698466348) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 1080989269525135460) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941733) (lf 765688909446594572) (lf 1941733) (lf 1941733))) (node (node (lf 1286293) (lf 1008906381149601846) (lf 1286293) (lf 1286293)) (node (lf 8855301943827497320592) (lf 8412535051706494795828) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843434573) (lf 91270202834976) (lf 62127843434573) (lf 62127843434573)) (node (lf 25233924200) (lf 855785094336987158) (lf 25233924200) (lf 25233924200))) (node (node (lf 8117414157133615939732) (lf 136348502523990) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548461) (lf 1008926175513018422) (lf 1548461) (lf 1548461)) (node (lf 1843417) (lf 6493929528659879837704) (lf 1843417) (lf 1843417)) (node (lf 3473693) (lf 855785095276511268) (lf 3473693) (lf 3473693)))) (node (node (node (lf 188423) (lf 3457381) (lf 7674737355146901635140) (lf 188423)) (node (lf 15369281669) (lf 981884784794320924) (lf 15369281669) (lf 15369281669)) (node (lf 13758931077) (lf 1144040762611908680) (lf 13758931077) (lf 13758931077)) (node (lf 195720049893444) (lf 891787499989942280) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 1695879) (lf 1026915279751708683) (lf 1695879) (lf 1695879)) (node (lf 8707655931444491223180) (lf 8486367059599694495788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698537163) (lf 9150666047623862812768) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 7969885229540465754124) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805764233) (lf 1026926277485690944) (lf 10805764233) (lf 10805764233)) (node (lf 828761849185206420) (lf 8486403092794760036404) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085573321) (lf 14497022040) (lf 123709085573321) (lf 123709085573321)) (node (lf 140204243271902) (lf 936831192845123606) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10805829783) (lf 17047437447) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 8486403099391829803072) (lf 106115691372703) (lf 106115691372703)) (node (lf 999920078253867162) (lf 7969687068957837836296) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162411) (lf 7969876236634862157862) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3408249) (lf 8191327255104513048646) (lf 1138699)) (node (lf 127005875298467) (lf 8412634117704157593628) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486189767) (lf 1144037464345411660) (lf 127007486189767) (lf 127007486189767)) (node (lf 1612345848116068390) (lf 666609717644263436) (lf 1612345848116068390) (lf 1612345848116068390))) (node (node (lf 9731940489) (lf 918833289090400308) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 1144026467081486380) (lf 16040468655) (lf 16040468655)) (node (lf 112713566560397) (lf 12349145096) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 720657311219318804) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10404098780955983101962) (lf 1026930675263766600) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651826838) (lf 1080962874132316212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609906966672) (lf 5460866824533992112136) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3547567) (lf 7969876230037792391194) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796176) (lf 1080989263955099748) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1441187619047604256) (lf 1080983770222166080) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690001951) (lf 7231862342004387381256) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522869) (lf 7969885246033140170794) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155659) (lf 3350935) (lf 909828291610361904) (lf 155659)) (node (lf 123705863954589) (lf 1117018061242564708) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389089) (lf 8855446067257749012544) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195679) (lf 6494001586253917896712) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1155211) (lf 3539321) (lf 936859780147445834) (lf 1155211)) (node (lf 12416589991) (lf 1008892084881113116) (lf 12416589991) (lf 12416589991)) (node (lf 1035941177349128326) (lf 8855473095452583051340) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071983720075411622) (lf 6125012663782550487052) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14026940553) (lf 119858847449095) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 1080958476085805100) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301325) (lf 81373255860236) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657386792661942320) (lf 855765300040679444) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10671595675) (lf 1080973870792310856) (lf 10671595675) (lf 10671595675)) (node (lf 136902151184567) (lf 1035947773143072820) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728659) (lf 6493884492663606050824) (lf 1728659) (lf 1728659)) (node (lf 3293449) (lf 738678306798600224) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3490121) (lf 104465953521726) (lf 1204363)) (node (lf 2617548835) (lf 1117024657037197323) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 8412634141893413404744) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 7305703361494888349704) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112710479093893) (lf 810733704162213916) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745468587) (lf 8855464061865049227292) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 139653278367830) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906463915) (lf 738667311682322444) (lf 15906463915) (lf 15906463915))) (node (node (lf 7748434236364146507923) (lf 1116991672695062580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 1144039661221216300) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027448523) (lf 130851279847436) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 828750302432985110) (lf 1728691) (lf 1728691))) (node (node (lf 1279038238836817932) (lf 1117004866834595916) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819259563) (lf 9150666023434607001652) (lf 12819259563) (lf 12819259563)) (node (lf 52232641372183) (lf 7305577260705321746440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 936836690403262496) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 1071971072872398928) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 6715425576528734748700) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 8412724213885960978504) (lf 125907571876035) (lf 125907571876035)) (node (lf 1013430876934635680) (lf 8191210127429340741640) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 81605370723245044590002182) (lf 864785695515344940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 8855247897879028072492) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 972888033719779464) (lf 139653413552230) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177901) (lf 891813890684928012) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147925125) (lf 1080963973643681803) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 981890283963154484) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418129) (lf 11006705700) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712122552) (lf 101165136936982) (lf 16712122552) (lf 16712122552))) (node (node (lf 2214846487) (lf 123159932829707) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 8412724203990356328502) (lf 12685058205) (lf 12685058205)) (node (lf 15101272265) (lf 7453160220494521352200) (lf 15101272265) (lf 15101272265)) (node (lf 3211553) (lf 891802893152731172) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3211631) (lf 7969930296323065118788) (lf 1368199)) (node (lf 30239724199971) (lf 8486367050803601473564) (lf 30239724199971) (lf 30239724199971)) (node (lf 47833655337027) (lf 1035940071327055948) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307497435301) (lf 909801898499457032) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187857) (lf 1116987274648551468) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 8265042159511796252716) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921869) (lf 1144040764490956900) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735759) (lf 972854492306014220) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14563844233) (lf 1116998268757737483) (lf 14563844233) (lf 14563844233)) (node (lf 170428463505430) (lf 981896881033019444) (lf 170428463505430) (lf 170428463505430)) (node (lf 114912724066449) (lf 12751536190) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162371) (lf 7674566195271317061658) (lf 3162371) (lf 3162371))) (node (node (lf 14966579355) (lf 1035951068658057312) (lf 14966579355) (lf 14966579355)) (node (lf 12819292319) (lf 8412634137495366893632) (lf 12819292319) (lf 12819292319)) (node (lf 1810651) (lf 6493974564656153624584) (lf 1810651) (lf 1810651)) (node (lf 3440941) (lf 891803992664358950) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3473729) (lf 882802290967740464) (lf 548883)) (node (lf 10805813393) (lf 139653278687332) (lf 10805813393) (lf 10805813393)) (node (lf 106115557105825) (lf 8855464081656258527296) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202699612319) (lf 7453232278088559411208) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1155085) (lf 3383707) (lf 1071975465952804952) (lf 1155085)) (node (lf 12416491657) (lf 139648446414876) (lf 12416491657) (lf 12416491657)) (node (lf 57729259987013) (lf 1144046260438564940) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 7305604284502109274124) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 1008905279020367879) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 1026940573351444524) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 90169349013516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507191877809) (lf 7969885233938512265236) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671579283) (lf 1117002666804314123) (lf 10671579283) (lf 10671579283)) (node (lf 12953526453) (lf 8412724202890844700724) (lf 12953526453) (lf 12953526453)) (node (lf 14161584277) (lf 7453115184498247565320) (lf 14161584277) (lf 14161584277)) (node (lf 3162383) (lf 882806692772347936) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3260747) (lf 972885284000301124) (lf 1597587)) (node (lf 11476967587) (lf 139654083993712) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 119860189904968) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401054597152) (lf 792708308187611144) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 7526974222789667537028) (lf 1008892087498440732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452195) (lf 9150620974244193681436) (lf 11745452195) (lf 11745452195)) (node (lf 57729796874249) (lf 139654083772502) (lf 57729796874249) (lf 57729796874249)) (node (lf 15235375275) (lf 6494019602851450667020) (lf 15235375275) (lf 15235375275))) (node (node (lf 1243008891726479364) (lf 139650057429044) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106114751766673) (lf 9150666019036560490540) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893198023) (lf 114359276273686) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 7305649325995941199894) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682651) (lf 123154362794070) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466222563498) (lf 981890284097372214) (lf 104466222563498) (lf 104466222563498)) (node (lf 1777753) (lf 8191020976244990836744) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 7453250307880231714852) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 130854232637544) (lf 13221601413)) (node (lf 125905692565667) (lf 981883685282676764) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758963909) (lf 1144037464076976200) (lf 13758963909) (lf 13758963909)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433745) (lf 918828887084204043) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 8264961094718503436332) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175202411205714526218) (lf 8486529217773582450784) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 1071957875780075532) (lf 1957999) (lf 1957999))) (node (node (lf 10256777031044682629126) (lf 918839886160166976) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 20669964324) (lf 8855301945472603127860) (lf 20669964324) (lf 20669964324)) (node (lf 62128917192721) (lf 111062083518506) (lf 62128917192721) (lf 62128917192721)) (node (lf 1941693) (lf 7969876227838769135638) (lf 1941693) (lf 1941693))) (node (node (lf 4228112411) (lf 125358956437604) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211743) (lf 8855473083357955145782) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610379350171) (lf 675614717875765256) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309861) (lf 936849888703545382) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205138888510980100) (lf 3408241) (lf 8781623064364780814404) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 8265042150715703230492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687883331) (lf 1026940575498928204) (lf 56630687883331) (lf 56630687883331)) (node (lf 129757741613220) (lf 8191327221019652587528) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 5435957261) (lf 819754097288069172) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 9150485875051465343020) (lf 4228243499) (lf 4228243499)) (node (lf 12248998395249496195084) (lf 9150666050922397696102) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040911023) (lf 828747003763834900) (lf 16040911023) (lf 16040911023))) (node (node (lf 828750302433935496) (lf 918844284206678088) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802505339063) (lf 8855355988668131672116) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353737) (lf 13288407110) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260675) (lf 7305658335394219212826) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104918) (lf 1117015860944044043) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833775) (lf 1026926274868330560) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305037) (lf 7305631303900850290696) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 972868785957175334) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 891809490222497840) (lf 1138821)) (node (lf 123705863938193) (lf 1080990363735162982) (lf 123705863938193) (lf 123705863938193)) (node (lf 869299194305052832) (lf 9150620994035402981440) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9371954918371161129118) (lf 6494019600652427411464) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 80999653353768227677749252) (lf 109960223064075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166211170440) (lf 1080983767806246940) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453641) (lf 136354072559702) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 6493974566855176880140) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10134659219) (lf 1026919680147488820) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 139652607868972) (lf 62125695672337) (lf 62125695672337)) (node (lf 6376005711) (lf 12349177868) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919390896) (lf 7969930269934786052116) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8043492070650799079562) (lf 139651399090187) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581241) (lf 1144037462734798900) (lf 1581241) (lf 1581241)) (node (lf 120960776290500) (lf 630578721601978376) (lf 120960776290500) (lf 120960776290500)) (node (lf 3293455) (lf 101165808025632) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3440973) (lf 972886383511928902) (lf 872488965)) (node (lf 12013854883) (lf 6641602571436743295004) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1117002666804428872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 909828288926007304) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 139275) (lf 1035913683047514123) (lf 139275) (lf 139275)) (node (lf 1417261) (lf 1144050655263916060) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 1117015867520909408) (lf 119310502125765) (lf 119310502125765)) (node (lf 129757540335786) (lf 7453250294686092181516) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10537312403) (lf 900819990092513334) (lf 10537312403) (lf 10537312403)) (node (lf 16174817457) (lf 819754093999734836) (lf 16174817457) (lf 16174817457)) (node (lf 16040714439) (lf 108861986488346) (lf 16040714439) (lf 16040714439)) (node (lf 1144050661371723958) (lf 8191102048734865047574) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 103914654638221) (lf 126452897726550) (lf 103914654638221) (lf 103914654638221)) (node (lf 104465551409306) (lf 8412634131997808754742) (lf 104465551409306) (lf 104465551409306)) (node (lf 66526963769417) (lf 5903633718300100444168) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326235) (lf 7305703376888051138596) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 891817186803892286) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 8855247889082935050268) (lf 15369347237) (lf 15369347237)) (node (lf 13490495621) (lf 1144039663100264520) (lf 13490495621) (lf 13490495621)) (node (lf 1859779) (lf 7674737322161552801800) (lf 1859779) (lf 1859779))) (node (node (lf 1695883) (lf 1008900883591462956) (lf 1695883) (lf 1695883)) (node (lf 103915460010125) (lf 7527136367765052981292) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410282221763) (lf 8855473106447699329120) (lf 120410282221763) (lf 120410282221763)) (node (lf 1648379043718479918) (lf 882782499758440460) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 12282224791) (lf 1008911878707740736) (lf 12282224791) (lf 12282224791)) (node (lf 103916265447573) (lf 900818887292551220) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912858317001) (lf 13154844740) (lf 114912858317001) (lf 114912858317001)) (node (lf 140204310388927) (lf 8191246163922941165590) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375858207) (lf 136354072682616) (lf 6375858207) (lf 6375858207)) (node (lf 12953575583) (lf 981894682815037504) (lf 12953575583) (lf 12953575583)) (node (lf 122610245001371) (lf 828747002958528520) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 1071957877524906022) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13490004101) (lf 3539313) (lf 909835983359918150) (lf 13490004101)) (node (lf 12282355879) (lf 9150485866255372320796) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768159698950) (lf 8412724216084984234060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 1071931485487693832) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 864790093830291508) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 8412634126500250615852) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 76974940848136) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 828750302298767380) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972878685320429704) (lf 119860189790219) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653869361651925158) (lf 1008905279020646452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609906966728) (lf 13959495760) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3350935) (lf 909828290133966874) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732817) (lf 1035953267681312868) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356162593) (lf 1008926176184107072) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832738461) (lf 8191075019440519381000) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 891813892698193962) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 891817192172601406) (lf 1138823)) (node (lf 15101075617) (lf 139653412872294) (lf 15101075617) (lf 15101075617)) (node (lf 4765294659) (lf 1144050657679835200) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 8191120055436793167880) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112709673787525) (lf 131950455947275) (lf 112709673787525) (lf 112709673787525)) (node (lf 10994466657705893576714) (lf 8855446047466539712540) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933703852101) (lf 139653009899606) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642313) (lf 8191075021639542636556) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403111059) (lf 1035926877187244043) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 9150593961442522431532) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731147) (lf 114358605185036) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 1071938082557460500) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 1026932871938015243) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819341483) (lf 1144039661758087220) (lf 12819341483) (lf 12819341483)) (node (lf 120960776175764) (lf 5903624711100845686792) (lf 120960776175764) (lf 120960776175764)) (node (lf 3227925) (lf 7969885240535582031904) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 936859785516154954) (lf 2483200005)) (node (lf 1351717) (lf 8486276978811053899804) (lf 1351717) (lf 1351717)) (node (lf 55530505150469) (lf 1035947774485250120) (lf 55530505150469) (lf 55530505150469)) (node (lf 1013431976714764496) (lf 101164197412872) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 385035) (lf 1116978477548142603) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 981883686356418604) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 1117018066544164964) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941709) (lf 7305703363693911605260) (lf 1941709) (lf 1941709))) (node (node (lf 1220741) (lf 1008906378532012043) (lf 1220741) (lf 1220741)) (node (lf 12282405043) (lf 8855256909476329340980) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 12349341728) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924184) (lf 891813891356016662) (lf 25233924184) (lf 25233924184))) (node (node (lf 8117414157133615939724) (lf 136348770959446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548445) (lf 1026940574022533174) (lf 1548445) (lf 1548445)) (node (lf 16711885001) (lf 828744803935240200) (lf 16711885001) (lf 16711885001)) (node (lf 3490077) (lf 101166076461092) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3506533) (lf 7969885260326791331908) (lf 319495)) (node (lf 125905692565637) (lf 8264961085922410414108) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 9150666034429723279432) (lf 125907840311429) (lf 125907840311429)) (node (lf 195720049893412) (lf 8781541966586139164680) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 1433759) (lf 1035922481355735084) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486540) (lf 9150449846254446313516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504387) (lf 1144046261780742240) (lf 14698504387) (lf 14698504387)) (node (lf 17114734831) (lf 8191246158425383026700) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563942551) (lf 1035933476472012864) (lf 14563942551) (lf 14563942551)) (node (lf 846776247694688404) (lf 8855337974269622157364) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 132505178595529) (lf 14899675230) (lf 132505178595529) (lf 132505178595529)) (node (lf 140204243271870) (lf 972859989864153110) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12819112095) (lf 17047437323) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117047) (lf 8855337980866691924032) (lf 140200686117047) (lf 140200686117047)) (node (lf 999920078253801626) (lf 8191047997842755108872) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 882796793409601574) (lf 3195179) (lf 3195179)))) (node (node (node (lf 106507) (lf 3424633) (lf 972886378143219782) (lf 106507)) (node (lf 8486322024707295297670) (lf 8486421093999130017820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927851487757353094) (lf 8486529206778466173004) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143526599) (lf 5682272791614206427148) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715085) (lf 918833285130780683) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 119858310856748) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849485) (lf 108860778528776) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856716849) (lf 747678908983590932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10404098780955983101962) (lf 1026930672914726923) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653868811560468630) (lf 1116991671688151092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855446076609906933904) (lf 5534653800828964536328) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3178761) (lf 7453376403172240179226) (lf 3178761) (lf 3178761))) (node (node (lf 10625756950164884652048) (lf 1080989262411497483) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 175926222913568) (lf 1117012567241195584) (lf 175926222913568) (lf 175926222913568)) (node (lf 1576312652513787934) (lf 7674584199774221926408) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3359031) (lf 891806191687614506) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p32117 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fa0c1c081030511d60308474812f01fc04b447380c211ca23bc06108ed06060408180829f01740a7415180ba05420a6c05d0299133e04284ce813301fc04c485b8a8a13b2151c0830545134604284d0908b220442248559102216a41ac88d10691f9644687e48f7322343dc476d90f21db23cfc8790f3d20a6444915e8ecf22243b34815911220a2409c81510251ff640a87fc8fdb20543f647c1902a1f020ecc85503b1214e42a8852908f2154423483b90aa20ea413c855104d1efe42a87be90bb21d4432483990ea20e2412c8751049212e43a885c9093223c4314807900e21b2420c80710951f3e40388408f9b212443547cb90921f3a3e1c8690f951dae445876a8eeb222c3e641d98f860762009c77500251dc63b880128edf1dbc009476d8eda004a3b5c76b00251d9e3b38012a237017c88d420f8bea083a0bec1c502f943d61dd90f489c3023427040b5810e02d2058c087016109fe033827e890301a4240415b80ca056a057c087015d02b604380ac8167021c059509b8112426a0cbc089032d120e0348482890b01a424250c9885a432211ac06704694616326843682fb0204089819b02f9460e32b8032a2931fe43f4c8750fd106ee0799148837306ec3a881b8a17f18dc85f406d80b601b2243c069090d460631a81e10c3145fe1de83b2a2fb1b7c3b1517b821615ea402c849100945e63a88412a2af1c7c3b04833900e20ca3d8c8890f611f6600991570fb145de088814ca2eb0464019517383ba03923efc155024d1e563ef82a286330afc076831884df017c13740c78f2a031a8b8c5c70c8d45be086852901c945b6086916b8a5603928b4c32301c9459e19280e48f4321a43d0481990321dfa8b2c877102a204c1ff513387120dda88dc2ed223520ae40d881d911620aa3c9c08b05ee0392199c33301c91e3e0639133029d01c6063878f0f26222443c877f103a11cc0028070a2c714ac30d47ad86c61eb241fc03701351f863c187e08aa720fc2a947998f32031a8b0c05b029d457e3c780c6a23b4474137513b80b644ea039c05b00e544ee01d806ca24703c417387ad80b61eb442487d904da003400191228f5b016c3c387ad22751f8e42487e2902f21e440b4823900e208a3c8c791018d457617e8712a2b745641ff429f81060a7a89fc08702020b5489f515990fe20323b9c7731081455e4248770a2ab1604314487f910221fa3cbc797018d454e2b48716a2a31a3c85141b581fe06d28a7c52d01c9449e18682988eef03f43bb42a185421f7e06391270fbd1f7644487dc8fab21e43ea514d8f921e0e43c8782a293017c8a4514b869e441e883873ca29300e4036478b91161e2a3f7c7ef063544fe02680ac8fa7020c02f822b227e0a843e9888b0fbd21ce02f913e8fa303b415f831a8eef021c02180ac8ee7031c3bb87988ed31f443ec87690ee61dfc4108872a28f1e4c063487390e601c28a2c0c708ea1e4c8a1c879103945063ec8849104144fe115826ea27b108c2d38476a27701b4000814ca273023489bc52701c944d689980c6a26344c406347a990f21ea2899c7a910f21e4a898c79521a205323f8c7730fe121ce0028474836b021c0da88728f4b22243d2512f80ba00ec078911980da031c88c877e8f6b21a43da512d896a118a895c8890fa11ece44587b29033222440c5129818e1ecc893c88b0f2144963e281fe8faf03dc0fe80c722321f123d5c7ab10d21f5a891c14d00da44863d288890efd1e76445879ca23f1dcc3ec511d8fb2031c3b98796a23708ac136431986321fbe06387ef223322243c74873809602b23bdc77b10e5445e29a861aa22b1b943af51138b6e152434f90e2a223113c401c5f30b2d1df63be88029eb73d6c79986751eb1443e395910d87321d1a885c5bf0e8944260948170a20f21f43fac88d0fe91de643f8779101a0fe2882c30d07f1440e0858222a20311b42d450ffa19600ca87ec3fb06ce202640487ff911e1ffa87dc1f907f5083e107813d037943e61dd90f88fef1fdc1fd8779101943e61c990f4a1ef01ec26450f5868205041ad50f38bd21d4a878c72b0ebd43be10c86469087223c42150ed8f7643ae44087f6864f0cec19380e4a1d30f0c3a950e78be61b2422d850aa1cb1afc2f484db0a15438e39d90e18c4e160643f8881109d15de2bb80d10b01437e334874d0b2d08c6118822f076943761ec83b0a15b10b48564c7f98fe436e86d868d0d32322286dcc8d0d1e321a63fcc8319021a4c63f50d9a1b239a424a8e58a1b3434c73684991cad435e1de83b4a1ab0f043a950d38956124c72e447f80d211fa868c8690f55433e1dd834106b1433606b80dd0065432e11882330e514326034852f08fd431e3958610a18b1c4c38d82fd218714e407250c18bde143285fc52b217b078430950bb8bde144285cc0cb01b2088a85bc5c50e9542d6295857ea167037c111440f881e42c6084833ca15f0bf437c50ad811a14bc27050ab8c761d4a854c6310ea50986046842704c118562948069096a109424046118c2a0384308426189ee149c270425184c2094401950a7878642962fb8752a1471cf4850c65f213f21f442cc88d10b142762ae857101c9426e0928196a13316142c3803285ff0c543844235846a0bfc13f50978b6215048485095862a0b02849c5430a9231ea848c46d0965) (ReplayFast.packedGroup 6 0x206640c8472a4e71ae435f84e0a37f07348df5271a2421e328ddc0e9006e46d431b8579033246ea180c08b06020392937c6bf0d6549b63b587808f1f01743c7526b84560a7a934c0550065499e32987350e51499619783c10d9a028c16f523f83c6047c0ad51358a5e48fa0a8c1c7226a054219fc33f078e0d6a88fc09509ea447c0d35263820202c2930d0eb1019497e1e98343075d49762fb80ab0385496e29c90aea47b087c2f6923ca4b3216432f525787321d2a92ac5ed0ea5494e2f68596a4a31cbc3a3524f8f722132926c7230cd1492e2c19110a4930c041f952478b06165a922c5bb2469490e35d8752a483040c2be523f885a120291ec6470c82106c8d78414a4771b0c38d5239820602c291bc7fd069d48d62f385830b3148ce1a083b4a463216432e522f8b061672916c07f01064842915c18d038148a622d859ca44f0cdc38a522588aa167a862c1090c7e078486252238ade191a510c45b0cd90e3e1c78a20a4430ab486b521f8bf2177290ec64b0d61483e10c841493f317a44fc49618bd6258250dc07b099527a6442873e93730cdc20d49838872197248fc64f0c9a00ca470c5b30e7d0cce2c185da86430c841994403877a1d4a1c7c91f071e27a490784030e3e23824b0c18d0bb9238636f875c8807247c1c789e9241e23844c1876107961aec3a989b90c8618fc0f884030b5e16ec4b08a1b24371cfc4e8d15907f526e648f838f13d2483c4c1875d0dce1ba43b088e1113a01f42ba80e503ca17744e849a3842e081c07249838e56286c4dc891f071e27a490788e1243215bc4d18983106e16d48f852198b7a18fa90bc5b50e7d268e042807f0a7615a427889a2a42b05141af5213827a1662908c3150585483e30289d0923f0e3c4f488e1123e27428fec39f0ea5285641e87ed058927e626d85da923f0e3c4f48605142a160c2ed891f0e56286c4fc873d10fa20d48fe84db134527e634f8699130627e42dc84550b2d483634c873aa3fb021403f84f10a76150c31f85b91305247e1c789e90c0a160c2ee85db0ec21d7435483a90e5123862f289d0916f0ab4359438f871e22dc90689610ea601fc04191fd077a0eec3de88e1123e1fa4162823f048a27e4325866aa41b0e3c45b920987721d4a8fbc2ad075d22de8fb9209116d47de8fb896123f61ef441c89d1071e021403f85e91346481c2788a150a76482e36f8712a3ef47dc040808507b21d844e885cf0b9a34e2904c5eb13a10e3e1c786bb14290e3e1c792070d7e268a903c08500fe48121c7c38f0d7a27e21c7c83d0fda01fc04186c111c20b14161823f048a0c5448f8961071e433a901c329082547de4dc872b143616cc8fb9201a3e21eea8fbd1f70e9e1d344dc872b143616cc390808500fe48044b083d921ba27440c688b70e7e21f43f288350d76285490188e10d9a268c902c54509e1480e3a7808100fe020c16181a5061a07c420b52018e421c7c4e891fb116e06342ee91ff8eb20ec28fdc08100fe47e28fbc9b90e56286c2d9808100fe47dc4b0873f10fa1ee44e891fd0ea617ac8fd51fd810201fc1df91fb916e47e60fc81a4a3ef27448fac3b923e7179c3a951f190fe1cfa8f7c52b0aea039288fc8390f79208602f88212286447c004d147001209ba7bcc5e90bc112de21284b708fd3c9602780ae9e433c840e691ee9e433c9479081d51ef13c960e981cf03ae3c928dac10b236947be0e881cf1e9545ae0f0810b22d5025e0d08096a3db194435851eb8be2070a8f4c47510332064037500d8922126c80651e7808602ba8f2c0890c1218140728021032d478e2ea909aa3c3171c32251df8712056a8eec1d306c605328cfc6bd233d476e3ec826ea30719648c151d98a56186233fc67f0d021ca28ebc5f50ea5475617d833c886310c42178728a23717bc28547ab86c6044488d87ab0299474e2948480a3a31b9c3ae51cf80ca07a407251cd88161d4a8e5c6bf0d6d472640483f8a38f1bc43ae51c58c9619a28e1c6bb23831b7c35a51bf822a05fa8d9c3f3077e46ca8dec2ed0456020c02f8794a2e701948b951bb89c602628dcc7110ea546de0718578a36b18dc11151b386860ed28d8c3d701c946be17d81ed22d9430e0f690c2a35b1be48d5c6510d6d46a637080e4a34f045c0ad51a583fe02643c587c6a32f14e48cb51a38a6a121a861c3092185468629a8484a33f192c35b519d8f3e1e328cdc6510d11466635d86b6a29b45340ff51978eb646328cac52923213b8e2f985989db33b6433b8ee2a3270d3c3fa880b07f14646212847ea31f00c42315125905244922a9c8290aa5463618486f8a317109424347e18fc20a7a8b7d16f00e546262f98752a30f432c13151778a6e1094240516f8efe1f7415151618a52121a8afc6c105b50b762b7871a85b30b743a782d8a2831d6c30c513d8eb60c241f9512f8d7e1d4a3eac115038a1f543c451238f0601ca890c78300d9447608185050161434e36082de911f4484036488d8bde088a214c42b08521ca2445c10b0af11f563d8817e86fb1f54136437586ea1c841be4889a28211d218cc07f0631220602f911c8ed301843b44879838e44ba43ac51d227921b60e3917690d701a48b74869838e4582432c1c7224520fe03f883e8fa70bb43e94863895a434a037c05b00dd09b602f826c813701fc04d417f8102)) (q (ReplayFast.packedGroup 6 0x3dd40b792fd1f4306640974f7580ca01a479f80630252019c7e680cb00b2005480282e706360adc05880ad09fa40cc0428829039a05bc0d68f749f07018c0348e35007204a406c8065013220fc0cc81a1033e3e447ba83ab25fa3fdc15d9004934b018c0348e35007201b23d0c6d900d201943d089a51ead1e8636c935b26ce12bc03487a11e253b7e01b927101311e862a585410db24d6c9b4816d0946036406580690042005401c8111134a3e84830858d0b223a6c76f87a10332066c0578f8309fa176c0cb47a180ce01a47f28039025e1e843c2913b03763f1414590149d3706848ce49a5a6b6122499885490a821b649b384af095a14ec06e80d90c26160c2f3859d1d3644bc0128015134a118a74dce9b134e266c3a0887b108616a274dc74f0bce032c00a83bf1d363d961de80ac9d37136c2864e8f9d1e3d940cf8e9a9d1f06840cd8e8ea6d312bc256806920fd4d9e9ad84af095a1b649b2c06902d241fa4d2c7530d921b0c4d25363a4621d02914c5f324514d8626d86b082a30d8c1788150a6bf16dc2d889bca6b71b6467fc06300d233fa98ac6cd015614424ddc5830c25227e11393148db315249ad84950926125c29f854b00c64d0471f8e71269605a46d8811100c6125403384971c2a4d2c2498e71113e037406c806902da26ec30c934908da071c50986d90e621a2c178935ea6b7125c24a853f0a82152c031934126b638fa9afc75b1c914d7601280150d8a1b0c231535b80c6125403384971c2a4d2c2498e710a76037406c861902d205b46d893490222071c993935b1c921d6c73b87130cf21b144d0535b80b20d8c1789131269a11b444e53278e624c9a36cc06300ce385402c91310f320d8c4038e490db21d6c73b5359a2aa1d02415c82b099d4d5e21184cea6ab19e436c535381b6036420083f291cf239c493824514054d4643e934f8fea0d3a6cecd811b3e35f40ce8d9c9b0336046c1819f1ba136060d0819b1b01467604c919d025d4d3644c878ea4a301a40318e35092a38fa8f4c06900c636c424a8da680230e2c92840038022000c8f4534b80d201940318dcf092a37129a4c06900c637e424a8deea65b0efc99653478d8619a29a2c3c10662106a9a1c497094640a21c3c72f070e1d1a9a0c06900c64d0484184af1cb54d0624b84951ce94cfe3658752a67b0e743a5533ba5a2197a99cc06900c639cc33c8e58a6630e74998533780d201940318e6f1b9a169472d5331a6624cdc032806900ce412481c8f451fa616943a4872d136e19dc826533781ba03643a4872b0c314cd606e80cb0af243cc999c0dd019615fc3628578a6630e7498f92c301b2037430c85cb265e265450f846d13814cbe0349038a4bb0f2492e532d8bd606340de532b847e4ca61868294a6374a3498d8828a64f01a403386e50d154c961dc8416a64717ac3a9532180ce01941f4834306fd4c7e395931d873a1d1a98dc3cd06c94c663248688a62f1cac3a340058f0a207c24b8473000a01ba410c2e710414c5617388808ed31da413750fd839a073c87e53138e461c9c11e5311877a0ec2987ca890b662a72986c22726170bcc13753098bea165a40bc01d004a00ac01890990b35110628984e5099e110440b882c890314dc24053078ca21ae2982c6ed26071944341530189fa4bfe21384e0a5fb042420482230c6a05d2089c113033e05fa3e6c7330ebd1b5626786d50f9a20c297dc0ad016242961df90a4a5f3075c17a83d08fb703fc0d680ac8fa7032c064842700a600ca090c12102b50c5e33c80850456220413787d30fb60c5c40386d4a5ef1184028866ca5eb27443a0525f8772497a918d23110f94bce3958744a5e31b94977c7310eb94586263916109954bb62c28462a5d71ff41a943818be2190a19fc381067d4ba639983df0ec14b9e21e869d0cb94b8e97192e59096197a971c7f906a54b8626d850ea5bf192433452dd89da4b6e41d885ea5b3111c22c8032a5af16f491a52d5809e02d28d5c08d011646aa969c85510e14b4691b8860a59f0234045919ea59b1cc4375875ea597115426352c980f60a6a963c0d701aa0234045871d0e5a1cac77b51158e624452962c3cb0ebd4b0e3968746a55f17bc95752c1843e05ca95fc21f0835470635d91c0a57b17dc2864ef78d6e1ae435d86f89ddf1b7438a4e799dee3bbc0ce8e78a55b179495652af8d8a4aba95dc3510ffa4ae6443873ea56f16e42cb52b58d32428a952c3c1010e022c19892a4a5570f0c043808925554ace28f92b18db21f343cb4e8d8b72184a743c245214539fe73f8e8706c63a32957c08d010e15a428652ad811a022430285dea55717c410c81bea553023404485e7254f160c2f052a58d8e0b7a951c53b09914706046808b23814a862bf850ca53f021c04485f1042606fa94ec02701a6056a749c1a103363a4a94dc75108354a6636f8716a143428439d5297809e02c294ad239079202ba949c619019a15f2948c51b084611dc41584d0a51f04342be528d80be089c3b3528b8a3e108c33c8476a51304543c7451d810a1474414528781da03dc6c146258c42189473552858096040416580b0a5070424940c1df01c949fe084927d83c2039293dc5370909316634e869918b149e634986970d1e314a84fc6990cc6427c39e43018602039404483b4a4ef1c1493ac77b1105) (ReplayFast.packedGroup 6 0x1fbe3c78007001e11da1abc0630c62032c24480dd0af6385c6c98e710c6238a41ab83bd00ce018c70980691cb219dc3188e290c6e37d4075807f00ca372c0e387ef1c0e1c3c3438e730516237c48e82f30a46380412088808fdf019c0318e1300d2396433b874f01d601fc0328dcb038e0c3417387150fde0aec70e83a5077e1b746ee819d11691fbe37d805922321fba714c06300d2396424487531ce24d742478e509c2f032c00a929524721b1c3a94dbd8db201a40318dbd1c2e388e72c8e51091e39c270bcdbd00d2018c70b8e4b094a397270bc063091a12647294dbd934a20fc36c8e5b002a008c28190a906ae36f422d83bd04c536f64d286d91cb613dc2828503072e42a42b486371c2e36f2703c06900c6381a6dec0db01960ef419e8dbc9c2f019c03193289bc3019c03280630932373c70a8df91cce37842d282e7038e021428d92889c0f38bc71384991c59375688383509b7b01a4033806500c601647138e071c5a379c6de8e291b0e071c2d280850a3603ac0a88e2307420e7c6ea8e1705da4a2272dc06900c639bc72d84991ce91b664d2883f00c61b647e2863302d238f27e2c83f0db23f14838806302d238fa88cc46b11a1438e0c68343076141c6031849521c53f1636c8fc5107d26ee39993208db3269441f89bb092212a4251843900d21b6431990828db301a40b486d89377269441f8069137618cc0b49071206a1274822507180d2125c257903a9e0b12bc83149bb80d226ec0b49038937712742c99070934b20fc4dd8f05134a018c2c98169202b38fc2478e32934b01a40b489a49e0b26ec40f8f05200b125c24e90052232279a782c81f266227b4031901513ce1a5c7828e70a02b4cc44f6848901ba0364065806900c626bc99b85b50c3239c4993857f21b1401623689ae9e3b12a483f49bba00a20fc4dd8f1d00d205a43d05005907e26ec7e2c06900c605a471a49bb80d2018c4dd8f051cb126ee78e848901ba036406580691e0a41f482f84a320f215e42f989bb0b2d3c7640f883f266227b478e80690b26116c4f1869d20fe3c1640f93311e0a27b278ec48901ba032c03480630af2164c7e28f1d1b66395a7e2c48901ba032c2bc859300d2018c6d98e589e3b01a403188629b6736cc25684af20fd36ce83c84b120f520fe0348063107e369c6d98f0d1e2312bc7894db3907e207c6d94f058b6a26ba6d9c06300d2369c788848901ba03640658f1309623c3c319933113da15fc34b868b13cd20fe40f848901ba032c0338065107e125c248849d09363c6c78c8f0b1e0a3bfc7768f1d0c66226c2bf857909ee141478a8e7d0a36401401b80e913ce19e480a8f1e9b3f067476f4d7d9b5a124c6d5483f80c636bc0328d9b1b46207c41f8d9f02da36b424985a51b5618dc4d7483f80c636bc03281f102e220fc3198d7c907f018c6d7881f0912037406c889b135e1864309846d0b06179c4f3859d107e35f68f48daa907f01940318d9b038e019c6d080dd019601642bf85790df61b9427b85051b6636a46be82f301d64aca40fc48901ba036406580630c3a14fc41f93311f8a36ac6d7857f0af2184c2f985830b3a116c9b24007903e450c8689147000e053a9b2c06300ce36840348da71b6240149afc677268628627e2cfc50c3a20fc034806326be38d40b48e589f8b18747e2535fa6624d7c9b25367891e393a72ace77091e39529b2c83f00c64d9c9b28e3ea6cf20fc29f848926620374065806700c605a47348e6f1c264d9c2bf8579091e19dc72890051432116c9a15367907e018c738536580c620fc71d848f0b2638ca9adc6490cd54d0e34b869d13ed4bf60318294a33b209c4425141917a07e44b250e382d238e2819c08510f134ae17887ac907f34ac7ba853f09124cc441f90e302d244649af9032a233122406e80cb0936422c84690050afd438e24484b1093a05a4819c0dd01b2032c034907d20f21a2c2bf483f9a563dd429f80692066438c258883f02d2058c7cf483f82d203c425484b109124cc406e80cb00d2417c83c857909c6141476e803700da1e043c58099107e07e415b8069002a008c22d814104c63f0c4738697072e257a871d33126be4d92819cd2b1eea124424e849b206605a48365033893612746958f7502d240cc0b18fa8a067126c99884891eea34ac0b4849d01ba032c29f908b0af2141477380e909ee422428d808500ce3fbc84680652066036402c90e308da19e40a8908f2282416a871d0e3143140ce0b48f5e9a573dd429f848901ba032c0338d2b0922127424d8f191dfe3c2c2bf857909ee141437d84e31e2a39f4042851b084600dc07490331e3e418617986790da940ce78d80651dda019c77f90158e1e3c04173901502da3bf280ac059038e4462802c0dd01b21a2a695c0691a551a2e99386188d0f1a2c38e86869fef00dc88c4f7580d23dd4781cf03093a3c127bacf7502ca3f960348f829f8b4cc49af4f839f0612c424d903a9eeb01940318f7502ed3e0e81b849d20953dd603489a58b261e863d084a9092240ea3d0d029093a40c236cd035092240b22a5d1b9053114fe03480630db21e8471a84ad268640dc29f85931e0514fe3d080690db2018c71a93432072019479f80671f9a14fc2a0854b0a9203640948039022226943bf87810f0e1e943c5879d0fe2477480f8f831d8e))) (q (q (ReplayFast.packedGroup 6 0x127441f84e30a420374065806700ca016478c8eff1dda13dc2bf81d51e2a0214211882b25163c7c38788211e0120fe03184e30a42019c03280591b56366c322cda109ee36a421186451b611dce36c8063092e12546d845558ee6155236cc06900c61b6441f8f0d1e22369a41fc601103f05a407646d981da16f436c481d877e065a36cc0ed091200ec2fc80dd019615e427b85010b1a176c2e1845b0a7610e42d789cb13ae1a74259c741233a12ca322c677105621d2318c81d099d180603180ed00d2164c7818da2862f1ebc420860081db03b42f6831701da122406e80cb0be615e2312c0f11b3d0c5e076803b0bf201a4312881f0c62058c24983170c8a41e4251859520bd191603484a7095a165482e463182c61912076c2c900ca03b4318849d09363d7c01d86d901da18c424e849b134220fc80e49a180ce3fba318c0ed00d2019431888999eaa12c47ac47c7a02612c480b463181da00ec36c86310f8e17e444c84b10b460e741c989bd1baa240a44cc069116a3c3a439c8c5081520fe290805903aa169c44c882181e60b9c414878f0efe000403647c78f8e122406e80cb0af2019c0328059107e1274200901d1fde3d7c27b850501e60b9c0ea908910423b9a41fc7c709120374065857900d2019c032805920263d547f1840b01e6075417384f70a0a41d476e88218a3a00dc3bf806c8f8f01a4258849b0f8e26bc3108f1302c63e8a3e3c5b10b6a0e744f646319fca03b603480630c6221cc36c803b134203b40b187c700d20194031883e81db122406e80cb0af201a4033806500c601647168e591b96384c29081d51ce2123c33b8e5109ee14147318d9310ea03b441049a1807617e445a887291bf12642528e4a916b058c320487380d2018c45a46d980d2018c36c8873116b369c6d684991b6121ce36c8873093a126c78d487380d23c3c2588f12903f01a440f88731e1e12b478648738936125c78b481f80d2018c6be8da68db300ec16480690db23e0c2fc848901ba032c034806700ca0a2c0b186410afe15e43878687103e127424d8fef1ebe423c2d38679136d207e034806700ca102c27b887309623f0c7cf8f551fc6420440f907490e701a40338065210a3f1c7f38f591f4641dc40fc52505e640ca36cc5f909120374065806900ca018c36c81630c8215fc387881f1cb220fe6e28def0b4618844d7481f80ce01a4343806500c61f1c6e58e132672169c4db47c780c6168424c89af0c4237e236cc06900c618c671a8e3b093238fa312c0690f8e189424d84972085189681b84ad2069124e03480630eea124a205c40b20be12c4831440b894e3c72200c491093a126c83643578b4e26ba18bc5f900d201940318def1cb218946e285a3135d0b2603480630592218c18b881f1cad0c5e24c849b1cd90b261648401103d0b26034806321b239c201dc83f134a1b641ab82c9092e124424e849b0c620c5c8458489092e124424d8631093a01a483688c50ea622d47c180db0196019c205828b1f963ea47f7803b01e201b43bf912b077a0cf4387908f0cf24c32318c59520d618c4833431786ae0b2424d8497107e269436c83172086058c3234317907e269436c8357059221cc24d849100ce019445a8641062e3e6c8178f4f1fba403407881c710ca0b9c3d6836120a24d4c3ad83a1073e41bc7be8ff90a4619e4040822b11010c5e41f89a50db20d5c164849b10e622d4320849d00d2019c0328f831f523fbc7af901d01e2071c43282e70f5a0d8482d93530c0a1d6c1cf8261211e400c8448523062d22d631b8163209121ce3ba849b093a12442448753118a41b23bac49b0803127424b908a85931b641ab80691b66269436c8357116a122406c806900ce0194318863711be40dc7aa8fe31f3e03c40e3907f0952417c46287530592404c17388650f5a0d8482a8401227a1c5434390810cea1bf450942c980d2102c1458fc3007601a40338fe301b6032c036877f0f0244ac3ba82c9067a1c3c840867526190b2611382b70592091c7fe869105da21ca46fc6d906ae01a47c183570962129c4d286d9116a18dc318848900d201947d18f5920c603c40e38389118a1d4c4d0905726a6237c302826120ed268603280691eb2071c07880671a563f9a46fc06700d23f9c06c8401227a0e7c8428fff0a3e46f2462c0dd0196140c9ae857a916b01a483e84b12105207e0348db28fdf074c3d643578db201a4031835721b23974034806309274364738806900c643642498e6c8f8f01a40318e351c76124c71c4357934a1b6472d806500c618dc0bb89a5107e1b6472d8631103e122406e80cb00d2019c0318025002a36f42bd83570fde12642528e0d1c96385c231935d1b1a42a43e3870f0d0e397c33a89a1027a22d404a83bd11bd1f1e0318069215218dc6f780671c1a01946e28e0711a2095c3e38dd9074a0e8470c83891c820aec1b188c48f8f03ac031806900ca37140e3819d03fe1f1c3d991be91a3019c97e47ef891218c43f780cb01ba15ec0318e171b2d1fbe03380631c2a0d5c03480631bba397424480cb01ba15ec9ae90a900fe18dc032806300b2373c6fc85a5038e03ac468870f1cee0bcc29186790fdd234603186371bf203ac0328dcf0b4a12249ae87151c5e0ef46f08e21057623426f0c3a50d5a37826eec06900c6123672e848d1ca5) (ReplayFast.packedGroup 6 0x125c24e87ab01d203c43d08f83208a3b347cb85050c7a15e2123c0cb004a005423180b10c76196c15b87a30f96091a3d5c03b007201b4168849d092e122406e80cb00d21dfc40a87a11f06411428e863d0af2138c27b90410a364d5a28ec03b02521046032806302dd103e0ea85a7029d0b460348cff081e1e842088cff007601a420782d10072122406e80cb207612bc81a88c50c7a15e427185010a0a3b1c074806d0f021e2c04c8199241242e2208ccff00d23e0c207c2d119fe00ec034840f10421f1c41087ef05a200ec67f851d082118ee06580151f4202ba28ec0690912037406580150f5636cc31d8579252a42aa208c873022203cc094848901ba0364065806900ce01646d9888d113210442588fe720ee0b9c0dd877f0f021e943c591dd20ae101c8dd851d2105104607980dd01b2032c034806700b23f8c208907505ce06ec203877f0f021e2c8dd851d20f9226691a8260911b3b842588edc8a3b075428e487380d2019444c482182da0b423f7c2d119fe01a40b6840a8fc30c541ff441181e601a403380651eaa3f8c82a82e70fdd103e2078411091201a431d88210fc21dce3b984a3095241ea3f0c0db0196009400a935d067a1b3436584628c77122403488731b65103e0348129091203740658025002a103c0b68db3081615e4231863b0b321c8c3eec28b0cd5103e20887c300d2122406d80d9019605b46d987e10fba088c2b483bd081d1f761e487dc8fc3037406590ab237215fa3eec0691b6610443e180db01960cf41df91b88f87036406585f711191eae6d9850508150b5e0e98d2a85a30b440348d4085a30b5c3d68cff095e0b4401d80f100721f0c3d547ad8c3a364a3d5c06900ca3d6216bc2d10f5633fc01d806500d23d4c08880f100720b5c0364785822200e416bc7810f3a04ba168c7ab19fe00ec07880cb00d2019c0328015033206840cd82d11fc23d4c76d8f81038e02b415b82d7227e0b2c7e08ffb2276089c17687e085af01940348f5300ce3f84808878503761eb43bf90530fba0eac9358ffa85a300ec0cc8cff095e0b5c0d0806905a23b823eac5e90a190b4616880cb002a02bc05686cd01b2008487981968f0b01a417382f105da402c1d58ff085af066c0348f8485a31eac67f803b00d2032c0338065002a22bc3c2819903361f5425184af117a3a3c7b78f7b015e02b427e82d105ae3dfc7b88f6d010a144c79182ed10f11f560348edb03623e023c2c7ab0faa187467f803b01e200e403480650f0a3d4c3e1c1c70db11e1667f803b0faa22bc30e80f1007201a403284af117a01b43c287c303fe071c0e28f22917b01a40d88ee0915f1eac3a887d50c8617e4323803b03420efc2d785c9115a22f4423c5a9108e27a23eac7ab0faa33fc01d80f1007201a4032806d0efe1ec44578f531f02066c8df48af99fe00ec078803900da1dfc3d8806900ca364c457817d1e4522be078803900d2071c36c819b1a6d1f5667f806903621f5476d84af1dc11f5601d81a103621f540e38cff01e200e40348067115e364c7f083a507423fec82982ed0f5922be0e380f10db11f5601d806900ca3d4c7418d930fa906c6065801503623d923eac1a1077e22ba3d5c7ab038e019403481cb1eae33fc01d806302521f5431981708fab019403480f10072122406e80cb0af2138c7ac84a91e9a01b428287811d061e2c6be47ab99fe00ec01c848901ba0364065806900421eac2bc933309c6367c6d187530bee17a428081971d1e1f542548da50f1a35f47704da581e200e489047d580d2019476a8f4d1ef61f546be4da381ba032c24493330af2141c3a94da1a4e235f26cfcd9f0912037406587ab0af2138c67f803b01e200e4034806d0f021e2c6be8d1a9b3f037406584890f5615fc99980151b3e0b5c97d4d9f81960054468832d25f51eae67f803b01e200e46cf87aa8a1318e42844d9fa2421f223d5c61d19fe00ec078806900ce01940ff81a11b3e3aa47478e831b420e841d28ed10f563ad26d0c0d903320084034803b19fe367c74781970bca06842448753118a3b542548ee09b3f06640658015015e17bc6cf84890a11367e0658199002a3d926c9c6230a7d35f60d08d7c8457020c115876a9b1b00f46bec0eb0131272e4d589a58b5e48d24d0c1a1234921d60758e9a903f1c8c2ce46258be6116c926859c81db01a4031862501da392a312c83f1ca6122c73640ed9cae128472e403b8c4a00ec034806301da405471a40ed8c4a03b40348063103e05a46d345098ea6037406585091c2e15ea40fc0ed0076189440f483f892a4d9a415c48f1b9d207e40f8063091e05a46d2481f80c605a46d846d9a29a01b2312c6d9095218947ba881f00d23c4a410c63d26651dce782905c8db301a401d8625205203b40b48f088c8b1b0c96f4625807601a43d080ed0076124424e81691e1518060328f50807703b424480dd01961b6401d85930c02125c24e81511e31180603184890b26037406591e91b5605462de857880771804076816909c600ec36c8521091203b403380590ee620842f7882b0b4e191424e8f191dfe231427b85050c7a3c5473e8efd0ea60214074862502a23bd41d08f068c8b138c290806700c601643228daa9057018c032882a9043018c36c803b00ca20842d3882b9b36127477648218ee600ec36c8489107e)) (q (ReplayFast.packedGroup 6 0x2c40d8933e80db010400482c90a3a05b401d811105a204a424480dd0196019c0318025002a01b407684e10b2216f40a88e111be6071c0bf8e2b01de0b9c07b8d91016202bc1e481bd0bae39ac29085a7269905fe07680150912010401284630c961af43ee851c82a30b440a8899d1336169c29f415180d2019c2a08543135e27ac23689e7029b1b7434340ef807a04446f981c7034204bc3cd87a50f62103c0bf8e6b0bae376a076c4890592010403680090a3a05b401d811105a2019c031805909c613f40a880ed01de38446f981c7034203ac6c680c58f1a1e2c3d4831b029e0314233814c81df00ec01e8009059214740b680ef2692071c3d689a081db0024168806301d90546031807f01db364424a8d968177175c0cb406d89ee1032020c009059214740b6803b02220b4424480dd0196019c0318059048e03b4280815100da071c2de857909c613e40208e0b1c4a362c17380f7034236343c5831a8083122406e80cb0af213e427181c70222018c02c841f0082123c28480c501760c6c3c58d7d1b2d142606e80cb0af213e40318d9701ba032c2bc84e300ce018c02c814d1c29054616480ed0a1205443a780cb002a0ef497d41518ea21d3c24480dd0196143c0a84509859203b424480dd019614242de8579266618de2f9850e8a1312242848da28c63019c0318e2f05ce3852283c63106351406280808500c6141c27c8e4d091e399a283c4890819140603f80631b16123c6cb431b8f4e0c6c3c840ed801203b2235c06303360eac6ed4469822220a43cd812e86af1f243e287a910520c6e235814e848f0024164851d05a200ec076806301861c3c72a806700d21a1c388839d00c604440338059065a0a2c1c9866f048e38547298e050cf2107c0208227113a1f64986424780c6123c9a188e71bf9030e24480dd019615ec2bf81bb0c721b3406141bb81b6032c1cb833c8187036c06591cd0ea60ef419e406d80c637b42478df880130b2428e816d05a21224248849d00da002406187a31f39030e00482d1093a0b2428e816d00ce3e2400482d1007600e4164851d022206ec24e816d00b23a8407480c305163e1a0ddc00900da0b2428e816d05a200ec0dd80e901e63a5a0ddc489081a138c0b6811101ba032c1ab81bb0efe1e94207824706363a7c37d86330afd103606e80cb02a1091e0dd87810f1600e4123809a86af12747c6431b893a06ec17387870fe20c6c7508247822206ec3bf87a523ba1e043c5849d0072026415d819f1ed23e641d58f8a801301b4168849d092200ec164848901ba032c00486390af2138c28085070819002603682d1093a124401d82c9091203740658059048e00242de85790afe138c37d83570f4613e4234870f20ca41cc28d842320c1124e17986d488d312243d1900e86af122406e80cb0af2138c24e849106ae10360788ed703423b7a1abc0f10072223c24480dd019615e427b84e32666016424e811101b2103c43491dd08ce11ac0a6858d1dd2184c2f0875307423b4a123c06d05a21274248803b059212242de803901ba032c033857909c6091c1ab84f71d5a3fac203cd7d0a36108c3c48815099d0d5e0338fde848f0374065857900ce14147ef406d85a200ec01c82c90a3a05b41ab80f1080e091c03684970922019c7ed803902221dfc3c087a5102a1e74434863b08ce11ac27184fd099e3fa2123c40d01e2127424b849100720444244805920d23f2403682270efe1e0412387a509fa21a48438467010a1daa206c0590012125c24e828b203500260e380f1022206ec173877f0f061e94895886908da11ac0044407892e127477280f1007201b40d08784818701fc0614357892e12747d340c3844e030c89d846724d9030e113807f01d244ec3bf87a522564a340a78469018609ba18bc90308da2472164c2d1092600ec031812900ca05c401d82c90c6e187416887a102220c5c168849d09364232164c2d10a3a0b241ab85a70fdd0d5e16882c90f4200ec28e812900ca018c0b8835709264cc4244849b09220374065857926661d4c03387c30a02101c1c28fdd20a20d8c4a4435781b2032c20683bf04450b2616882c906ae40143d042c98912037406582c90af2138c16887a1093600ec24e84970252019c02c8741110a214c2008fef11321e8c8448ee70a36108c0a6862e9043214c31747a180761e8416885a50252272a3f7c39d13791e8601d812900ca018c0b882d109261474168803b0912037406587a10af24ccc3f7840d23111fbe16880d9019600ec3d08223091203742bc87c326661f2e1df87528f8f0ffc31787ab90a620423d0c11100c6187431b8e6f062f075429085a7062e103a2a5c71f0e4e0dfa28ec0630f4214749288e388a3b018c3d082d1202a00ec03180650f4236fc08880671c120b4424480dd01961f1c27184f70a0238dc28d84230a3a15fc31887a723ba1eac71881cd1bae0e842a547ab8f42018c02c803b00ce38240328dbf09121e8c6c487c709c60b4427b8e370a36108c0a68de90a3a04448ee814f1c62169c71e90bf0b063de41d09334829b00f403f8111038e35f4075878d0f121ea43b6882904ce053228ec51d007604a403280630f551f1e01d812909120374065806500c615e428e87ab8c7a05d23d1c8c501ba032c00a85050af24a5492a47a185a2122406e80cb00d2) (ReplayFast.packedGroup 6 0x1dd6352808500fe020c35186f12002490475b476b8c620b0c1628315048a256a380c49b0a0e1c0431e9207107a1fb43a786c10d7a1d9c1ec87630ec21a943b4c721075d1d9e03f808311da1b645064711861a105a380c49b0e9a1a2c28446d9848a0b1236ac6c10d7a2372345c5af0a0e021403f85b90b761af434586c10daa1b642a1843d09e220dc42a865c8db31b544c788cd048a428236ac69b0d32263a345c08500fe25fc50285430d3e13c43a0887f106d18f6283874d010a01fc04186c10d7a23644f28245058a1f9c3f590eb107613cc21c863d0b3a04a41aa463d8b06271a31dc5b90c7d18e630288d28c631cc4395838f11d21a4c39e460190fe1cf21c0c219070116fe0c681c68a0f1af428386bf133d141e2aa86c10a0d1556041807f048a14fe162851d8fce1456875834e8a0f1afc467450186860dda24dc501093623ec35d89230d7a246421e808500fe150c278883710aa1a6c32e449b8936140635f88fe8937141c35e89190d76248c24d808500fe13c441b883910fe214436088c3062a23d428089130a2a16bc92b89290b66241228ac6bb1246126c186874f0c5e07c420d83990a291406042807f0a0e13c441b887f0d7a246435d89230a0216bc2e28515a41a24a2280c49b0d76248c36088c3062a23d4485874d0a02142610f86408a0f242c35d8923010a01fc35f88ff0a8a244c283883909e610e424c45079106126c35d89230e0214ec485874d0a0218fc2d785c50e7624a2280c605126112662dc84988937126c35d8922893701fc04186c11186126c16144f98e5a443224dc6bf11fe1af448c874d010a01fc3f587ed107621dc27c89290d321c242a1854511f6244c27984390b72126c2cb44f98fd2203c3f388550d7e23fc35e89190e9a13e41c7868d0cba10e421e88fb0b7e165c38f874489f31cb488688f507f20f2c49886eb21e1126e2c1890a8933160c929449387be1f32235c3bb075d11a6392868888cf192c35e866a881f49cc359440d8e1249d43a0440786820eec1d84357a34e05e218dc1030165000e001876885e317b42cc42ed8d361a5434f8ce485cf125c3b942d18c921a0a136c26d21b10b261368e6d10c639c2136c7751b65099e346869b0d32316a123cc5524f23142115c22705e209b2100c0fd23cd071e2c185dc83631ca4214817f8caa00ca0a8c3f307720ed20a7c1ab213503be35f865709b21ac2076c22d04fd031615682da81870b2c05cc04f01590266347806da4621cf201cc6792615002603282d1001200e4036849b093a3d7a036c06500c6372c24c8dce807717dc0e1403980120b4403280630072124441540398a3a01b40b6806500c60024168803b0912037406580391b6e370c04c8dc90af21e8c27184f71afe371c01e8406813300249a5403980ca125c24e8f5d093a01940b686011e56122403287a301ba032c2bc84e3093a00e40788da11d0901b600482d1007601b404c849d0c6618f403280b90186072c7b040c380ca3caa05cc49d0c7a0194795849d0922122403280b91ea201943d18e84817303c401c861d03421b6204cc0630012019467c406d80ca018c004806d26963722036c2d10012019424b849d1eb901062f9859c804b06b4057400985a200ec28e82c9001201040368025092a019c0318e15059216f4168803b0a3a0b24004804100da00940b6934900760b4428e82c900120104036802501ba03643d689af08da169c4f380990a8627ac345934081330b4401d851d05920024020806d004a12542d787ad266227b439d8887102616342c8889b01f2071c28a853b0872044402c899d21ce278c05c86310aaa026444f909e817300ec168851d05920024020806d004a1eb444d849502220164186809905da0bc403189c50bc239241d58e20813303e40e3851506ae44c4100836307f10096244816d0222018c02c8025002a03b423185bd0b86138c04c80c5018639846f98085084603bc05c80f71c560a2c7368dff0cee00fc11391da81df071c211851b010a044403180ef1c560a2c7368dff0cee00fc113928d11021e6c17882ed025e39142358e1a81df071c211851b010a016407740c3891205b40768025002a16f42e18099018a118c271811100c601643d18d8f0186360a062c06700c638443d18d8481330054244802508c6138c088806700c600f404c88751bc5026601e808f002a1224012846309c6044406e80d90196018c02c80c51be637c42bf851b08461bec0a8817f1bce4a1c04c81d5039a074c6fb8dd11bd618640a7875b10ce4d546fd417f80d2019c031870f1bf21a1c9af415185ce0bcc6f3870f1bf503b60b6811100ce018c02c80ed00fe00f40a88e611c2237cc28d8423038e0684075812f08d21e6c3d2876704ce21b20a8c48908b610320a7c06300b208ac1d58de481330164062803d011e01fc088806322620c6c1b1878b045637ac04c8de507563602062c03d00fe04440e380eb018a35f2076c16d02221224033806300b203b43d1840d1b1e360c6c284e30187021428d8423038e030c6c380f701df0b9c28340c38846146c244840d09c6018c03387a31b0a030c6cb86fb0e1e19dc2498d9881db05b4088806700c639847088df31b22146c21181c701da053c3d7882308ee19dc73640ed80c6169c73585bd0b22037406c80cb002a184c2c6845b0bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x3b561ec84149da7152417f4ed1862a0fe2756c3af0d561ca2754c3d90ec13a86393871f07d20de274fc6c30ea53a6e2d985b718713a5e2a2854118813a462fa813d0b82167a742c215082d37b609e8dec9d071a243428e7d8a6e11fa4d0c6c91341389614e8e249cef04a495d4e7587961fde3fb834e9ce70f2c3b14e6b86860fa41d84e6786860fa41d74e638a8a37a2206c3150a921a7c2064e618a8a02542784e5f812a343a6f4c0951a3d1f0e1dc87c31bd1396e18a82452325396622d8e558d9219a2726c7e510f939260fc86289c8b16f47094e418d8e100a71bc74d0e2538c609e859c9c5f19543944e2d88ba1442715c6c50be64822714c5410c4d38961e583b2917b07e445e4e218e4a0eba70ed1550e7d386e2da8c9a9c3343ac42a83530f06198270bc129034d384e2f385830b2e48d4213805308c5384604a91f89c1b193c126866a9c17193c127866a9c1343243434e0784ea195411e478388721e0a702c34307ca0eba700c5c10b3137fe094923483631cd40d84dfd8b5e16626fdc5e70b0637e602a8df580a2167221ac6c3086937ce36187129be30d0c39787288ef31de439e4def86860eda6f6c2110385140613d85009bd71c8439286829bd30f643b44de78b961d2a6f2c5cb24ad378e0c983ed22ae1772424c84910f5378612291509bbb0f2c8824ddb866e104a6ecd15d0e35375e11f866a9ba317643944dcf848a37269a8873e9b7f0ce40724dbd8ad2190a6dbc33922cd36ce2b287129b6315a43894dad8e561d726d5c24525a219826d4c4f325b619822e2c5c50e89369e02680b49b4b09141a74da3812a13ca6d0c56f0e25367e1dc834307a60ec2280c7350a01366602680ae9b2f4bac4304d93865a0b6a6c8c68f26c5363e293863e9b1b08fc1a742e38536080417148af8a4e22ba6c5c58b032a17726c4c7210c71361e04782e29b0b1a3c39e4d8380f60a526c0c3e90e661d82428c42710a11da63b487609afb0d0c1f383ae9a8b435c6a0c3af03ca065a69cd1f90f72202a69bc0a905bd22761e0889c9a67023484c85970b32109c09b80329a571a6434e8b5e9a3b04d43ef4cff81c20fca67cc08d0b2e1664213917498b307e42a4862e942b00244ca4a05801226324a6c009129927a62e0911093a704a41a845678ace03924e5d15b0e7d271e19682e293131a6439e489984f61a1a164c569059110d621a8988847708ec44c49c58d261cea4d0c45125bd26761bc81e383c6047c0cb499b8fee0d424c4c4270cd11f0e1ec87c292ff1a643824929879643ea482c451107923fe0fc81a885930cb438b426d84da0b22473c35124c20ffa462c631035122f61ff88bba2b21cf2457c5330e2d0d5e1ab8176913f18bc2c0c5810e81227619482e2829305242d54899845e19aa447c0550a2122362298510910307e490d487588be21ce12f866c90db076c07248638d2e333a428c2570cd920fe00488f8907b095c337482b84ae19aa40ad0ed06a91fbe00488a8834707e40d147c980f605c23e1c6ad0ec51ec625d86868f4b0ca41e087a48f5f1cac3b047ad83f2306a3d4c1db04451e9e19582e28f4b0e5c20944418d1a4cea002c0f50009108621084408f4714ac94947a183ce4792173c53b05cd031636080c48817127441f44018802102a3cec1d103051e362f492e08f0f1a3c62c478585f64a0a04bc03d012d0a7e177829e8f0317b495b45bf8bce16fa05dc1e70175030e08080c28eeb00f46be476b8bee4c523b3c68d0cbd1c060f6913c8d4707848da463987724372235c34108d50cfe35e921c827704ec19f450783ce478a0a7c08500fe18e468e86390d76053c35e89ff0936141c04280830d82238c12284e301021a8c7b98faf009a02d40c689d28d4718e435d814f0d7a27fc24d80850d82238c12282b50c7a351231cc07f01061a9c68986a70d76053c35e89ff0936141c03f808501061b044718245058a1fac41d84f3087a26243a780810c72274c2eb8f6b046218f602682628c73021403f85070106238c16287eb107613c429d87bf09c618e431e87010d46274a380c08100fe020c45d80b5034a01343118fb2800719e400146a38e9e1d340c6868b8bba1c9c1da46398e9a18ea318d0ed06a106d62a28626829f18c424d814f093618c438086c10c72141c271874f010a01fc04185d7031a353c68e80b301fe04041d58416829f1af4360807f0106234c4e68245142a021403f850709e214ec2798439240e18f4360874d0102020c34586470b3e494c0f081b50b06053c74886a71d1118e628386a30ed61b043ba863d0d7a1d34040808500fe1c040f391e30ece13cc21c86390fd61efc3c088c1034e1e0e094859c8f0310e40f391e30c0a065c08c859c8ecf20f43f686398ece48b431c4775a40e20f43e087ed23f648b4450476b8d821a8c3b5922d0e020634469476b8d7a141c3f387eb10aa20ec903863d0e02063446989cd13be091432f86990d164bcc4ec4701810202140418d390d4e34ca351c5070d821af43ba87eb1076481c4aa863d0c0a25b2318c49b0e02141c3a6808500fe1dac31884f10a761a2c31f46318d7a1b040428083106e20f443f87ed0eea1d9c91686310eba1a8c3528d4e8eeb01fc04188c90db2256a3b5c6bd0d821bec28384e300fe020c31e8545240e20dc41e887f0fda1d9c3ba876b0eb9) (ReplayFast.packedGroup 6 0x9bc0948f3284df01940348f3f072624441c4893d072e255c8b2897b00c637144f68eeb06a2058c3f987fd1e521ffc44380f106ce01cc1e683f70efe3cec263912b0516115479789e3044e36141374f378efa45944f680dd019601a40318f31001225ec1cb839312223ccc09483510ffa221c39e89f30cee132426389e7089e4c9c2be4f33a2ca00244bd89ed01b2032c034806700ca018c0b882230bea3a442cc922508721c7c39189e301321a244f34f3180ca34b23bec06700ca3cc4032806900ce3ccc8b289ed01ba03641c48393127a24441b488010efa1fd444383510e7e04a42d785a1246a184c79b5165a63e27ca000c5a70001457636f833ea27b1b1c1988714a1fb11549a350d1877a47da830c06900ce1a1a802c8b7055a388245bc6c1116d1f6690487008457089c3ec822a9fe71aec7f94f838bd64012705c5f51f0521d6366887494431b2451040c5877a03123c6c6bf0f19025e075809691131b2c70548698776418240cc5e7248d0716397838d227900e60e290fc800f017400340058cf2222401c4001800a125c8688869001e000440c431f865e0c7c07250f38bca43ca8adc25726b545663cc88070db5455639886f70ebd453613c8684a27f1b0c7cd91148c031804438513d8b921d2289dc5c925e544c6085914ea24316bc90d42f18b7a0bc288ec69313a3274439e43fd862a0ff288cc413220f0bf493f510587c60f8407245098b7a1422879c6050c853b561dc8ed4a0fb021c046850e9cdf022404685e09c471004711437fa11a41f424e8e6e86f30de4141837ea1db41242d39036a1cf0dbc39450e182aa0dea86ec71f0e42049a783c6c308be3c1a780c3bf0112022c06980d523663c0286cc73504f63a0a867c0fd016142fe326844d0cd142ae0b581c2a1531b0c2308f06a123193c1268273068a08f2847c375050219ac844c7250e3a0de2843c5f51d3d42160698618a1031cd434450798d860efc32586690cd60974126844d20ee285482dcedb20b541de2fa813d1dad416e2fa909920b600ca83ac1df037141ce019818b1dbd3cae0ef8f2aa0e30efc08e506f827a4b5a835c46d1961417e22685850b393fce36e86b29f73022404583b49f631b0c3354ec1811a417a75cc1ed07613a967528ff31d820af47dc4ea59d4a0ae415f8eb89d4b3a9415d8fb0a0cb18642ef42f785ee0bf43594f65819a3d92831c6c31ddd41861a0835aa0bf109c01948af884e22bc270505d8c961b0c35986b70dc210d42704433886613827e5c0cd1f95135e26b850a831306242ee505ba0a204dc1df818b024e057c0de4fd38e363f4c38a50578e6a3e543945055892a12bc71a4f95868a3e52829c04f223940260f581769fa714b42bc4f95868e00ca71ecfd31c7a40247a288651f29080e2a0862e830b06140988203037141462fa9099006604dc2cc504381564af2819c5432121405e39b8728823b17c43a9411b8236047439448518bea16640b681c29057192c360882a8d170f2432586c1055a1acc80b8851031a17ac34583b306121d6c0f691b290a340a4428502f96de15045af4c238a923a5c61150298d820ab41e480ab04ae0b8280ec7570e51405e360901710a2406e36085f721a92146156864b0d821adc359853310a213821eac3d52361405e2f590d4a02b061c1d9501396fa16d45af5011848a4b8a807c2452569403612285150fce0b02805c68f0d322e82802c18d0bc1400e38f8596a003033c06683f29fff2cac1228ba29ffb08fc1494ffb8426191a4d1c63f0c8e18244d14ff9884a120a7f5c69119dd3fa62b784c89fcf0bec1f94dbfa5e244546df83eb23dd36fe97886e5222a182438c83eb1b7d3f966e78b3086b33ea41ac4fe3887202627f0c5c724453f7e2b18fdd80f6171c2654fdb8fda0b1a2e2c72d0b893f2e068861a9f930efc1f6818707613f1e1f586e90ebd15662b5855901c93f162d98b789f872164973417f8ca605fa78ac6551e293f060c683b09f6711242ce4faf8706376a7d4c24b04b200ca23dc73504f6194c23d86889f4f0fcc18483050d0d3e861cb89b89f3b1a647824f9b8dca4bc438a91af0e253e662fc86cf0ec93e3619c85730e313a1674280e48077029c01d4f8b848a1102413c82710bd3e2640587e09f0f10e43304f85862a464a7c1c13d0b8616623f6c7ed10c13e0692c886e9eff07c4094899a9efb45943844f7ba1e214e43d74f75889e3a422b3c5310c25155e2ab85669ee71a4432f4f718bea06349534f6f8a822f6a7b6c395262d3dae21884869ed3172c9794f6581c215e27aed28f021a038c19e4f5984b63d5e1c990ce9ea703842be4f518012261a7a7d1f110e21c0a7a6c04f03813cae1da924907613c8e18a87049e3f0bdc1d74dd79bae425278ec0d10c313c6e2a28f0c9e3314ec2fc86269e2f0cd420b46e78dce157c3894f1584ea1a22789c6c326b53c46361866e9e1f0e5c0bc4f0da1c21cfa785c1bd038203fc0584f0980920a52783c25d0cdd3c1618a877889a714ac269850a9e07021c04680c901ae4a82780c089003e3b7a77fcedb075d3bf6126935a96ab15142a48b549deb17d409e820f841e4a5c0e04eed8b662d5a774c5310c313b9e20a828b082d3b865ad869f17253b7e1d883b301163b6a76ec08901160eca76dc349069600ca76bc089010e07026c4cd891d51)) (q (ReplayFast.packedGroup 6 0x89e2fc862883f726ec49a41d9937623ba04dc09b001217044ca414b8ca222da04dc09b246a277204dc92f013627040a58129073a4aec518414b84de01a403285b314624cc40b185a30b421884794409b938200e4137806500c6026c2d98a31221a04f485c81768137270406e80d90c32052c03480651e8a41242d2903880731c7c04d8e0b062e42e404d80390b5e0194031839d02ed026e1378039013616cc48e89c0813700e418b871f04de076404d914083b3249c18b826f007216bc034806500c6076485c89bd0b6226340b8812906a224f43fd88530c56168c2d08f2883b300e438f809b8b5e16b201cc31701b2032c01c809b266207640fd822706ce088a113d33104de00f4399894900ce089c1b3914085271c8438f829286cf1c8438f89d7052706344b083bf23fd089e314884f10ae211440985ab07f60d8c69e41fb8072026c9988a3083b300e404d93311379026e01c809b137a1cac4e0409b813600e4518873103b2169c4bf85c11409076638f83170072281413780690b8216b48a090b91f3d052e0348065206e169c7a1409b80d2019c395872d143e00244ca85cb073a412c81b86771fa100f64b2872b12d500e618b803911e6254c1b3894c807300e401e80090e7e221c409887d0fea0c5c38f806500c625d41a792bb047e04a404d814b0b8205c20a5c0d90196088c0b685ac8137019c032806302de07c4149403984de00e401e83170e3e026c0fc80090296211c454414b8e3e17e44b0409b8072026c01e40fb847e0a5204dc26f0e7e221c40983fb07fe0ba40eb871f0bf221f43dc809b110a214c004806300b218bc28b80fb10521dfc6e492bb007e01bc67d8cfd02da340a04dd1fb112100f601c85f904de1c7c02c8893029620fc47784890e7e21f444288870f72214c409892f120617f42fd890903b20f2c1e68961114607e431789cb01f61e443c581f502f647e40d1803d03f6138c2a987e1013507ee47e854522fa24820fac7210e3e17743a883b083b3258487d88a282971ccc4974039862e037406c80390e6618644b583610e7e221c409806700ca018c0a583fb07f207c41868e3d06de3f6472388651e95052e033806507960e241ba403980721cc449780390e62002418b871f108e265201cc26f0e7e221442988ab1c92089c43d88430ffe21f43fa8009115a20fc49b8981112e0d3c95d8111007211c44438813110a214c0fd862d01f60ffa01cc1f502960f3c01c81d8822304442d54471807e0164097879b0b5211c4237931a915b09bc39f888510a622ac724871f115a278c45148ad8e3e0c5c423429387fe0c34149484780ca018c42348ab862e1c7c032806311e62534423c5c10b5a42e488492ba844f09bc18b873f110e204c442885310fa1fd4390806700c6240c4a88e49069e22b411f822726520fe2113c3cb077e0ec40c689aa800b148c1138004862f0c5c47c45ad8bea484a18bc5ad062e255c13780dd01b2247442386130eaa1d644f389e9128a1ccc38f88ab1173136c7bc48ab8e7e221442980cb002a02bc31386290a7624e495d89b71156151438988b8928b173c90449398a7624e42a28713128927a63a788470eb209bc4ab891d0e7e221442985ad0c5207c420b84150d821aec0dd49e78e421c7c7c185d70c7126de03380650336068473f491d8e6209bc2d9891d136d211e06c80211b120ee41ec87690ec6211c0cb85f513631a949044911872e3b52423c5e7136116b618b89570b5a23e4423891093c717d409e8e0093631c7c4d7c7c30bb5269e0a791f49123258444849118e621c7c4db891d0e7e21f43fa800912e2170448889d30b352476004897100d2018c2d784c7122300244b8843908aa02644d848f99382255c13785b3001226544ee831706cf4aec09483668b5b0e5c79843678b8248d218bc90304de0c5c49789570b661cfc43d87ff108e0d9c399836911dd0d9e42185b306ce16b2423c0690b4e0e5c6ac431792ae09bc48185b3108e24bc398831711f2240c4ab826f0b6624bc398891d134e037406c80670b823fb43098819087224424d3c9a7135e0e5c6af49af8e62247433c873311de1d543ac836706c635a21b3c731123a19dc1b349a78e6623bc398891d00d2019c03289a70eaa1d647ad806906c60e5c80f49a7872e4cba4bfca1900ce019479a86771ebd1246248906892af00244ab872b1bca26524bdc5f521d1255e1cb8957146200244c6871f13d21ccc4a487311432289413780dd019601a40338065134e15f42a290351f9e3d041b1867920461d5c823495780ce018c19b8298927b01a403192a29223115404c891691af0e5c0bb426f84de26ba44dc6990c0225fa137c9f300ce09bc4f380690dd61a1a137c00912f609bc4f188798c961af422a866884df45944f68f2f1b8a24f479989110e7a221c40988830ef609bc44d806700c6452c11f8245052e0a5446b8397061a0cb44ab83ff13d61de41e683630e0a385436888789e673cbc137916513da01a4033806307260a5c11f825b2076278c2d290a09e5f45944f6869712f61a3c4f1869313d63bae32590fc9b8b26ec4f9477d8e4a1c741bd426f84de37144f3426fa2ca09bc2d789ed0e7e21ec42183670efa19dc2d64dc59b8a1cc44f94dc580ce01a48cd436780ca34c2137d16513da01a40328f371eaa16d43be8f3f072e) (ReplayFast.packedGroup 6 0x244392811382a20eda075c0eb0cee27ec50e92f30cee044c2e5898482271a6c8e08a1681d7009c06980d5005209fc075815b1b7103ae06a802904fe023470784230a3602246e98115039a060c3db883309a1024606b80d5011a022c77b400d81aa034c04580891442003404887210e6a0542048c00d14420354069808b0112466c04886830e4a044a048ca21053e466c0c080eb012200341b580d701aa034c0468017011600a48d686c103a20dc41b68fa683a30354069808b03a10a7e0068a2101aa034c0458089053e1c940a8837f802228d214fc18101d602440068a2106d6034c00b80290d120a7c1b88fa7254a0db671384f91c02098c4df85a71c050a7e0458689001a288406a80d303a302240894181801a288406a80d3011a022c04481d10302178a0e8ca21001a421406a80d3011a022c04485e50bc2060638f87230e4e1a24089c27b02a1024604892a901d728848f1409181220034069802702b60234044873506da0dcc84087230bc61d1c4ed40918ce20dac0468087011236d46bf8dcd1b8e14840e884230122133c416882f22861ed423b8475022616842478d9b1b96164c6e1409181224aa44ed40918e5a02346e380871afe00ac00b84e309d2370c8858462801b28841b58061011a021c03e808b011247a41c5929d1b820dfc79080eb1b6a35fc6dd8dcd1b8e148421184d105de20c441788330fc61ed43cc879d03020244006829e86ff478c06b80d30c32023404580890bca178439383b681d70e2c961929d1b82074c3388061011a021c03e808b011226b47328d951bbe387c28d82ef06fe206c8a187b3228e46fc075819f1bee058c6d7437f811a3994211851b08ee11d42d285c306fd26b62d392a913593706338808d1c8639ec6e091cf1c8d39ee3968e7b210b035c84251cf8b4e4a421c5c72d0716473a8f4ca211469479e0458089203d47961e09202a39f09ec344872506ed45fe045808922fd407e1dc83b29c4f022c04483bb246528863988651203d0dae51091dd1c6a0dac3a691aa86d7035406491cf06d61cc4981875b0dca3b74514874f2412100c4b4833d11d60c54713436ba39e0dac73791e381ae034c30d436b81aa034c04580890e3e1c8c39393030d12478c3ad836aa3c7022404583b686d70dac0a851cf811202348e751dd8e5a4c72510ca2123ba47361ce91cca3bb281c3468a2923b7470451a51cf8bbe276a8e6d2c70e8d288650e839d1c69207e2f9845b103e2882717c7311c5d0b2e1de82cb05f60ed40f280e49d0b0f2474251bd877a46ec1548efea37700cc0ca8edea373192c01782ad069622dc8cf90d70a66065427048738d96118443951b5855a0ef406282e1020202ba8d9c64f049e28821e2c3c504a60b6a455c69b115546c609583509c6f38dc31f47ed858e1fb4330518d8a6646328d2c4d50d6146768058b990d262e6a331c4f525b6198a8cad2d10cc53a1618f8e84a31f08643205175855a497a8b3c245267503f626384c901fa45962828f24a2b700ac2435141843e3e8289bc57522193c3e1088f0ea2571ba438a511b955e1a345594277864a09dc14c51199fb21c4a862c56f05ba431491140fd820603f4264510d843a191a884c6510d6543a69748fd909253d7e35d86df0e263d7c38a50279faa3d1c1b190269b1307840ed8d889ef70f647bd87af21e20ee48745107875a141c75650e9a2323b52867c65121731bac35950a58792475a850c27b20c31bac32887310d09412e1e083df240541261ec8412a08f0fe436792c4a06f0aa486b50238b5e428280fc6eb0d053ff600d918e9fe708fc8514fed8be6116c2cb4fd98a72441a7e7c5390a6247b275cc1e71d713e7e2dc84629a3b160c1a181951a393d8e34c8aa49ebf36b48d790f09eb716f42cf4f558bca17c40cb48a38bea228a021c043219d3d2e02692389e83014c2cb4dd19ba20ed2798c6cb22b502ee36082ad07660ebc392812301761ada70ac6511fe5382e7988e0b1c293cee364866e9e6f17d42ce4f358ad2446a799c6dd23d93cc60d08e148007148c001406f81d201ba797c1c901f21e62794c52909093be688287609de317cc2cf4e99887a197273fc63f0216190273dc5bb0e8938f673d8ef9033a3bc270ace9903363a2a705c19f1ec5180630087089c03281c47582451255379632586bd05ee45b26e2c53125fd10ae21584629b1f12d48ca4d69819a03842bd4d3d83d604824f6c01913d933ee02a8033089a247250fc08301023a224f9c665123927b6017846293d73f341b1901e93d314bc216848693cf149428c862693bb1b0c91345ab8d7a16aa1b4c05d00be0da233ec68f0cf927063a7871a936f0e5c6ed49ab8bca18142ee497f8b7a33524abc6031b1e176a4a2c38306ee0dec14c83db066a473a49ec23f1b9124e618380ec926b08441e18fa0924316bc6e4491d80aa098a47ec6bb244d0d7e1dd835e8c7717b42b7863a91f317e42ed48ef8d324282456c53109c122ae2a1843d0e064b4c32e48a98ca21a12451d0990b2d224e10483dd0831224619480c490cb137c2ed485787720ecc20b81db2261211e1c282110831211602a8ec08f3719e433a903a8c5b1afc852462983b6022408591368bf71bac83045ab8c961aca2d4c6df0e29154e36f86b288e3179c0e3436f861a3ff21b3c06700c60a5a18bc2630529))) (q (q (ReplayFast.packedGroup 6 0x36f270fc3c11c3d453e73f857b0c7d3fde8a78235075d016e03f805b01d23fda8d4c60f2352177c2ed81e50e3e1d928cdd19b23531d34517519b8bbe176c38f87230eca0eac35c4ddb877e17ac0c68f0a937314b41e08ddb1372042c6dd51998c9641e48b9c451268d0c0e35b86b106061be288cd1190e350a8604182a0a2b70ad411e514f860a09fa8a1c2810e294506021816e901320241b2513787b241968328ea8a0eb086c83a512b8d7a19ba824c3b92091442e1229258a1ab372c39188b8a18f0ddc3424fbd98c6313c2d98c389f57460c8cc4f2d9f563ef41b18f2ca10b1a6c34c8c62a0eb0cd420d470d8e1a1d4a6e3c725068e0d1496c9346859f192c6e586c90cde1e3402682cf1b8d1bd639886090dea1d72832c41508263f643af5043886211fa7fac0ff01653fae0ae83749fd31cc43b04fdb8a4e13827ddc1bf009606f20e0c051009a07021aec3930bda05042cc87270b0a161c1ae4d45877a0ab48dc868b1a893ed61e086c723e53e0e08c81969d2f04640ed81969847308c74b8c7085db1adc17085332601091e12382ed1f061a7434b8ce29f070bb47c18ce88313181c0c44fa78d7e4d827c1c65b05da3faa7afc4db23853c8632c8dca8cbf3f6c32f4ef78c2207b488a4ee98d820ab41de82e09daf151438149c78d8e09544e34749864a44aa397c5cb0e5e1d22761c6dd02953a9e36383310e353a9637191a89d1f11740204e7b87120a6273cc5ed0c8d399610e91e0903b20741d74e47811a14c493e4db99b723b0c75382b91d79390e3a784129c7b158c85d456783ce159a718c3c3241d387e198841288571aec19f842b0d6120c6418913701c9383e2278ef09c171b3c2d543c7878e48524b0c3bf12c1380e2fa8e30899f1cfc43e87f5099d25864b08f831d723ba26fbc1ed0c31377e36082ad0d6d374e3c684491b9b00cc32c82b51b95051e0a38dfb06bd372e26d91ca9b8f02b408190e49b8b040c0564dc3877e475a6e0c6cd20850dde392871d06ed145e28b81d7105136ee18492809b7336e47fa82bd1f7536e615f82bb1f691e1e0f2907484cf0bf4387833c848f091c3c3826718bd36d60278ec09b671be429986b6800303c40004daf89aa366e35f91ec86bf0d041af4d7f8af635fc36690d49b2b13dc2bd4d7f8af617bc2bf4a17821a285a3d9c7b3030528be3ae871d0d61288e28c82f5228d285e17e914e9403001c23949f18a6e121a0f4c1e902b526fe0849172935b10a4934499186721c6c083829a930b1ccc1f488498dbe1d7a33ecd85109219f24b4ce0b1cf122a6076829a905b0ef441641898bd60622419c5f70a1520c630491d0905f054c093478f8dba22a2007c78f000e003c239482da1ae07941d7481b841619023b9c23f018918ce30b80d301c9186e98e861b0dca1dcc319933c8fb31aec17b86e30e291dce38f852b218e18647b281e71171186e35d87730ea61c4c2e187450e421b8437287d90bca3ae430d47d98d761dcc2e187450e421c4c37086e51d7218623b9c7730d761c4c3708dd90e36170c3a292c724fe1cbc390871f0dca1d4432387d9218e18640f385e10d5a0eda1aecfa906b9122e24b848b1ca51ede2e1874a89f713ec2e68dc48f3b09342334773942a1b9635d92f323821b7c7af8dad0e2617e431993308a3712d433444f98be2084c7f04475828a11d21b8c371053113460bc91df02e1133e6c6935a891f09ec14c4475878e17d476b4469811a022c8cc438b8a8a18ba006d2cf001a022c70a808d0116470c23a400da59e0032035c08d011602241d983b70ea21c9c2f0401f8d9211a2006c00d003e1bac035400d801a0e2c500869313f50e2e1c5800c88eb0034511868f141d11a62f9845b20f9108e2f685b924490e2e3478699142d01ae0068a2f0d32283a006c00d00d50db63628db281a7035c069808d01124192006c00d01ae00ac243800d01ae00ac1b6847e86e3094c19e436d8e5a442a18bc3b91f710a7e196871483031b048d5406b80d6007c3758a3480d7003406b915a801b389c006401f811a022c983400da39a022c00f800d24be25a2006d1cd23b60fd400f800d239a01ac06a80c91452060419e829f143a1a349678a06853f005c014873504f64c6418b41818302007e8e6829f12d20db4514892b010e022c1b8801f07160c5447583bd21a5007e00f808d0056005c045808907963b7c1db874f0e4a1ada1c5c92b010e022c8c9823f05b24b3c700437192d20354064808701160c3419e917f077a0f2c8c9823f0d820b821b6d1cd053e0354069808d01160dc43a8836d011602241db87271cde276a1bfc09509e90dc6045808d053e0354069808907660db68e183f2853f473414f436ba59e098a14fd1e707b228d20e8d1ad0d69073624e87728303022c044834321ad04567f4822282273a3c71e400da59e0032075c28f0cd5003600680eb0226281c0458089022a287403d89910d3628a40c081cd0e621b9434186870e4a0a2438a874f0769073603d899101aa034c0438017011600a41f983b9066e4a948a08e271f4223ac13189f102d63a942d889be8303445451a41518e4211a208ac69100f62642089c0d501a6022c044931f073a1d1c390811281d7004451a809181160224075400d81160224006809101d70fa46f7409186fe0036006836b01d60354069808b0112) (ReplayFast.packedGroup 6 0x94e29d860083f700f44b181fb12be1a4c05780db019601a4033806300e20a6411f830d067a095c4ac876710962164441886f138a1c242d792a283f700f44b180af01b6032c034806700c61a1c03886cf05320c3419e8f3104a625640fd889b12c907ee2e281d5a62e026a01ec03d12be019c034814c80e302bc1b3403d80e202bc0338063052e0a64186832d007a01a40339276807b231c11f8071007a1a3c4ac825b11e60d3c3fc87e905820a742d5407192d607ec4a6803d015e01a4033806300e21a3c14b829912b208fc387825b09922484479407186c2253424480af112a036c06c806900ce019403180590da60fcc3ad82990e1e1d1c135904d208a40ec7a38e3f03aa169c29080f500e11d1e0338fd48da702bc0338065204d00f64b280af007a1d1a057c3930da64ac44a6896b015e258c993895f00d2018c01c874512ca131c21c809908aa2562369d2b1129a02bc4b180630ade478a057d2b112d60e744b286d312a21cf4441877b00d2019c03180af116a257c8f18fef20fe14ec33c8702916b17ec4b540af92d60e744b280af0b6609bc3028952815f22d49588951015e25ac369806900ca423484185a51ec11b4e349895f0e621b4a958c5c11299253e21c853b21c902be05788b5873a2592057c0af12be25ac39886d300d2019c031868726321b3c4ac90a326564732369c06900ce1a6498c8958815f17e44a692b5015e09bc2e386cf12d61d7438f85ed116a0bc2057d2b1256a1b4c29286cf0d2617e44a885fd12a602bc0fecfa70e4627e2057c73d110a214c43e883512d622540658059002a253c1c585450c0203dc18688290f8a07f40cc80af2336434c2668e61118d4ad6349873d11061dec2fc92c3256a09ba961c5f91dae253c4a992b78b0627e295ac94d0d261cf4441877b0b8e1c0c29d85ed0c7d4ace346865ca56316cc4a84fe18bda3f82953c2b507693d360298f4ca5431b043a951418b06426a89bc3ad0e5141d61dc83d91dba44da7cbc337048d3bee1cb90748923086c20d42e785ce39b4248907a9cbb018c032817489170e4487a42e785ce122c72e4e55a47e4502319c55b0ada18ca312c6c90c49341e864833e9403114472a419f8bea167a000d04d2076148481d8f97208a3d1c0008e3e833b28040cf819d1df52806683819b1d3921b6044886c801f003c0058a008ba7174c2988432a53b0ef41d752978d8e0b7294ac5b90bda167a949d0990b394516030852322894a467d9859aa51b1ca42c5c58b0b1200ca71ec6cd1c794a2e084840906794a262fc81b4a50f191c0f0863e898315bc26052838ec219047cd863e9897377c29988b694eb2f7c53a81f918954a06360865905561aca869c3bd055a434a40ec81d076d03a60ca858b024d000e0748002a4fb195c32c8fb29e33439478c89f8a4f30f6479cc3b9075d017602e805f1e7104c609881b8a4ef413c3cd8fd4a4eb195c26f86b8a4e733cc67a868d19d9439e7ca90e6a4e32cac597868d164907760ee815a89af1d7c7ec87608887110c26b4ffb8e9a3fea935c08300fe3ad240ac71b0a1a040405c41a9902a06a2934c2ad0b55498639385850b0e3ea41e340b98a1a02e4285429f8e9e0a7a7e7cfcf0c25496629d90f2a18b1d443a785c72189495e29992fea4a31a4474c52498e6618143b0524787de4552920c5c11c1d48f62e0924a901320241fd52398a8a1c22919c451243948b63b088530bf23922912c6eb23d9227e34f889ea44714cc270521f810e0b628f1c069099225328d6c24904aa00ca8a7cb8f14a607e45a547ad99ba1eb45595115846a09fc18385aaa097255c8a74e7d82f6487a732cc231ab5366e375840e896701a42598eda8ecb1aec79989f10d6112ce23287250e4e04fc7328599219239f43a686b088cb1c9439085c10906119411b8e8288cb01a42e0847f01ae3ecc86485350666120c73e85c30b7a16bc39084651b36412c3b28c45199a1c9439386b11e661d34665859d0872445434f84b2a22b15242a18c6ca097170473e90c90e4a0e9c35c4fb3826a04fc0194f9b821646b224ac3d923cd122e24a848a81770ef405d49578bca255a79acf9b222939962e091e2920b1b34482472f8ae239921c6c38d0e5d099e08682669e0317cc7d949f38d8a3cd2119c383209501be11989f2806f00dc03745538d76154a449c38511253a5e0158f008667179c19941ab83563a5a90ec6bd23893cce35d8f32943f01fc50f516582064592839c3bf20e548562de923c90a304f44284f9ba64e3e6a699c5f51a653c0600b8f0089af17a426b44d38bd2134a6f1c60f1bc51f2e2f587ca885f1094217859ca4270ee476f48a991520a62792c0ff1e49009607f80248acf175c2b350ff80a243fa907c04f084e13f42314d958a4e3652906c1d72561480e0a1813702fd44b6212912c8f071d0443e885925761e0c32e51ff86221b4c38247c783f21f1a413c827212d1756393871f1d52175431c5065870641928fbc3c3066a085420d4d378d9a0eb469b8eda937344f44dc8ea6a3e3132c8c584c8a3d3160c4f151e3827e115c2cd41c58bda16ec0e291df8242469c2cc51db888a165a8ebc13d02f147462de85aca39f1ccc735834307d226728e6d2770e7943be2f890eea31f17c48c751bf8d9a100a8d6c52d1b7517262e4933c8a1317b42844dbd8bde)) (q (ReplayFast.packedGroup 6 0x1d8c1dc87690bda26c2034c6df13b9019e36f88fc80cb18143204063877a2b9201cc6eb25dd008636290ba802b11244014009804200241cc80710011000e1798002800b107c00240098012008400a89d70772008e35e91f2802b0054010839700ce018c14b81d50652008c245826280130084245800903aa00840338063002a008c194839704c60a5a004c0f503aa036c010806900ce01940318337072e235c088840900720dd406c931900123d4449b89810d26409a06dc02100ce018c1c880da81eb06ec1378021072203d2137c02103760e442d7800903aa00840338063066e0a5c4c3823f04b623bc4be41fb843e10520ddc5c1037616bc0338063107e24f414b41d58042019c0318397053106ee1cb802082fb08fc9a7412f8d821aca08ac095058d0446010806500c6087c0bb40dd90aa1eea057c6bd0ea5025e0a28f36807f179c917403d877e438a010c0af071202bc0048021007a0e744c6403d815e008401f803d0042002404b86c301ba16a44ca40dd815e0a2c010803d08ce025e004897d012e3a1c46580cb865a031e3b9914a812f00243478981264e265202dd14b00b308fc233403d804202bc01e803f872620fa01ec0090042261c02d897d0d32019c03190a3047e4ca40048021126e00f434c8dd50252428c01f8e870e7a221c409887b108621f43dc889700ca018c02c889b0ef218041ff83cf079a146407c8a2303e220a4063879f02e21e243da85af0b7a025c0be897104de47e43118111025d016e01080af0012261c0348067072620fc02d823f22961a4c4c093190e62265202dc0af001200844c38393107e00f406e80cb00c606ec39e8dd5022a21f4441888502520c4441a877b10a6207c4b7857b12ea48d42c185e725ae16bc2ce826f12e210e42a2885b036a3b5c27a851f0bfa016c68041bb8012261c03380630d260a540ea8980822b00f4004806500c61cf46ea88870252204c40f83ff12de07c40b886010b7a1514137409b8b663872010c09b00420364057839d047e01a403185c1098e10e408a8a311456427c5054115813601a401080af00c61704263823f07260e7406c84390bf604540dd836f213e1a4c8a589168377284c84f89f6822b249c5128a030882286204dc015015e0e4c010802301b2098c14592970d8e16a404d40d980d2018c06c4021815e019c031811500420a540dd86cb08aa20f206cc5c1259500860108115015e0e4c1ce806500c617040b8812901b207ec4938a0306a21fe4425865d13ae10e440c41fb8e7a21f442c87f506a2245c32e84391032242206cc12900d2019c031829509920c3429d80d913fa28943478a130bf628aa06cc06900ce03641a887f90ef61c1c367868703f6280c34989f683f71a643468a1881b3249c34c8916804304540fd80af01b2032c0f8816d02c6088c91a82f108464a5421c872701b200840cb80af073a0b5c4eb803d00ce018c1b18295061a0ffc406887f06ce284c34c89f686cf1a4c6c289fc86c700f44e8873d079621f4443885910260d8c1b3836f813227f21b3c03d0fc2026498888da86c719744fb42d78e461c7c03480670d11075679881ba822b0b5c05783930b8207540fd803d00d2018c46884c9022a0c3429d856f04ce04a4137803901361d7c3ae83cb0bf20fe440588110fea214c1a88627124e16cc48141fb81ba0364034806303f613e42e091e90b5a184c38f8727078e026c46882d70992099c3ae42d7865a23420fdc0af03f60b0636090a483f706ec468411581b2032c034806500c604540b841d9879645f20eac39d015d03d62e081411cb9036e12d8296815f02bc06d80d90196019403185c11cba05dc09e8222815f02bc07a806300ca036c2e381771cba04a40fd40f581b6171c72e8141120502be031806501b6171c0bb82131cba075407a82d702820d8c0ec81f101b600f40348063015e0f2c90d85a50b460b0481c436381b601a403182c106c50b5e07a80db0b8e39740a0892e81eb018c03280db0b8e05dc1098e5d025201a416b836301ea43b21b1c06900ca3cfc7a185a11e890b5e034806305831a8c26440f5807a07c44cd806700d2018c2d285a31c6a3f3481c86a3206a03d416b41fb807a07c40fd41d581b601c403280630b8239740bb814103e2249c4de82c1137625241b183cb03a90d8e094899b00790b060388a3081e303c407989ca84d718d499641fb80ce018c13540db807a036c0388a0503f609bc208800900d201940318177027a16bc3f7897103f2387479385a71f2107ee03280630b7a05da06dc1f103f610e400482c11cba16f406d858312e9036e06c80cb01b507ee01e807103f60d8c0f8806500ce0dd41e58a0506ce448472e436783e200f40948141133620fa1b1c06500c610440bb85bd0b2604f41378f8f03f21fba160c129007a019c0318141107e09ae89388e683f701c4502803d00ca018c6ab81fb0b5e164c13582c110d220fa160c73f10fa1fd40338063069e0dbc4e5426b83e205ba0fdc009126e00f4032806303f60f2c87a817502ee3dfc41f41fb801225c403281d59a5a02be057806900ce27ac1b185a51fa102be03280af1e7a169481240db9c06088a057c06900ce019405740719bce01c2057c9eb1e9101c698b8a14807b25340ea803d015e036c065806700c60dc403841d5815e07ec4b290b703a9) (q (ReplayFast.packedGroup 6 0xebc2a9875701b616ac0b48e1281ef002430292ad25060d6206dc1330796001406d85af02424ae440983f907f607c40cd82591abe072c07b83ed07d200142f38d8b08e20ccc0ad83ab219234b46a68d5904960b94290800e84b304cc1e592b910260fec1fc800500e21d6c3028d6314ea1bfc6ad82c30aed092e6af83330b4e43246ac419b827a4cb2090c0db000a092c2df8d5f186e0fb41f4800514ee048469685a71ab243248cd86eb24f504868d3923f02be34a469a819b1a7d036e1f683e9000a357406d8c37049604846af424b98be00143ad86050586313461585770a8a356a06dc0db049604cc1e5800500e209643ad86051ac6160c91a85ad02520d446ea87f510160fe41fd86fd14e909666ae83ed07d200146af82590243168c2d08d2d1ab248fc09090c90bc509660048d5f1aba04cc1f583cb000a30d412c8c310c3e188423883331ab618a469f42598bca00e43208c3303e24472125cd5d07da0fa40028b6116ae16cc5ad86050bca477c6af85a31a5904ce06d807117be2d0c125825b04b204a4099425b84964c5a12cc07107d22eb41e583510fe61ffc1b2826504b24c5c5f0424b81b601c45a18bdf07d22eb41e5824b02520d443f987ff06ca099412c839d17c109660388dd50d2641845ee424b80e22f7c1ce8133800a160c0388be1000a269439f888510a621f441a8071000a179c178859d17b210e409983a1049627e41998bd3099a216a125c5f9036a0b1a099c8b908e24a245e940db80e2092c06d8f6d17c1036e71383410776001406d87570eb2466c1c984df06b604cc179424b86e21ce41f583e9000a092c39887570eb2466c8648f57047e096c07682471a96428c6b78d7b0cf23142125c37101b73d5c00487391c4e0d041dd8005047e096c125825901b64a342c5802f032a194445c83b51356091c23186af0aee35dc8518d6b1ae21394613437186e20e5487a437198be0dc4186831515de1b0415683c486e3389c62f837106820f2c1fc880b101e21643bd83910d9e1bac3828f59048d0e4662f800506b231341c8864b0ca23154123865d0e1210e429d854521ca30aa1c8c5830e510dc600483ed07d60f2c002871f0e3a0a4c3ab875913f229dc45b919b18562bbc26684dd062a025407283f9101620d473084f1189a14ec10e90f286cf1bac0a543598c0a1d72179c00906b10b1e5e985e9225d0b0e2f484db0d7e47f435a40db8012092c7d486572519018e2b386b0800b001462086bb0586036c61d807117ae16a438986e5061a14ec6218c2f0b664ae478688130bf239cc1fc400580e22f5c16180051b5a018c186831515ca1b0415688b70806434c35a865709fe22b2031c00501b630ec0388bd7058643c41e583f91022214c37d82f3101e1dec3848c23000a1cac06d8c3b00e22f5c1618dad0bf218b45368e490b5e1d12002cc4305e635841b88c3f058e0b0c06d8c3b00e22f5c4bb897306ce018c57286c1055a22dc94092690d6a399c3928c3d226a3fdc04c800521450d9e6b0873d110e204c441877b062a0bfc3f083671aaa153c0e482911446448c682437185e60b0c0388bd720c2052c5728315050e3552179c2c3263e310c3498699187e30f46838a2085870b0c98f8c4285871b7c62086eb187e1b3c34982c683ff3c8c1228f8081b70bcc398872b188607fc36787550dbe1d5c06d82c7188107fe179871d0e4207fc06f80e307d60acc207802f103907fe00482f30e3a22dc572807117ae1cac6218733176a1cc461f87210c3a25dc4b9897906e212141cc87630c16039407383910d260c541b382c70e7a180417a83cf0da221f4443853b0f3220a43f288130f9e1f141ff855103e207fc3a6874f0d7a191c1d78c3d0b5e08d404c88ef000b35bc0028d4a83ff1acc14e82c3012a07fa1c8c00906e225e41cc87630c160e421ccc00906e20bcc38e88b715ca01c45eb872b18861cc461f897907960fb41b3839181ca31042ba86bb0e250dc6179871d116e2b940388bd70e56310c3988c3f0c121d8c1e5836718821aec2b0871286df025468b43678d263c12179c36305e618248e3436387d61bcc3af42f385e644ec62142f3801225e41798c410dbe1aec424875d07da47bc38942f385e61a643498c3d187e1af4188c6eb144243248f642f3801201c45eb89790e7a221c40982c70d9e1d743af81ed079603941fc830d062a2b9436082ad21a622dc35a80a305af195c45642c78e7a220c3bd807117ae4734791830d15ca1b0415680c5078a08fc8a58b5884df0284869407180120ee41ec91e700e209bc302860b0c12443c62182c70ebe212436786eb0de6310461f80e50d2647341108710858f0024038826f0c12182c1ec91e707721c8493c82b301ca088478b426f84de443c6218c3b00e217e416387210e3a1d5431c8c2f0ace16cc3588f0d0d7e1aec61142c784de443c621807107b20ee43af88490d9e1bac29c8c41187e1a4c8e6830d217a105a137c0710c1a0e5c00483d923ce41d48248ed50e4249fc159927883ab17a40ddc6bf2411044614e8e0a81eb1aec2d4407187b23fa403880f501b71ebc6218c3f22fa1a4c620407181b601c41ec83b90ed21d8c07a8c3b22fa1a948c48c2281b70f643b186cf00e2036c07ac7c30665036e3d78c3b185e310c8be85b31e9e310206ccea90e3e17944d7407187b2) (ReplayFast.packedGroup 6 0x31142f385831c8a176a0a0c0b525aa013489540719172136c8e58fa7056644dc29c872d0df1008e0048001188a26640a08071004607b42c185e7049606c432585c3246a165c029844d1db61ca43968619232e137419f424b84960eac45c41b1800231142f3858300e2313c0a08c61133230b42a285c31c2648d42cb8f710bc204a4029843914f205ec0ca805d223e06c2125c6bf09b6372c35a8651232d008e0008141188a059423883330742170c0118e128363377c578416593f21c8c0a440718282000462289990bca01c42c185bb248a165c029816503a6109c2f083a9075610a493a872d232d059635e864b24121d4c6f88701073e16aa038c001188a17940a085830b7601c20a0c00102ca3ef4004824b02ca16bc0008c61188a26642f292d7027e49f42c18597026a050435e844d24123ecc76d82b50d66465c0d887008283000462292d702822d8c0948c6318ae42146ea424b82ca00047de81650b5e000462285e50b0601c20b2c00118c60f2c6308c4502ca313c1258b6304b2179c12d8a7904d6315c35e888124122f8a135c001188a179c2c18c63210a1e0a12dc001188a313c2fc8583031a22e478d8c2c84b300040b28c4f18c231142c1833313f230b42bb85451ae635d461c90c91ada169c69781611ab505960008c63188a092c0b2425184d648d2125c001188a31841dd824b0046315a125c00118c623bc11f8f5684530254692419b811e0a74908416596c6160c73b82f0829317a426d8dcb0756177a099c6df0ec61d7438f85dd025b0e8492140db8012162c432803280e327e482540378bca1814391871d0bb61aa41ac4005877e48aa000c0050b06179c000859d087248d42d792a900e200dc06d812d028e04cc0a4819b03a6112421381651bb60ccc2f08d9114e617e40bd8bdd185239249278e1083a7002423188b9032a37320b2c0050b064aa42f380010b3a04b40a480db006e0bc491a85c30892109c0b286df0855066e5748d9115d5052600487310ca21bac394834906963b6c7609275075a1782099c0050bce00040a392350b8604cc57741478d82100a099c005000248d42e1813321f22d82099c037000a000491a85c318aa160c2f3859d087236aa096c037000a000491a85c30b06179c2ce814708ba37ec0278ee9025a30ac5b08c5515de0914687809514ee0efc0c68ef4825b00142c185e7000216740278dfb1dd2051c01b92350b5e01c40968b4315aa373c5ed412d800a160c2f380010b3a013c6fd8ee908ba007406d803705e248d42e185af025a2ba4613873f10fa221c41a88130266059435d81491b861c745388929109105966138577048e314c2a28d76829300dc00285830bce00042ce84390dbe1aec6e186b114e213346d14133800a4aa42c187310ca204ca096c005028e160c2f380010b3a10e491a85af025a36445ae8651000a00742c192a90e6204ce39484b3144104b600285830bce00042ce804f1bf63ba400e8439246a16bc6e7878301321a645758a2115da1944864876481b700dc00080050b060bc491a85c30b5e179c2ce8c4d188e036c0a38dfb009e2d6c7748dcf15cd048602e872881b7002400080050b060bc401b8c47246a170c62685e70b3a10e4954809918921cc43288729144210bc76d4037800200142c182f1246a170c2d780db006e1cfc626403781b6001400092350b5e1cfc0048071000a4aa400092350b86179c82f85830b3a11843258edb0e52048409987311ff20a4c22d8be1131e262c61b8c5b14ee2d846ac8d2903f211bc096812b1a7e057c0b58f2501d233f468b8033006e089493640db8002001491a85c302ca052406d8c3682cb01c406d8bd48293002400292a9000248d42f3905f0b061674230864b1db61ca409081330526116c35e82f10b5e05245378b5b184a372411f91b525aa0dbc57341498012221c409888510a6001400085830c964aa42f3859d08c2417c76d87290526116c91a85af01b629ac61090fb03f239241e5838b0bf245f461a40db801221ec42180052552160c2f380010b3a118482f8edb246a16bc06d82b50066362c07485f90291036e00480052552000491a85c30bce417c2c1859d08c2192c76d87290e6604cc35e85530d66036c3aa81f5247e092c696413380123b6c35e816101d23834019412180124aa42c185e70b3a118482f8edb246a43d41af816101d20942000d31f0001017600491828003001409f80010012179c2c186050b7a39fc4d580f712ae494c199863f19f21c7427b857b056a154a000c0050bce160c000812100ba1782000c009000a4aa493e85e70b061d3c00085e1074a1ada000c009000a179c6f1874f255249f409f85832192136c26f8fb31db638bc15a87290aa61acc39987550aee469c70680051c26091c0b4816502ce000202ec009000a4aa40a0927d027e064c0c6858302420ccc6ef860d02661ca41a4834307520eb48d388490d72372c8cf857706c61bac05a8263048e039413f8d311aee351c6a88d251ace35c4073805d03a6144c11482ef057a0a82099c009000a0484199860d255249f409f8141032606542f387210e661cc43ac8755234e12141d786b1067e490c15982b5046a053c12380e5006635ec6a58d671a6235bc073841d05ea074c33c91448243002400292a924fa04fc2c184db09be3ecc76d82b50e52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49f23c4c00921fd1e16004926089af002426b4783801246b23b9c0091f651d9600490c48eb700247bd47598012480a3a3c0091f351d1600491188e77002469b472d801226e2388c0091b6d1c060048faa86bb00241ae46ff8012371a37ec0091c8d05fe004817e8daf002441846d380123a92357c00922711a960048db48d1300244d6465d8012211231ac009142d18ce0048dba85970024165462980123a12311c00920ad188600491ba8c3f002448f461b801245a22fec00921d117ee0048ef88bc7002489f45df801237922e2c00919f5170e00488a28b77002477f431f80120c7a2d4c0092209169600491308b4700247ec45a18012215a2acc00920e5155e004905a8a9f002476043d580120f52290c00920a1147e0048dbe8a2700242ac44ff80123e5227cc0090aad13d60048fa88993002476d44b380123b7a242c00919f111be0048d3288bf002496c442f80121e4a215c00924fd0c060048300885300243c2441f80124852190c0090641107600491ee882300248b5440f8012430a1e3c009235d0f16004916c864f002419340e5801203921ddc009213900ce00480328743002484c41cf8dbe0ab40e743998dbe22dc15687250e3a470c86b85670eb9073e0e7875c872b1aec79a4393877e490a1c8c1f90fc10e0630285be86e3017445b436f8fc20bfc0f8925886bf18144fc43118012268a177c6df0c0a0d6401b917d0e3e154c1d589aa858f1ccc16342e5899a3cca16bc6bf21710b1e00483df20c9096e35f831083af18241c041cfa3860b5c2a940e781ea039c38941b18a7613b2096c0090d761b7c38980f5238228bc35891af0e3a2122087c32d01e9039e00487330f9a46bc3ae40238ca21bac35c4001801200044c98999132e311401186bb04b6192c1638c2d0b06179c0d8810f031a06540c98a79039e137426f85d71db600cc11282b508fe16ac75280e7025a4a745788141012a348c6898d191a36075c17785210f2904b60008023188a04b408741cf801206542f3864b0d76160c0d8919f056a42fc019410f80120004011825b0d7631144cc82c70bce48243258583036230b423885e1028e137c5788edb021e0edc2d583b50e020efc8738a7902820dba087c009000231144cc802304b60b1c2f385830bc2137426f864b0d7606c423f814715e230b437d82b50d5a0b94839803314f2050408780951a16349c68c8d1b0a460bd436b81cf0f66219a163c0090c96136c8e582b5058e162c22f921c858f002426d864b23960ad445c82a1058e0e9422f844b2375096e0118001188a26642c1825b06830b1c18cc44908ba074a12dc001004631142f3858318ae0c641a0825b1c2616bc1af8e1508d631745b183710b86318a1b8c68f0f050d7e0008c450632008c2f386bb074a1d4a12dc00906320d040008c45031a29e40ca8c2d0bce160c62b802313320ccc05d8af1012a0d7c1dd83a516c63eac1228dfb04b6343a1afc001188a008c1adc5e724850d060008c45004604b62f3812c863300040118c450bce160c62b84710bc2384c2d78319080e2d8c1ad83b3077a0d021adc0010046315c156834195e2373c30d8c62863316bc0008c450bce160c2f084dd08e2008c35d920918ae0b941799221076a2bc41dd8b631b9e318c2dd8df685e71c941a187010d650b962f3839f24850b1e00488b9032627e426d85e90d7627cc872856d0c663a9415986b48543002445c819513f2136c35d83ab1f561ad4861856d013e1f5206ec2ad1c42377a038c095048a36a2011c001188a008c2c185e700e21af432581b105420374161c45b059d03760048001188a008c2c185e700e21af432581b1054229e463089971332264c61680dd01762bc405a80951a320b0c26e84df0bae3b6c9098d0b076e2f8c0e7847f056a0acc35683151a3600cc6938d15021e148c17a833d0306039c89442c38012160c2f386bd0c9606c4150919f067e178415a82b3074a441c29c819500661be4340844d086d0a8600483bf031a3dc426f8ede81bb00046168c450b06179c03886bd0c9606c40118c611332362c2ed85bf01b6137426f8a7906920ad406e8f390b562bc405a8be3012a0c5468a8efd215d06c623092f70b3903760048873237901c60008c450b06008c4cc8c570362136c4fc88b91ee205ec0ca80bb14f22bc40e2808f01ba01c402e804b1d1d07160048dd308ba1e320d8c009000231142f3802318c2266461681b1189e15dc2a281c505420efc0c68f711f82137426f8e131db646047dd42a1800230b462285e70b06008c05d8a7915e2025468f826b816a096e96a804b0b39071601181b10aee00046168c61189e15146b28c57188a179c2c189930bb616fc6ba84cd1c2629e40eb85af0b86318c84288ef0e7621f44418885106a1dec42992051dae1c241c5852505ea07e418c41b1801200046168c450bce160c01189990362181c61c825b017629e4578809504d616ec92281c51c26165c2f08ffd25aa014c0ca8d211a1200cc2d284251a3509ae0008c2d188a008c0d8825b14f202ec578809518ae179c2c18c6118c6421406e817b080e17845b18e13048a408a06ec00118c2421462285e70b0609ac2d792350b2e04a421c81a701ba1972135c001210a318c477873b047e091443e8b630f72385c1af425b877e09660c68f710f961a9c1d941b18002) (ReplayFast.packedGroup 6 0x1e43d4427793ba0f4c13b492f8b1a1ca2418cf6522051e566cc82de8c9f42fc00686690e46193c3ca466f801a19bc33584610c3d191622d924d1fd9189603786c30c49186689e8ea70e8e387a269c4d30c31189600690bf08b61894334864f0ee515b62b6855b01c9132e60c869717c50fc619b923a84fb01bc361800d0e6a1914789864900aa42fc13e8e8281cf0344070822280e71ccc1f8883080df01cc073806e86ef4b5402184ca80e701bc039897106ee224e2b785c721ee286c8c585350a6e38da431c69700010f7634e886280e701bc03980e7801a1aec36f80e680e70f740398cd4864f170491a892f103101ce1ee8a09141a0c9c60988930d2e315c1c485c100f6329c2d98073155647a466048fd865a0312449c3dd06ee339a396c4450a410f761ee868f06ee0e246558cdb0b661c2e2e08d5c87bb0ddc4b543db8bca1d4a1c2c5b313950dce1dc83d31f5d0c9e47e806f06ee00341c2848b11260f7c1ed83dd0e5a0cdc1b9832712de14dc2e090f686e70034385852d0e8e0394083899105320dcc139816f12e704fc131495f878637b2449c8fd00de09de19b8893070a10644af8277060e3faa4afc00d12be169420c48fd91fa01ba4b8c37712df25ac62b869719cd25ae347869d18b925962cc84bd0b39258e7218714892316f410f8e78864f003419380e5138212424afc9c10825256639185da92a72aac59380951909185e06680d10c2d25460668f1c929b1aec36e871284fb09f44a643ef87e20fbc4a2494d8742188a4a4c457099601142cf49458abe15cc072493785520b6a494c74f0e29249e1f283e701c912162c78484924317cc44c85990b2e11243b948998be616141d0877308ba167a329c6550ca51e3e30c81e70bc11d662fa87230eb21662329c7230ca61dcc2cc47898d8a36c22c7cf410b31145e3a687148a031e242ce44f580aa3c22249c32d252d123e2c1851686ef01bc1aec73504f61e3a078c1ed01c901be078869900de1a3c39c824706ee00341ae900b19860e242e3807b091e2ab400692d72496347440c90db088a1dcc1398299052e0c3411f87830a2a2ca43f38114891f084c8eb44318d3a00021bbc0f10d1e1a640378377182a03c434c868f086111ee9748539092510c600683b9058e33c21bbc0f10d1e1a640378cd70e72091c6548377155a01ec1c485b30d3a28441c785c100e50dde34c868f23d2330a037c0f10d3a01bc000422186860f4c4ce8d9e80df1cd4006827b08f60e2403d8927091e0a5c494878300de42c419e80cd021a17042688a1b0b1e1e22037c47b001a1cd41c4827b124e01ec14b878309ea123c280872506ee01bc4a283dd08fa226431a84c481ef01ec1c4800d124e0a5c34480330862131a078c22101e224843998739126e091c2e380f7197924de850892199d6088607886930442339c3998739048e171c07b8cba88f30e0c006821f0b8e01ec0bb815712420eec50d90f723c2468c23c918a92430f6c19188b4844303c400689210dea491c49b83df25d2182c072822107060cd420c49378d3e248400080f1248e24da42ac5c710360eec42a40f78bca03da49bc5c70e6a003413d847b071201ec493848f052e1e0c19e90b10ae205e450d85950c8d24861bd869f12420002497c4450ee52486078892108f609ec39a800d071201ec493848f052e1e0c494833d1f961cba494c73512512486078847b04f61cd4006838900f6248414b492985f60bf48634927868e4382490c58325ae04d43c447ef8be2171c3f7881b0775247e1f4803c920709f4840486b8ca2188a3bfc07b027a170478745179bf6461a280c38500f6240a174d35111c103c607882e919a10dee1e983830a010ba63498ccf071214041f48cd481e30e241bd886b0e72247c123407383f2272c39f8e3b110a221c078807310a6204c3bf862f1c9243ec1748516923f17046ae89178b66328a435c3890a020fa4675437b8d261ce41bd82470712170465085b31ab90dee1c4869f000211ec28083e707ca1cd41a1827b06f600340aa807b091e0a5c328878321024a2c43585c10e5213442c784ca921333443498cce9207003439a827b091e1a1419183350dda240c1ee80e49207003414c8375066a055c07248f38d3e0002477c3bd2009239e26f8dde91b704a479b48d787aa16ea468c397257d107e1cb841e91971ffc1b2425184a216fa463c6dd244d22d610f93248f0b15a42f7864688eb11d43c248ad8bf205ec23848a38dda1bbc07248978dda4c1429791ec912b07e4436c0951a1921a61ec83b90e664ba4434849280c71b7c35d884922fa1c8438e8063076121a6883925e90cf17b42de82f10e3e1b5e40d86d6872717d41c946d79f8e1b5a40dc60b103520a61df882890cb4bc477b8fce86bb16f41ae48578d7e462242ad10d01c91e663cc875c908b049c7478032907f0c7419580e4907b033c85944e98b7a088a18fc187063d135e20484d689cb13a441e84e709ca3b1241ed02b09d63b22274cecb207e13a481648318c161d82414c13d0bea084c2de81c30c8e414c0cf481d89b63dc2401c5d5135d186e19a861a8a0f141c0cb834b1d59036630280d88fdf17c4188451fa5e2182c28f47c5820202ca004c00925251ece004886c8f5f0024946458b8012162a3cfc00920e91e6600492828f2b002494847938012)) (q (ReplayFast.packedGroup 6 0x282e2c58a0a8fbf06443ef4a8b951611a2380c03309be1c021e3c8490eba1c4c1e380f495d716d464c4ae98a720c0a56acdc50a152a2e3918e6e83d307a434c86931819280e21c806c8293181401b835f0292455a06dc6050bca280c06d4a79851603d253bc28320c128c639f887d10b228c40004a75876a29c47c14a738d32332a50cc10d14310fce1d783f314e30ebc0f283b494df44d48bb86b094db04348ea8f1f067920fe41f829494d709d414a4a3198ea4b9c6604a2b8da626ea512c01b05f112be32c84ae94330bdc19e4a17a0120d5a50ac095164912be02e84af011627ca2c4c18d0bd6162426f85e08d57038c67f46a1819e034437c44af80ba1aac35080d5095d284e02190aa942317bc897440188020002505c4df086d281636e8da085f30a6c17c829693fb424c4fe4a038bca362a250c4a124e5037e06f80cd0679075e71883e107c616a41dd81d6932b1a3459544a18942265246fc8a30d0d0dd6209828106e912c614691f0895f195c4f990cd0df112b626c91ca8957195c35c44a98d2632ea250c6930d32339a24fc4d9233d123624f84a1096212942558e4e8803388c20088df0919129e35d871a894744d4240833e893f128425184a7093e39b2251ce53095a41a220dc2110835128625784a90942128c73844a99cd212a484549fd98be30ac2a28c4c8ceb1afc31b46198c324d12339c6730cea19dc81e46739f9a19cc7eb49f79b661aca4f9c6b30d6a023402e41cd839a0002257d06d20ce12bc7284619a54a18624f5d27b086d045e204811685cf045c20a41cd839a0b9a246c4010919275e4eb89eb095e128471949eb9c7e128c818449d893a27aa4f8c45b0aed27ae71f9045092e40ea2bec5411919042e085857c93cf40f47eb8677209d275e8228e39095240b2260c5ed0ade18ec2609287222d27461f492488c471ccc1ac41c3827a070a0bfd26702fe188a4e3c43924611f5e2f991be80cb179403242eb9d2200020e5c5451dae0e2c0da870913ce0bac0e587d680eb01d402b49c58116021c17049bd81f244920d1ce491cfa068a4d2c13d077a3ee44d2877293771c4438b49b98b6631924d8c0c901aa0cf24d7c731135b19bc394401f803e46cc44c8fec934b0d2415483b5105a3e0a49bc031065a1e0c36383bd126d070e10985f10792070c052925d23a216f4976819e92e304a46ea461f828604dc30f476b8ed6153c6e044758a922bd217cc2f904fd025e7f18475012d1f2622d8f3a804f009c3e4473b80d625c21a3c34b068d19be390866e864f4aa419340218ad20082002c5eb000903761de80dc85db1614780422b85da1aca02fc05f045516868f385a087470e8c39d42cb810e0b2a4d1c6c92389071695481c48c4301ac310499d8d8246d22efd2cf0bbd16ee76e85ba93372dbc3f08aba93331b1c92a47a78d9a028c3d3466f8e4e19bc4d54997910e204c441877b062a411c791499387da0fac180475984ea264a37bc5b317710c4600685b90eb217b430587310dee453418846f78b7217c4006860b0dee0c424cacceb0d1e33c216ac2d524c507a6607868f182905de651868f1951045e0bb811703d126364c686931ec5264e154823c9323113c4c741a582f606924c7c5c114352636556868f154d19163648644930f2de42d98b8e8f3316cc545468587820ca4468460b8bda16e400687310f32182c1dd86f722aa0c1434286870e46363c3c04917930e1a3c48b8cd0931744442c29160930f32a42d98cd6822f05e408b81769303003438f8f1507411ec61e3875c8a23113c28846858d0e1ec43428d8f200525f61d089798b8216642e091db0ee525de1e480a5138d258e04e89c68f930ef401780190b7612cc152818f01c90c1e09487c881d30d2c07440ed80f60e5c19b829b053203b4183830512c525d6303871092e30efc2648fc0925f149490648d78772235a493c47d0c2523ce2e08818905f0e5c9644795928a1c621bbc31b06ed0b6e3ca82da88170e5c20547a98d9a4622337c6050cdd1a261dc841e8cdf0ea43b0450783ce141a205c5f5078604f410881c31caa06f20e6c1cd0816392c2508e56893b415471c849d20690d1e0c7882e82ab1d3c1098ffb20a647aa07bc665125d01be07b806f001a1af4233921d1c1a192c399866f068e1ca41c481551d4119362d5919f0de21382324c04d00a2070a2c3c8550c121e62212c6492632109474140f780de21e4479806f243a115443180f689ff161c312427788aa01ec2e091610c9a161486f40f781ee09dc67840f780de4874233825d0d7a3834325800d0e6a09ec44b9319096e109427f80f721b119be1a186888c4b0974126803289970e841bcc77305e109de03782770d860de438984cb0a0317b429c921889971b0c2f68501217e003470680330e360ce46ec80e50996119a280c01908c21404337437980de1b0c85f8277001a15d42b08e0d21520e8427f803306f2119c33287d901ca05640c78773024d0de63618e0d217e0034854803309fe15842ba85ed0cd23c44004871d022e249c1bc4501a17e003433487230e3a1402265c28b02b2249c847427784ee21e4037427d93e21c4a13bc06f0d863834312827d20f200341c48277217e42a41d0877309fe00cc0aa81270f5216bc265873f110a214c00086971562336c645820383f2080a3d4c17302ea) (ReplayFast.packedGroup 6 0x2ab46ea81291eb52ab65b385bd1031036e2338739066e003434c868f0942091c2f6849908ae330c3378c9f01b621541388936893316e440c8cc2866f43e419b8001093237540948a032529126619b800101da1cf4036843915de126252fc3eb0ec5126624c8d050b721e0440c871f1712265c55f449989322d1a24ac6bb092a0034347869d14be2ab45028f3518592ab635d8c8b0e1630a252fc69d14be28140004a5f8d3a1a3c35d898711fa2eb40008da10dbe2ac24c3c6bb21f22e945ae870b8dbe368224ac8fd092a43e43858afd05de25c67438af28e172dcc1778b66892b23f424a856f195601b469284eb1aed12560008337887a01b217cc6bb1ddd08de2db8d2c81db0a6c683829b072e2c841cb846705361ce4385833701da091c03d82f9052e08dc171c23524f103b6233849501da0a6c171870b0b5e0e5c4c38a5f0b6e000403d8970930f119c24a80ed0e1643e44c34337872e12540768467066e4b2400085b71c351c2e39c8467072e346462b870b048d297e54e8c771632025482487c51a2d125614d8d070929254e1cb879e892b0b8c14d90f9092a01bc34c868f175a019c5948ba1190e34cc556449585360e5c5908a5f0536254c24a85b7000201ec2d78971872e1e7c3908639247e25c40ba4a5fa1f20a6c4a984950b6634645b290f90b660e5c1dc83d920923b7476a8efb06461f1410480e5157a2df45268c391cc512560768953053612541cb8b2101da34a407683d920921e7c3e287210c7249e491f823514be16bc62d4a5f848a3cb46998a5e892b0e5c24a8b218e661e7a24ad0f9122a0e5c2d783b907b241243cf8ed51df61c841048639189a1254618923f00f61d8c0ba860d1f05254e4a982e3872e0b8a4a9c29b21f2119c62b80671a0e20be3478699233a373c594429b88ce20bc1cb829b05c602cc4a98d16948b16cc653482f948a1a64347882f191e231c645482f948a1a3c34c8d2f1a4616bc34e8001105e0ddc58588c715692c2e3478ab1956234cc596482f865220bc07686211a4529160768d23148a31f42d98c6a948b2bbc6988d23164216cc2d78a451616343c64c4d33848a397a522ca45048a351a55acab51662332c687c245012a206496a8d0e9a63348c59085b321f22e02590c0ed1a4616bc87c8b9715de2a8c5908245012a343c96a88191971348e62b86990d1e1a746978d190002348c7f24d2fa1f22ea45d288c78d76231a696c43d26c534a67438af48b0316041c542e387820ca436082e29a4f43e45cf4d23872e0ca49644d1981da0e5c19b92c905361aec7e940ed81da344e1c18d0b80de3582076c0ed072e0a6c24885090a5615ec173c21f072e01ec2e382e69a030e5c10f85bd092214242958a1700f63402682c73d24622dcc21c843d171a341440c4d09975226bc5c44d0787b24b32682c5b900010a6e03c833505353406083857a892b0cd4191849501c933fe7438b8c81db03b436e8cfe81db03b419b83d9116924de32c915a925f00a449b47598caa1d6216bc65105ad1ede1ce87b6895b195c25640158b0a0052422c2ed10892346430866090d343e48c3486585ea24ba3acc3490eb10bce4348d9e85431aec432424b874e0bca0b2c2a1049605921d1c6511b350d6e04483a28597040416540ed86b62344076862091a30cdc1dc88d086b703b42338a3107720d6a67fc3371252234267ec2ad01761da261bc6bb23823cd2577c2ad133a31445778019003a00fc2708725186e4882270cddf1896138218fc2ad01ba407c4778533063d33ee36082ad116e20b445189f699f30f2c36788ee95fb3a1c57e4cf1887a0002260c819098132ae3e2831b094d32a61e19322993f180c26e833298cf319c2d98c7898d309cc8ad4b018b6a2c02627c3891ac1187e391861f1e6d188674d8621189d257e2fa895e9427059c50946218b6a327a22cc2b50c41111e22c84470ab1155e15a855698c7062c10749d393a64cb2630c6df0b5531761dc83d900c5316e6ea8129246a2c323a8c397043e171c62d42e785ce285c3a8864098b701ec1ab82e70ea2206a62bc3971ac131565c185b716b1313662685b71dd930f6104821b1879105e1ec83b90d7a192c76a87dd082d314e26d8dde84570ef4156822a98a326740278ee8989b2ddc2da8b5a83bb082c10e86d282f305e40ee81748607136c7d383030d4214b405c4c49856a0e940938032988f17942ee4a058d762812620c0cd1ea530fe01c85d3004530f69678c3098773fd418d8646987314b429587628acf159c3e14bb58e9a48920e7c2ad176a073a61bc82d032d30d615980e4986707047854c318de61bc407242d5809a0b52493c73125de1d7c34181ed124d30be35d9298985707e42a485b70c5d309e39886c10dd6489401c875f0a620f8c30949af8b0600dc4d74c258776191a610cb09012a31a260accd3155207e46084be38f8a0c6c38b41d99c9207e42fc81d907f52f862f2860521e605b431f4bdf87420bc2289c513218129d61568a7497bb41ac63149bb8d8a1b7c8e0856d13752f661868d8697af127400045878b8e161a505ca0b00652f563268427233d2f4e2a1866297733f6c3894bb58e3a154a5d6cda70f8a1ddc05980b5052a033c00d827e96c3115c01f4b578d661ad432b84e095e3046c0194aef933a012c7744401898e1002576c6d30d65))) (q (q (ReplayFast.packedGroup 6 0x368400086971975130e00686bb0c3a25fc92a8765000225bc2da8f331c2628c2239c467002618746ea81290166470443340b392fe02ca1bbc4670026329c1bb8ca308e61a4c65080390c0a324a239c4670026375409492d719250dde1778c9286df119c009843b173e11cc5cd836f233a00e43028b8486df119c009873d1176220c5c2877b0cde0ddc1b78ac288e70bbc5c2443f8876004c2338aab087e11cc4c680390c0a2a4a239caab1166147c35d86df154a3684431443f8026119c39e88bb11062a4c3bd82ef0cde2a9c1bb836f147910ee07684670026304c4ae843f0876303c0f4869f00724b3451086f517b618141f590ad176a215221fc46701da004c5a58dd502524b5c5fc443b8bda257435d86df0b7a219c36b813f026a1e4c38f89f30d62494c15a854e870b2de44708b8e830716cc0ec40b39baa04a491a8cc081230ddc4ce8725003a1382009d0f9002601bc04880b315de01b46ea8439025200fc4b840b381da0244059801300de2d145258b6903f22dcc39983e911762bbc424899a81670244009806f01da2bbc1c2818300de2dcc55d873307d221240598b6e83072bf4399818312e10e165a28e8715ad0dde774899d2442434406282cb003207940cb8f551896180c26e8958834743446ee80c4812343e404840db8712473a048c01300de01b421c81a3087a00040488dd502524a5401f8e8707d21ccc57788491476036c58681f916262bfc1b4c5b30b01036e0768ad8812303b40d1801300de01b421e800108720fa43998aef109202441b48377168e2e0c5c48abf062a036a1bbc43911e50da65248a51146e295c18a83378a8a1802048c09107d21ccc1a185ed00e61d842dc8609259a1f341b18c251ed630c41dd81050985068e009806f01da068c009806f15de090e03684391baa04a401f8e87162d068e52d8b5300da10e421e8001171a1cf42f38583103200fc43e88850f0216bc09487b910a6068c5cb41838b0600dc4d6412b94aa2e8456283911721036e0fc85451ef902ce4cb873c81270d8c2c340138e7202cc00980930d321a7486d8001191e418413a832718e1024e00980db016643e40498e8702563754094806d0872060c12188bd061a00fc062897084872a0451c80c5061a226c67c8778830704a401f8c6c825703b40368dd5087204a401f8be4812703b45a28b6916de292c0fc873d110e204c1ff87e1061a031455d401381da036c05990f900261a64347869d00020184095809315de2ca4598906104ea0c9c58940938d32373c049879882571a6454f809315de2c72049cdcf0b5e0adc1bb8d3280c31a648058b9314ae2d3c0fc8ba916fa16cc04d921b00bf17e41e58fe8802703b406d80b321f201b48518439087e10f421d800100261cf443d87ff06d2017c7438dd5048604a4030812b012600fc5778a3a81271cf44438813110a214c441877b10fa1fd43dc91b1117a07e48fd90fb0ee21dbc3b683cf079a1fc43da818323f2024c3e884eb228e3b5c292862a82573a1c01f8aef1619018601f8aef15b1017e076873d110e204c02f8061025607e41ff830d018a23cc5c487e1157d04ae4798a4e80c323cc5c1405f91e62d1a009c0b301da036c036843d0002428c21d843f087243e41c283371d0e375409488090026208440b81f900be1944375803f124d017e5e785810b662eea009c12904863a1c6c2887d1106221c3dc885d1026205c41081f9025647ec87d805f0cfa19ec03085230ee2004c402882325f2026c2394821807e297240bcaef159d0cde87c8b3f1676291c0fc83370b010e1659a8dd5025200fc5d740b381da036c05986bb21f20e14006868f0d3a205c41088fd1e6a03d463c8a7f061a07e463389ca91fb31f46168c6b0b8216cc95d8dff18e920865b68f3516e5205e5f68f3517d10e1607680db016643e41c28e870e7a221c4098817156203d4186832d07fe2bd40fc8a38902f03b447e8ad6892b22142db8820870b2d145b48a4b0e7a2214443885310262dcc0ec85b316c902ce24a869d0d1e003407686bb01b603cc0008385102e385436e8f351f1a02cc47e8865962e0ad419340b3856e369405987fd1a66221c55188e1151d205e34786bb102e219436f80f50e260c34196853b147e2c6c3e385b31609219647e8b2c902f1a74000868f056e36946e78bad0ff216bc5858d33107204b40d88a9500f610e426f916083631aec36f812d0e2613340d843858d7603b41c28f3517ea302c2d988fd1b9e2b821c2c6bb1832299c1c286df056e2f8c69943859832043c56e40f38d3a1a3c00686bb21f2000440b80f31e6a03d452a8b91061a07e41c28b7a81e71bec87c8b971262296c4968ba503f21b745c0807b0b82026c2d98d031af2486c4e580f310c9205e87c8b531e6a2d3224ac49500da375421c843d025200fc000807b0b82131c40b90ad1e664582404c129007e2f1224ad0f900da10e421e800100f6170447984c7171a42b409643378b662cda06dc49501b60cdc4048699191e26bc6384809955a2022558caef15f92ab62f68dd5025201b421c8f5a90130cdc87c806d08722ab219bc0db21f20cdc34e80010d3203b42f685b915622d7455a860b259a26bc830864707962ff413281f110112ad65778ab496bb1a645e889af17812ac634c8d0881b7119c39c80db18fe43e42f6806d0872) (ReplayFast.packedGroup 6 0x3e40fc8f2f0f9e210440385510bfe1b6c0d88b7486db0d2c3c14149910a214c441877b0d7e052426d922506da134e4e381fd89b617a435f90e50f1a41f429d81030e061b3c0fe91a90d6a183461a436d969e2e4c5be8ba103f216cc04c894f0c5d04ae1c280cb0e7a221c40988830ef6090c0308a49149e229c52b86bf0292136c1749225146e04ac17f894f01310be617c8e8704860184851823f06da2b34239c6bf077a0ab477480a9014612b404384c90b7629c44c98c3109aa1ad21b6cdd500da04a421c803e85f3032c1c2824300c22cd44788b3f05f22ae41748b3885f30c5459c8a47029222f459d424381960e1403082f9229608fc12182cb877a0ab40628ee9095a021c05484c90b761aac16542f9975224cc5a982f908e62b2a17cc73d11061dec43e88590d7e33fc17f85e909b614ec4c1850a8197018417c80cb077a0ab467e91c307da0fac26a89ba81970be41b680cb1719031e18680c688fb3ba40d180a909910db61b682f908fa01821b6c06105f217bc7204341855a0fca17cc06105f20d041b684c10e7a000426985b71601134e1c2806102ca221c409888510a62c3451d81d915b10db61c2806105f20d040b286df06da3a1c39e88851176214c62a8b47170607645274165a3821b7c7d387230e3a0594424434185f2018436f878885f3018417c834104862b2a1a0c5f30cb633fc069858303d20d02261c2b50b750be603082f900c24abc2b4865b063233fc58b43198b060c6487244c18dbe0db2258c68f0d32330a24cc3d90f4911f62f480d305d111ce1748b8c887f0f2c966438580c206ee2f981ba860b0ee450842f9889e02ca174c4db1bbe0374391816484070ab48688c4b24ca0f520f4c4db0d7e160c22783331172079c26940618cb60182079c2ad02961bbc1f94061a1f20182059c5b909810246017819680c3018404880b3002608fc851869d0d3237240798001069e1fe44258661087223cc64a85b3196903ce11f8dc90b5e428c00686bb1c2a3ccc79a822f0c420c9c856807b21ee098426340b3802608fc85186991b92245c009823f22a237242d790a30d3a00041a787f91096198421c80b301ea04b44f4828d098d02ce2d78819198d0246009823f00c2428c34e8091047e02cc851869d00021a646e485af069e1fe4425866108722064665860b1fb902ce851869d00021a648a8834f0ff2212c7c384988123004c10186bb002608fc6e485af00020b746d086e10ade12c2030c0b307ea02440f480f300c107a6048869d0d32004c11f915103d2402c6958ba90bda182c2dc906106ce2524116826283d3004c10189868167024434e868f0d32004c11f82f901660c1400081e905d2301c6e485b317e50ba600686bb1e6a30141748bf083d30ddc5d981e9069e41841c292cc86ef1aec38543058d3a1a3c34c8c1d183238541178001064e3002059c2f901221a64182837701650e163f982650796232a059c067002608fc6e480b3122d0dde048830500ce1a3c34c8d0701b2330a182c2f901221a3c34c8013047e0c141bb8dc919be16cc6574377918e1aec8fa8cc6860b0244006868885f3024434e868f0d320be45a78b4d1686281407942f98122004c17c80670166402a17cc0910d1e1a64697420385f2281479986dd05023822076cffd123902ce3988a770f3d02467f9801381da119c009809117ce29f40598c7703f21ce4642820318ca16cc04d921b0bf20f2c8be8fe918fd080e0488467002603b45f38a7d016631dc64281f90e7a2214443885310262bbc57b87e1190226e40ec40b3a1f202ca0d8c5b5220102ce048846700262dac64280b303620c1463741b185de31ba059c09108ce004c6ea812925ae31ba048d0f90026119c04880b306ee06c46598a93198207e42d988e11102026c44283cb0bf2214c8be838b197906c61c2837708ce004c0598091087e179c954858308e611f40d885af0b6616d491a858f00021e4c4be8349056a38bc2a9890883634aec39f812910fa221491a803f106a214c21c81b10b82000434f820319a111f6009846719aa2bbc0fc85b3164e026c90088ad1c2111ce2338013012202cc1c2843f0e7a3754442812910a648d401f85af0b8200041018aef16324b54114443f88ce004c04880b306ee0e1454e930f1556238495d887d110622140948835104a1dec4298aef246a00fc51e8439087e06c4553898d0d3e2884000847d096d10fe01f8439246a2a742e080010a82425c71482ff154a17e49788aa68877183c1f6917c870b0ddc23380ed002602445c7914f070a16cc04d8885173e2e142fc88530bce04cc1c58b9a86ef119c00980b30122326c5448b7903f2324c233801315122bbc5818095118a04a491a803f25aa0dbe686816d1a2d02ce0768467002602445328bef1696300c2d988e1257621f45fc8129106a179c2c18aef0b3200fc56d85c108723dbc1bf40918876004c233843f06ee02cc1b78305197a024434985ed0b7a2c3c61d8cbb012a0c5468a9061050e345a182c00d0e7217943028039048e171c397881b0c7e30c41dd8763060a0bec6c1436f8e7233ac250869f000233041938275069224da059c43b06de119c00983770c3a1cf46ea80b3025211cc65e809105e22c3c38f899688e70dbc6ea812925ad0dde1b7846700260ddc35d8473001a130c17786df1e6a)) (q (ReplayFast.packedGroup 6 0x418c88a441da43a119c29392ff0236222c2bc8471020e1074116865d0232047c141816e883b149c2bc810d020e39ec90e84270a4e192c23392ff0b06046c238841d08fe05342bc810d020e179c0ce84070e6e093445487430909107639490cb0246197208dc08d0c96046c20391d90fb2107208dc527243a4bfc2eb84670c96174c20381e103d6181c7b284bf097a10b421886dd0d5a37bc99e87372196197408d8170886348742338055084e24a4259442d8c961b0c3ee908f142d101e361917d0dbe14c490e87130e2a4bfc30785de84fb08fc02641b9810e0234286413186ba04c435d865108d23cd479986dd1c2a17d432d82ad077e41c427590c90d0637ac38f85ad1c062584509843104c2214424e8c448263194423486dd1e6638542758651037204c434141b9885a42b43b8855682631c7c4f140a780aa115421d404d80de428a002c1cd000a1b142b280a70876192c8b94005826210ec0238055003a0734002856f129a1aec13e4005826210ec028804d000a0734159801d088e1aec0238055047e022c4018f3322c216bc13e853b128a061c3c381b9080e07c465c862f109a1fd41a78b8c84fb09f4262445f8abe1602223c803025904c60e6822f0116487422f81311e960acc0c289448263073490e822f0116111c0e686c3011608bc90e845f07561c4c370871b05aa10a409841cd877e421c2fa822f21f218f44b980050876011c00e891d056617dc1df808b0c9207040ed85a50e321b7424081cc8e3308bc21d804721f21c64145891d0ffd169687c86bb1fb6169435887230f3117de1df808b0bee20cc2b68841030e070421d4841877e3a7a419c6c5014e482c8cc843a90071aec3568bb88f631b0c6e1443b845e43e413140638dbe470435d812d01ea482c086852700c610ec2a9871d0f62212221dc43b085d018e09686bb2416149c07a810d21f21b7c7ed8b570062007421a842f04c60fb400983bf00c50c7e1de83d9063e33f2181c5e90d7e314c18145d58baa0f641dc8095056e06642f3880304d618346998d1f02163b9a417d2210e4a377a413d0c91e523fe42854823877a0ba43259269055a21d425685bb09920c24910882d0682426c80e4817848a205a410c2450cc1084e09e83bf042647aa40bd0f91681158e09e8f5a8a23158c2884809862a1fb23b2c02f0ec9125e7959310833b033c8db41139b3a067424b8112900f468493d875c8fff275c000447588ea15042a18b1c88eb11d457c46f98a5a1be23f9c02d0032098a30fc4550c3e19a20cec19d1ece06747498ef28fe3165c22687728fa31c8c43983a08f9f17b42de84cb074211342cb412b8bda04aa3c0c4550f011ed64f48f291ff220ca3d2c45b1345109639a827b084a487215ec2bd1fe11e7e3258fa68f33098c48e8df48f27195c4738a748f1b0ef473545818d761602137c34321a21bbc91083e50f1a33ec195826e8f1b195c0c5805d0f0602947744525932a2cba199c52506651e262fa81431e9a3cda3b8c14316c11dbe01f8143026e017450547458ade3f843a2863a87df1ccc42486bb07de482a3b6c43d104e49423b2cee308c6166a397cba70d1a2e8a396c34321a11c2e0268dc48a03158428087168deb1614304457d93fa33742be8c5e8ddf0d0c1f490d08db724bc01946378be62b5431b447b97ba33ca1efc3df08f601cc30d88b48daf0d0c63446a588da35ba33ec08b010e0b7a310c5ed12f9182e74891e913c6111439184e088a702a42298e3c8c13112407784d913d5180e36f8c2f10921d740f6856c80ef022c90f4057814a095403b84570286015a2e1c72d0b8517fe2278fde842f17c41099170840f04243d941b7840e085c0db45818da61c4a0dbc6bf036e4af404684d51455029e2fb80a7111d15662fb80a71119154641480ca8a4b2ba4358452389b200ca275c62d019500ee0a1803a89a70e8409044c38a6a14dc3b143db81960f6c35f90a6863f0c7c86944b181de49bc15a803288370f0c1cb841a88b330c447743db819625ec36083da8887150c00044319ffa27b435241cb910a214c441877b10fa20d490381ca87b7102c06543198986156217cc5651321090e35f8c31234904ae2de86468207160c9548e2b07721afc0f489f911720f6c18c8195216a040c0e240cba1f20184065812b0d3a000412182f9001a1afc25890cf056a17cc2e0889912f10e1621f836485f3003435f865b09b60ba4912882f0b5e492a121c0cb025629cc065869d000201840f4d24b0b7207a2095c0cb0d3a0184095814989820002095c06102561b743288ec31c2a3e9c14e81490aca1c641868b8d201a21920a4c431019504ae065868f001a0e14030812b198e159435f85e909b60ba422190e50a1a02e422980cf2002040426489c108b20fca095c96b019701841c280cb048604ac0a4873d229608fc23982f909a61cf444288531baa04a4743806d08722b6477892410b5e16f40008c591619134e441877b09a50be603082430256452c11f84731baa04a474380cb0cb623949208b1303630bb42c1803f1d1e074a0a4c73d1d0e452c43e8883047e21643bd8473148228ec35f84db03fa489421c92b3147d04ae17c838501961cf41218061025605245c4873d110e204c43d884311061dec27190a3047e11cc5a3890b120e2afc7ce8f2305fe1f841e683cf0a32) (q (ReplayFast.packedGroup 6 0xf1640b8bca85e7136c36285e90ea60e942c18f78859f307c67081f9156d0b0e451814a82af176484d40af8c96377c127825f2372137c019409b8c5a0b3a049c093015e004c11f809b02ae428c5cd4157812602bc0098257015e295c0498b6f158e02540098da71a4a026e04980af0026295c04d8b9316de01bc0658b9b243a11545af85770a82095c56392d51bd102be0ab8b9b0bea0efc057415796fa026c5c985b30e7e21f40498b6f02ae3f0c5af4157a3d22e22030c01304fa018204dcb89124a2ea42de81568127024c40e8b8881272e245d48093169e0b0c5cd82f30195024e04d8b93012607c42de80651711024e049871d0e6613ac72c8b9a8127026c5c985f3124a0f140499012878b026c5c9873f110e204c1fd83cb0ec218145c4409b94ae07e45be809b171217e495b438183f24bd43a083cb245a22121bdc0290116005c04682630d821ada1afc031003a098a01ad19d00690b7e05282de866308fc22042ef8d26452a14dc5ef0be2004a13bcd490f36279a12cc78f0c2102b600c834b244202b2117c53901c907ee0378e86838b0924703412782ba049a0b2c68b045d057e0fc88130f820ffc5ec88fe81ff331407f85e7028d03fe59580ff155e07ec60b815f061a0c546778cf3198a1b7c2f3816505de1aec38b8be30266322466c86a3112905ee2f68f5a82bf33cc87c8ba302f603fc5578b2b1912025466285e70b0609ac68a8d17051634cc0af417b83f6305c07f8aaf0be6331426d858306be178466c817b032a07e40e283ff011e34e207fc0ff06f6331414d8ce5066233bc1df8277079609621bdccc506eb17ac0a3429b866233bc0fd829b19b2305c34586bd0c962cac18a8375233e16ac26686cf0c5a32242a2870710de21dc3fa88351026216c1fc8439079619b4235823f069e2e8a1bac29d21f22e8c1988cef0d162cac0fd8c170c961af41ba87f9101e1f840f889d319890dd63f48dd686b7466482e43318d761f2c662429b998a0e046794277869a07ec60b8b2b1ffe3e120fdc27703f60a6c89e835b03f60a6c19882ad0dc616821adc29b1d4e07ea05dc3c121a20ab447780dd017612b439083b324ca14cc2fd90af06b50c0e1e086c1055a23bc06e80bb0f8614cc35090af05b50a6e14d827703f60f0467e8cf2853709dc0fd83c105360a941d9818d19890ace36684f90ab21daa14dc27703f60a6c0c382ad203d0a6e13b81fb05361b0486882ad0e4a27da14dc27703f6287431480d108b109de1ec8cf28443065438041fb83f6088462e8cf283f72cac0fd8aaf19de0a6c64490f9174609dc672822119b2151466285d519e509de13b81fb155e2cac1108cd919de0a6c64480950a8a15dc15992d51a3d0ace14d82210aee33bc66c8c890a8a2cac0fd8aaf012a44ac6d38d1e8537075466242218772287420f41fb8786331467983d904b106be02c834e82bf119c67240ffa1f22e8a078c52b01e102e65a48b93062a2b0201ac72f1739000e1dc83d3070607ec1dc838307a6105410883b906860c5c1638373035e0e0c1bd90f924be0acc15a917507a6000c721841922f202e407f829b00de088419f86b104c624748448375006a011c0af841120824114818848d0841088614d823f00de0e0c20c8ff521f21be439e887d0fea4114110834f16e5088682084e71d9903fe1e98383000610648ba8e4322f202e47fa83b906860c5c1638387082502e60d7838307720d0c18b82c706f60dcc92f82b322ea0c0c358871d06ea088420887d501fe02e2181c6f90d4202e2001c3830606357c8ba838700060cd41dc8343062e0b1c0d7838324be0acc6cf8eb9078a18442e780b90859000e1818335035e0e0c1dc8343062e0b1c1bd837324be0acc8ba8d9f00de10c475c925b078a186c29a86110b9e02e43e2829b05020a347ea849d1c7e413c81d80031d9902e635f80b8886301bc1c1904c86070e0c68583430bf206bc1c183b9062e0b1c1bd837322ea0e1c666842d0bd20dd4181442d8f8a104e68b8ab71666025464843758e461c742ed8220835f497c1dc8343062e1a9c1c18d9f07a6105420981db0c3613740d781e306ea10b20d7c3b907060f4c20a8d9f035e4822216c3d307720e0c20a8d9f08260d0c18b81db0c36137426a82c7070e0a6c666441d800a3ec21dbc14307410bde3ea85130c2d0b4619f90ad05a108be3258875077a0ba415688b71bbe127c2dd84c9231a4884101882d01e6426c43542078d96192c34582ad225608ac6e58c5083eb1a2c67e41ef8dde208a0c8c51d212905661f4875e82af17b4302858300ca39fc4ab820b01ca30c452f415389920eda08dc11b011a1b0c91d87131bb214cc35493470cd64bfc02a81530bca175c103864282a725d4623824d0b15046e04685270c964874233811b25fe109c0a985750fb211c435781910c49054e90e84670a4e4bfc08d808d083a054c0ab879d0cba056408c81f482b31c7c32586ff0d861f7c4a282f70e3e15cc0f790dd0bba0564369851683df192c2184157a43a119c02a808d0c961bfc2b986c30e521ebc116822f0a96055c5764153811a149c90e92ff084e054c90e846700aa192c264824d0f5d054e20e864b243a119c08d8407085a093425a814d097a149c97f808d0cba10c43ec894502a607bc86e873702c61d2a218c1910fb22512216c281045a) (ReplayFast.packedGroup 6 0xadc39c804d00de1a642758063079901b63818f990c4d013628b8741009a06dc87c873900da10e40998b4703fa2d9c2758733130a265c1e641fd8e8221f47e182ea826743e428b806d08721d0443e804d036e18b409988f7168a16241498fc30002160c01f8771026e04e62648120826707ec28b874111061dec02690f90c5a17ac4438813110a214c09c8093026647042fc860f0c1a189c29d8711185d04e67ce82ff0fc20f2c2a281f112024cb41df858902720c62026c5170e82220c3bd90f907221ce40658a4f00da013421c823f03fa004a28bc1fb21f20e442d98a4d03f616dc0008a031d2107ee87c806903f63a1c6f086990d3a335c000906104ea0c9c65a41fb856e07ec275806283f743e40fd806887230664065806f1d0e145c11f801300da10e428e90f900d201bc45d87390e7a220c3bd81fd130a000c1e68391168d07f604f81fd0799147687c80690332032c037806d0872004c5c68583103216bc3a0888510a63c6228bc199009a032a289c6c522a514368fd88a483a3022c04680d501ae074227cca8317d607e463d409187d60a942dd809107650aae01886c10cb20aac1db44ef8066132481b44e9869e0f32273c08d0a450ede35992230d6d08be1a78068833f067c9849313076d07860f0822e89bb025476344a78b06458a19dc5730676129a262c6cf025d12ce2818576895f1a44000421d843a15ac09544a3a1f201a224fd11b1551123634c80fe89030154434446ba46a45043b2819688d317042e141df80de1cf20b2d0eb035d02e60b281df0171116685f852088971aec3a244319b2e2082216c23f1ce910a61df85f5031a18b40a3820e815f4b3c05742df87920b7a210c6910ed9106632c86d6882b195448141598e660562209c5f50ac5104635d920a85af0b5c61f440f805a24ba1f7c2490eb10f360498ba6878b1bb46d74395899231221b8c08b0aad0d0634a903284571b0411541d7a556075a181c651095d08ee14e9094845322240fac64b259e377c345865d104646e20f7c3970c3102ee05d830283bf0f041ec81f4821f212c74c4069821e2e440348367172d043e04d8069172e077c5ca8693021e2e4a0efd31f172d026e04d8b96814f0ef41a0409b81362e4c08780688137026c5ad8069014e2e3c0ef8b6900d224541748b8283bf150c21e92511156217c42c86cf107621bc38486c1055a0c3435a90d3099a023c27740b9a05207ba04dc09b171e029e4158068813701a47b48b950132454421c823f08e63a44009406980d22d6c0028b950b964bcc5cb4069972e01a45c88b7708da00145ca84890e56201c04d8b930d2a35ba04dc005172a1b945cb4069800a47745ca4005972e00140348b8f01961ccc56080a717221a3c39c809b1726077c39e89971691026e5cb800500d22e3c4c280ca80d32e5c05c8069000a29440538b9115822e4c3498b8301362da423381cd9b4e08a204dc45b013502e65cb80a71722073411d8b9301721a4c39e88830ef61c14367879f170508ee3258b910dbe31844c2917301de08d42518fb114f209da0e6c00514a22b045b484671b4e02546928b97014e2e4434980631725070639e887d11061f943bd8111a12a0444791416b84760734630400583822e4c0b58b9718c20014233416b972e07045c980a7172224545c7868f00da05ac5c184eb0bd604cc1498de31f8e1b7c5b4860d0e221e5467841c18332029c5c88ac1121e244c349873d1106221c3bd881303822e3c0db8b4923fe3c8c7ce82ff0fc21b440e489bc8383192c3168467172e24545c185eb0b12063414983bf186608c40e08af086b31b0c30f907886733bac83c40a7972e24541ca80a7171e0ce41ed8b4909d62da459d8ac10ce2243c4898b9301721a647ce8601239a0f341e7853d0a8e456219cd0a1172d029e5cb83390d7a433c1ac8467243a029c77043599a0e1af4867829d15820ce402c8b9316924254726873c867324542f18b9683bf06dc5ca416b972e247c5c141698d76192c20e8ca906b502be057820682cf306c51487ad21f233245d382e907fe202c0be8aee81b310f434e806c806f26bc01b92d680cb308454640378bca00dc0b590f3255a378c31a86f313a201940b38168806f179430280d9026600dc337816b00ca43cc0b3862306b21d8c38f89ab07561acc097874f07d629b40b4c169115105ae956860502d61d843b1871f1356076c10e8c3082d7087495686050bca077c31983090e8e1d5c29b863f0b0e2f840b58bd683bf077c1f583590e3e036495680e5052613a44ab42f798620dc2179c3c515a508ee361861e838f47041f741b780060f6a0a9c5ed0b7a190208dc11b0ad248ec19681c70212046c2f7864b0ad244bc96793471e0e37cc0db844b0b0210440ef81db02a5071e325811b0bde15a496786c31b7a071c19693471e0e37cc19c844b24161604207919903ce10440a9c6ad02a5071e08d85692475046e85485ed0c961b0c08d86b704764b3c3e7411b85e61b0c38a92cf0e3615d4369864b0fb219a408d88af01e207940e342f385e61b0c967811b24aa0e7c2d586e10e1e10a409542f39e660cfc361864b08ce0a3438787dd11261b84361864b0cd2462c5eb422187ae4c9204fc2f30d8a17a426d8a8b21aa3c847af91cb0d6a08840c987230dc61b4c2b685db013e0bda208c6c51029))))) (q (q (q (ReplayFast.packedGroup 6 0x10e40be8467001e1b6427988ce801f20d4042807f09e6267a003c7f51b1a08ac003845d2256003c26d87e500fe020c005400f88ba1f9403f80830cea012c01f800b939a1b64469400780fa1fd417585f30d7e08ac0038031005e161400a80ef09b2195c224843709a618dc285868109761ed2003c22b0fea1f9403e83510252207c003872307420ad420c8169029e01fc04184eb11ba48444ff85531419001e3fa83510252207c03e82eb0be608ac3dc8ee30b3a001c15a8033001e13f404080b700fa0ad401984fd02d2053c04287db0756062c061800b00de406482c83f71f4902060b48081010a3ddc3ed83ab0316030c1b8400f810201fc0078e8b074a215a007c07d056a1fd41a881291dc60bac00780b782c22112007c07d056a00cc3dc818b0712002e0b4814f00fa13ac45884cb23f62792003c5f30fea0d44094859d060e18b403f808501063adc26a87f502d20d440948ee30be6167403e82eb096e207c22781d3143e3ac4003805d0066065c11e81e503b60a1c7598e9507ee3aba003c08300fe287c0f18e8124d600b40c7808300fe1fd41a8812900fa001c2d38ebb17be184a003c14f016e002c06080bd017e01fc0418007001e11dc34b8ebc860f021404184fd1a9d0bae393835102520bb474784c8845705a444388130fea01f4156822b095a363423e422b8fea053c11583751b1a004a115c169029e221c40987f5269e08fc0d180130e4e1c941a8822b11b50b7e0578d4483670d3c46141af82d20fd436082ad11de0dd41754169860e053c0db81b3141a05a4033830682d305a40a78307035e06ce0b481b321f2248c149c467047e095c21488e283670a4c183814f07e227744158467036601bc90e88c704c21854829838f12720b7a0b4c14f060e05a40ef83db05260ed44e6442980fe020c29f43b5829e05a439e83738d3e21e4000429385260c1a0eac1df029d06ce0b4873d029d05a618381b302d20754149837287170d3c48c4373829e27341b983da83ab053c0d7c1b713fd05a687c887d0fea000c0ea882b0fea05a404f81af121505a632581690d864824040807f010605041c58435076a0edc2e88e88876b0e2c35689dc871705a40a084670c961b0c79986b1071e24e490e82df07e2146c8bb4169823631740b441d5835e248a0d9c307029e0e2c1ed81d5076a0adc36a83c100fa0f6418f82ad19fa407c0d98752876b053c1ed8a0d21f224c443e839b8fea06ba1c8c07f01060b120eac39111a621f441a81d5119e481c46c803711d90e461cd90f907210e6e0a783db10fa1f9403f8083058a08fc1cd83b50fca020c03f82c5047e053c1ed88350fea004c23383c30bd6267c1a8818d240e04a40de821913c90ed643e87e5010601fc162823f0fea01f42338351025248f40d8439b88ce27321c8c14f07b621f43f2807f01060e4448c438b80060c1e183838b076a23240a7806f00fe020c743895b073621f43f28390876b0e2c377896c8737053c0ef838b860e01fc041838b119215544ad81650fce0e4602c82c4871701f41c5895b0d16208c05789548717053c065837512a9053e3db814e85d71aac5ab41a7a1f224c20a7c9d905d6259c1c58a27029e22fc03f8083072223a490887eb0f7e069a1c8c9d90716289c03e808500fe0e443de883914660ba401b89a9240a27ba1c8c9d905d6259c0a788bf034f020403f81a723f604a496b89ee871727640a788bf05d6259c1c589ef23f6027c4d487bd1072021403f84f10a761044519438b93b200dc519414fa1f20efc2fa814e86e340847c983f7200d053e0a7875286334884156834b07660fb417b4307a1f223d2181c3031bbd0bae14989d900fa0e6c3ad89de85bf021403f8ed91d550a4e87c89a6828b4a940e840d9846e0a4c026813b028a03645734145828a0a4e02680cb09d608dc14985f90b7e2bca149c0cb009a13ac11b813b15c62bd41df85b70bea3c349218474846f0b040654145828a1a7411b414582760002087c10f110504ee06591e9009a051409d8b0c828b032c0a291e909d601343058af2828b032c275860b0526238443e87f5019647a41df85f509d601340a2924305bd05168f483bf0bea0bac7858129028a0d4455f42eb88ae3a4216fc8e1110a214c2d9923f162643e434c838b157e17040f883071ba90a4e026829305be2c1c34c873d21f22af46ea9231025210e401f8afe85bf0e4c065429381960efc83b85f509d61b04156837505560a4c7208c9485271a642a28601061a0b7c234413b819613ac305409981963fcc04bc2ad0d820efc0628ee9034627141868101014a0d2c3bc82f707964052026c1b7012e0184275806f009a3a1c09d813d1eea01a45a98b630e7a220c3bd8ed3175204c45d28099087200fc5c6409780c213ac037804d07223a1c87c8a5a80c3025c030427d84fa004a04bc393012d07f63b88589031a0dc426483b4812f025c026865b0e7212840fe873c812f025c026813103fa238439e81310d3232ba0fed0f9009a21f43fa81fd0d3236945d441fd91061dec87c8097009a3a1c5b98ba924720c540db8b52812f025c0268cdb0262337c34c8e870945025e04b8de1009a24cc5c681fb877e160c2c4818d12c21e242644133885200fa026c1fb009a09146e485b31d0e0adc03784eb00c61a7400080cb0d3247a464a404da1f2) (ReplayFast.packedGroup 6 0x3e44308859102621bc0d187050e4a131207cc36701fe11cc15689db256610e42e0819f15dd03be1a7882b197e1fe4425876706ce03fa061cfc903160aca05ec0ab009a4c7c05e80c318862ffc0778131162a03e42d5413197fe04c4325919f243a280492b4131962a03e614e8059032103be98f8b1517fe013465f8e5b1f160f2c96680fe818702ac05e804d0186403c00080f90d9e03bc5fc8315026201bc8e64131a01e2fe45df86eb0952023a077c467047e192c90e86eb14022f5414e80ee81f30564807813117f22efc18a808f0d2632ec8308265087e47241b2408f800a0c5480789c922961de46ea873d239a180412082f5079e04a443e88870a321f9440987e103e203e43cb87910fc61e2c1519211011e06843ba8a93066e0efc8f58cb28263119c325833f0b5608fc50090ad053a2884077c16522961f9c349909517f5030e055804d15ca030c587805b0d26487458884510e621bac16840c38156030c2a880d881871a6439e888310ba1ccc1a183e90f9a1b3c899826504f619ec58840bd8156013498f800110f202ac05e8cbf0156254c055873119761a4c62b40bd817a0f6c060cb15048a110468380fe817b0e0c590404da63e43e45c58b59009a02f40db8b84817b43e45c59233018243e439e88830ef6119c05e8b670186106c1868335051648e40eb806881872d9c55f81cd149d02f687c8233105602f2026d0f9263e2e2c5ac80c1168e013418a8abf10562e143778236818343e434c869301de2e145c389a10e620b42026d0f9263e2e2c39e887d0fca2d6430091cd0d9e2d1c0988b85009a2afc36080c116ce1bbc27540c18a76151485280c2809b001439e888710261464367853b21f22d1c483804d0fc20fe430e80c101f2072417a8199224904c6233882b0b5608fc11d8abe81df43e434986eb170d030e87c80690182203443f873d0e7e1a642d78a1b08aa2e12060d0f9168e0ffc1fc81f107961d8c3e685c70196191c5c2921d09f60cfa05ec3db170902ae02b80c0810b015c66680bd071a311202bc085017a311402b88791981015e02b8b17009a3a1c05e8c450d321a3c6658a05198d015e05e8c4500ae01bc4158cc10d3203642498cca80af015c4158cc080af02f462290a3047e030c14d80ef00ae1b34055851080af02f462280c30b722784851823f01de015c15585c281df17fc00940c3877a428c0618c010e7a221c11f80ef0bea4a82077c0bd188a32e454d80130d9a4904094815e818745d41ed40bd817a03063db8ccc817b43e45c680c1017a1a7c34b869d19961aec66384cf198102f662790f9171a1ce405e914b00b23302060c5af15d64cf466640bf849a1f3a05ec4890cb6333434e80d901963a1c0e18b16816f01bc2754085a1f22e32041c2bb057e3eb2040c7550d6101fe1e183d7030e08840de81bf0c5a4a1480f407d87720b1a007c3d907860c7c156876911de02841d981e71861002e9218c6122ba0e7c203400796e2296404a8ac8800b053c002887d03be001443e814f000e1cf4349869f071e002c007807d06ce21e4466407d801e002c41588ec801f002c003814f000a21f439e8693071e1a6446e83671419002e003814f02d2001443e873d0d260e3c34c880b062a0fe41e5800b259a2832005c14f02d200144058007062a0fe41e5887d00fe020c90887e70e7a1a4c1c78165259a069a003c00510fa053c03e8007128e1aec00589411b0a0e3c79a894a8017001c4a3800510fa053c08d893f11c224ea003c14f000a21f439e8007071e361434b800f001628340a4800101ea0ddc1968062801705a41fa8467243a08a408d814f0102002c47688cd0982018a040c14f034e43e420880630aca23ea005c00b08cd003e0a7800510fa001c1c78d8521f227fc1498092801708fc2144007800a20040038a2d20c209941c240078ca205a403e86bb1d86385479a88ed034e1554506811b083a05944fa88c10f7647ea002d0f9000e053c0ef800b047e001477480c5040e001c0a7873900fa003c0098375014a0aac39e873f0b5e02041b381cf0b86091a040c16907ea0dd415583bd055a06bc17e83f30e4a11bc6ef400f82d20fd423982ca80171fd40078081000a1b040a7834f0016032c48c864b015e42fc270400b80160012040c081001e00143fa816907ea053c03e882301960e2a040c00f000a1fd434580ab04260202007c00703a9001687c8085000a001c3f2814f001e02dc471898911b902de0b4807f01064844491824513fd003e3f2800e810b1f94233823f21f2003e1c887f5036500163dc8085000e43e405b814f001e013405e8467047e1fd41a78004817b05a44f291fb116102de0a7811b016e02f41c78a050002485c4d940bd8d76053c03e873d0d2e1d1400040b7829e077c06540858d7602148388007029e02dc4f288e1136502de0a78d8502620e3a042c07d067205ac2334081829e03641c5400f82d223648fd88a0800f43e400780070fca1ee40b4814f00fe020c24d88c32422248c0029071023624640658985126100164618169029e0014026850d0f622462007c0070f7205a487c800f00d2002c286400f877a1b0492a400b86ea242a003c7f51b1a003c003822b029e1f9403f808308ce004c00583bf00fa00fc0c68589028604dc26492a70065003e003822b106a1f94042807f0106)) (q (ReplayFast.packedGroup 6 0x3352079c7390942452c693405f809a19c439c80f309421cf443e90f900bd03ce026867121f2017c43e873d05f225ba02fc36101962e7c02f87f5069e08fc165405f80ae0d84065804d0ce22c9c04f86bf0e7233ac25083150e7a18048e6887d0a761b3c3f2805709b61ad40cd87d4809b0d84065805f009a071c07981d319d61a7c00081e91981074e79984db00ad03ce1b080cb038e017c0268651001a004c0e98255077a377c0798cc109be13220e9c013047e0d8406581c71556321402f804d164e074c3f390eb069e349a0e9c095022a0b1418a829d1c2a33aa0e6cd17051634520e3c05f009a003487c87310dd6418451081c70e9a1afc36080390ebe004c29a83ed0fe60d7c116848f0b8a0e8c4b983a70b3e3a3482141c780be0134006922520c209d451090c90b820c9c49090ac809b00341b080cb19ce013409686bb0dbe0f1c07a84110e3a04342938553085e0fb43b1860f197501361b080cb19ce43e45cc873919c6091c34f81bf002608fc1a787fd110e013401b8ccf11c232820dfc44f0b8201ec4c5405f86c2032c02f914b1baa08fc0948013037e27ec92081b1197506fe8a5823f0026375409481bf2482096a0dfc361229608fc00986bf2356375409480cb248206c4660405f86c21cf487c80cb173e294c5cc81bf00d23f1402f41bf8e62246c1b3851f1586265c0494027804e1b6a0dec68d091906de07080d108bd06ce0848222816f17b405b41ad817601a20c3c0cb131a452c529405f83f24bd402f9358814b0d2495340a184ba119a044c2ad077e1b0405082e121a60cac12a8089105e023418c4089855a0efc36080a105c20954869832b0112061a050c3bf010e02840528319030f062c0c382f6835706b40d5807480db152403641af80d600dc39e900f132e2fe20d3c6bd20e1068e5a381c1157d068634f8060833f00a400b836a817302e416f417d853a2f520b4c93d002504c638e87210261057e0218ed482bb018458a8bff1532152418a87c6826343443ab88b68087341c1cb8042820b0ac44f940438086000c35e8e0d222a30f410d833f020a0a6419184090dfa1d8a082c04308ce0a34824404380d64c5c07f8043078208cc19486c10cfa47941f083e3115204142d48c31250209fc13b89e902f9010e8248043262e01ac87c840902623efc70085fd09ae0bcc39082e3052e05748134131808643e41af828105aa3b340988029002e098a098c40906460cd4035931701fe04c498b806b207609dc37885a3186226fc82682051e8e169c032404380d64c5c07f90490812010c1408209066a0034618861b098619ca021c00d209217f419a806b00ce4c5c938815f0162010c512415f801a17f42048323066a4c5c03580ff02be08d46a482970cee05a413b8763098610aa0b4c067262e091c63f800d00d630c43568205041a3104272849f097213720afc00d09ae1c74204815f041230c20afc7630dfa1ae2035c169105601aa08bc405022d01ae0b4815f07b2479c754875f00d60d8c20b821503c101ae0b4846702be0f643af8ea923ce0ee403590f90a0e18e4118834b0b8a48720afc16908ce057c1dc83d91dcd057e10f815e832f1ce4274415f82d24b3c39086390ace057c19f418f842224420bec535145d05a60358169091201820b5c52d22f505a6683816918ae1ce47cb4169872e4122035c3d900d605a41ec806b02bf1bc41cb815f1b123b520b4c7630c1a183c0afc3970c3641220acc41d06b5053e1de883d01ce1ecc111849707ce0ec20a4c69f00b504c6261848681e31c3c086875f0eba07b417d80f12552184a07cc5852309002e8ae843518c2487422d84470bce002a077c06f189d036e43c8424817b201405e40c7a19612044b9859a818708fc037914a800b001451140bd800a1e5a05dcb55205d01665848cad1962325c01b8c9d00b22a340fc87e110161fd41a7823f048a119c6524059877e2c246568059194a43e45bf8245192e063405d4059995a0efc58490f916fe325c0c6805901770c548c98e25032102de3e887f10b31026688780aa80e70e7498b80aa80c302ac026806100e633247b4800080e702ac026806100021b9435d91c11e6a03fc36f81490822071c09680f50dce09848568b57046a170413b8291098d0186039806700c101ce030800100e60f6c43c8cbc80e70ee44ea82c680c301cc0308099120a000204cc07300c200042608cbd017613aa039c06121f201cc00084c1012f32f405b809080e70184919800080c301cc000887921f2025c0318b89162632f40488061048a032c8a883111985018e35d86df1b42018a04bd0f900de2614048cb8916263a1c65e407380e61bbc1b381cf198632f45fe868f11760262039c6ef08ce093c0fa921c809b02f4415800f815602f40078499009a000406180970d323fcc06383bd0026032c22980730f1a360404887a70f41031e1e48699253e085c3f7853b0c020c34153915e812f2fe41b38cbb0d26452c45d823f08e6025c00940c3809a030c65980db18de0d9c65d8693018e0cda06dc47306ce08fc1778cba81870004377813a81770ef473382a505521e341a183e91dba030c06d400f817a02ac98f80ef13b61bec1ec800f06ce02ea077c0ab263e310c05e804d17fe03bc11f882b197e0ef41568367018a399c23980ff061a0c74155868d04fe) (ReplayFast.packedGroup 6 0x7c65f89db002202ac0208141009a1f3c230813f04ba01d2026c031056a1932020c5bd0081007e00885ed003e001402b8cc913b63334030804d0256051c58a40578b92004200fc005002243e42e48b8b01560044002913b13b6147c008811b000a44ec65f806101fe1a448b38b150d8e004436f82c9039d001600280cb04fa00442f68005019601bc0ef887d003e442c02b90a3047e01642de84191241016646a80770d9a0c3412981b880af004402b85bd12424abc4ea4057800a032c1a280290cb6004487c85bd00be01b404b401fa1f22434008804d00ad001600890f900ce00145a38b85023616f42338b89047e0dcc39e887d11061f943bd8059003e044455f4059a1f2019c0088005170a046c5c4837308ce08fc2de890d0346010615580b6800b00440028a9308ce046c11f8a9706e6010439e887d11061fd441283550252108c0bd8a8501b6000421c845b0b6a2a541a08a7a800b00143d2805b0022046c009823f04be093c02c89d50f9d016e3d28013047e004408d86bd00b22c4c63880950b7a05948a587e70c9e015c0be82c480b30dcc8a540058022019c007805917f2273c4e481df00de16f444188870ef6204c02d8921044a024c587805f197a1f8417f8f231da20e2413981f703e6001417a837d1a91024e02c89cf002216f402d8921068a01b6490802d003600544d282a909de20b4707846a80bf1e140ee805e80b701640618012808343e4527805b00b10046039801101da010465f801100da2c541cc80aa80db010487c8b8b048a00446668061069e0a843fc80ff10963dca020c067002201b4020805880db03b4008405980ce003c0658bbe802301cc03390f900b200440368bc1199232d4049800f105605945898837243a21e43d2843918e2308c1bf406d80ce43e40368b4717fe2ebc007837300b501b6030806d177a02645e140c18a9216dc44f406d80c202ac03380c100da003c65f8cb70d3607e42a48f7d061a0c5458a8367018a0cc407f40c1a1f22e2c03480998d3e1cf40fc8549092901b6030814900da0e6c405406d996e07e441587e116290166008806721f2293c5318a5d15222a5c0398a99001e0594438882b1476018434f8ed2802302ac036801100e63322008c06d00b2004465b405980da026403083e900ce43e40088b8b0e5a05742d88058817b1b3c383409980ce00445ff406d81561bbc05580610e660fa4033806f00da2ff465a8a970b6e0e02036c06103be2214429806700da2b645868c2b147501b6030873303be221442988830ef601bc03e8bf70b6e01b203ec06103be221c40988830ef601bc1b082ff1e461f847688ed30a32153417a81c907a2270c05e406780ce031c03e4067870e019a03ec9db00ce01f4042406780c202ac063809901e232fc03390f917160414060412ba1f22e2c122869b153231cc21e809517a50416063809901e232fc1e087a9192e31cc3428cb70842309c07f40f18132031c07887a518e503c6271839702be02aa033c09901e2019c66480cb1979019e063809900ce3332079d2db06fd03c604c80c7199203b600580aa818f01ac0554041810a00864c2800f0042004c065809f177d008636f86bb001e032c4a190f9008217cc201805f0c7a24743cc871300421c7c2ad836301e2180a020c23f001e032c87c8b3d14c22edc0c38ad11b4e018c04a8a79000203b46e4914b094a3b12007c3610196003c4ae8a6501e62f9c00980410d7643e406386df030e2b6c6d3835f00c6025479a8a7922861c4c6068d491d9e474c33c8ec6818f0d84065800f182501061b080cb001e03cc0098041181e08fc1a6914b1b921a4c2d78c0d18262fe439883670b06031a079d0f906c2032c0078bef12ba2d2c0798c030b664aec094924103622fe2079c361001e032c4ae804d1825026e32c802d056a0d240528dcb1a81017e32c802d003612c2026c5bd12421964016801b0bde1afc40d821d048630c408280e4808343e45a5400f86c2032c026805f01e605dc39e88871026221442990f9001e1b7c0208a5316f2060c04d85690a260c341ff81f10255010602f800f23821b7c02680f302ee1afc6ea8129025a0f1c20884f70e3e0102007c361009a03cc0bb90f9033606fc24490f9012648f400741bf81962de42f986bf0ce20004413846d0b6a40ec83f816d0b7a453c7d1419b86c2032c026805f01e605dc8a58dd5047e04a4920819b194626d423981b1011e2c0a0cdc0f3009a05dc6ea812905da19c4920800109061a920bbc6710d2e06fc00040f380be004c0798177030f0e6436f86c1006e266416982cd0a022d5a0bbc05f01e6004c11f836121f20134065817722962dac0498b79170a00dc04d914f06d105de11f86710e7200343498863006a05dc12a82491b9216cc3108cd081e7004c11f873906c2017c87c804d0ce2032c079818703361a4c34b803518fe2c8c1a78dc9012a1fec2d787bf00c200dc91a8cd1038f04a447f419b802608fc87c836101961cf48a5887d15862dac04987e5062a0452079c01300be43e41af804d0ce21aec36f806314f2450c38991d304ed017e026836101962aac02f8c85002608fc0798b271b4e025487c8b9f22960d3c34b87f90fd204541628d17061e0c4c141828f1a2233dc134916e81e708fc33886c101e643e45cf914b1b9225bc19682dd148a))) (q (q (ReplayFast.packedGroup 6 0xe5c03d8117053102de87c80430132004c1dc819f083d010e03585f50006007c05b85b920de010a05bc5f500d602dc06981fa81770ad484840b780da3302057c7291896377c21980ab877a377c1568dd08133011c00f400b80160d6204bc5830009024e933886a801317cc83e8008812300cc02e83a102fe1822047c4db000902262f98e2c80ff12b43c1407d8bb6001203cc471000901de303800480eb247c0fd406d809a03bc0654067a46a001202dc0cb001e2ec2016cced00b6019c01b8c151552334c0368c83140e00b467486df0d7632941cc8b2517c6025403a80011e6a04b403d8f8d0b8227a420886e70e92100435792ff0bce378a03ac5b100df0dbc690402d80ce00dc60a8cd300da320c37d802d000215dc03780738a8a350c6ad816d1ae500b60368c83006e334c0338aa921f22e746088a070b8200142f38583064e48d42c7802d069204a409086310262285447f406d806e334c0028047000201b4037c5b1194901b6023800100b62aa40338c11140e027c67485490f8e0c541748b2480cf06ec030c39702bd016e67690f9173a0efc0448b25031e304400285890bd6490c674805b10161fd41a881290265016e18a85eb031a0efc3f083f903e20f2c7dd873a80b309142184047a47a001201fcccd02763302010c03f0009007e010806f00c201641468047047e43e400f800100ce4b3c32586bd0742095c3d280eb243a15dc85f85c50ee6016c03985af0e7e21f43fa822f032e372405d806c80e71af432592cf008e48d42cc83b722f24a6c26483ab024d016e033801f259e1af402c8061217e1dcc12b90f90c9648742e2805b0eee01e40758047074201bc00080730b5e16dc2da8347044605cc08f8969150d01ce87c801f00c201bc01086bd0f4a15dc325805901d608fc6e481ad1ab501b634f8d7680b3007c3d28075004201bc2bb801f00c2016403692cf089a1324967844d0cca199c000824d072e0e8424e872900e629ba03ac02100de15dc00f806100b21134332866700da016c87c8001259e01d42c885930b1a01dc03e8073093a05843a98625072a03a41db407d8b26007c96780210aee018422686650cce0004537849d02c21894074800480ef16342c985af259e1ce4226823f01ee432c2328033093a048c0b682571b4e044c39f887d11061f943fa877b069e13a45248a370d3e044203ac01f004201bc2bb806100b211343328667000209b45378073112e4642039c47f0d0214bc19f406f803e018403692cf017d01b6030825d003d016e030801f0bea4b3c09e905f00b613fc701405b803e018423092cf027a095c02d40678f3a007a030c467003d017e2f4800480b3487400f4021803e1ce400592cf08ce008432586c31c1a42fc85483a10992405a027c6c30236489c1f8852d11160ee47d040218d7a3ccc36e91431c11007e00f80d9019604f42de91d10426104c1df929f03860554391920f009e1adc15a8bde803f007c010805f1761013609e80588043013401b8061009a007c0008bc700ce2b440368bc907260082036c5b70819019e5e385b70e7e02244438813110a214c5e385b714c207640fc80c11791018600f805f801e04f400780598266001202bcdf910d100de01b8004809b007c87c8001179a003c5cf804d00ae16d46534057a57604a41288004809b283c00781fb0009007e026801f00d6040a026c3db00d6330201dc50903d616f41cb92c0803f00ec205801f000205a42da83db00d6329a01dc01f07b60004342803b009a004c11f81690b6e452c34f83dd118e3342026c06b07b61a1466a86cd0be600042db806b07b6007c95d8dc9025208fc44e80051f6a160c01f8ceb241e23e4889403ba0360004342819900d60f6c1fa8cd5141232142db873f126a33ac34f81ca803f122c1ed806b173d004696782e9015d001603980050726004487c804d003e32f401d80910d3a018201dc01f13aa0014137801f0d8200141e4804d197a004408e80d8803f017c02c801121f2007c055806100762d1c02b8abf062a180439e8543132e2d9c39984ea80af0224002403b8022017c02c8e8700c200140558057011223541df806701b2077c1a184190e6639ac43e818b1f86134c579845d035600ea033c0610022284439e810f15e5017e02c804d015643e45c2801f17f200440028089161e023c5df8733035e01f202cc1a10021015e00881a1047e016411f8011009a43e4033805703be017c4414067a1f201345c2801116ce018421e909e80bf4b945c24057802213ac8a58b84809b43e400f801100ae2ff40268b4680b70efc12685f50742417c004922918c6189202cd14b0021015e00886bd01424b3c41590f900c2119c11f824d00ae1a7c0e0914b157d015e002801108ce08fc5c48dc90b5e1162026c14900c1007e0638011802200140448ccc8023018402690f91716007c65f8b15048a0d3c3fc88391096015c65b801118e610f42a0925109da0b9407f404da1f22e2c00f8cbf162a09140088c731992018421e804c80af20a4002404d8d364652021c219231e43bc03f9162808310e421e80b30001007e41580110156007c0218416803f2c5400f8cc917fe0c540088c7300c2150c2448005034e1af43258cb70aee39943ee8d52803f0014005864b02b10046316800580ae001400885bd003e32fc3228057000a) (ReplayFast.packedGroup 6 0x9c294852d0d0e002c00680530b26165401a805480b314ac02c923f00f1016601385290a5a1a1c07080d100160034027817102ea015422b8275072e170c1114055801a15dc13a8920809f14ac29380e48017016400580f3009e006422e804900a6015407085610a4e14ac0ad806b01cb16342c8807c80d705c40bc839710610156013804f1b1e01ac13c8053009203cc00680550aea039417885bd0416044c69e81708227082c0a94055809e1184007805508ba002c02c80270af2044c4b186dd053d044e8b290f9008a024402d80131a6602da027c11300b2009c027811b13da3ff42a78f32809f011408980591eca47640138d8f1302050c007804f001605fa0a1c65b13da3ff42a78117803e01f2089c02709ee3cca079c35d004d002e2fa800b08ba050c4bb8147077e083a035c6870e1e13d2005c00d00b2009c035827904ea002c2138f328017002c23180330a0a06142b6406b9b1e05340134059804e115c25a800d003e053401ac27512f9009e3db81130a76003421c90f9004e05dc01a8169001e12fc0238457037a436c02c9165019603cc08b812702fa0e8400f897880b301ac0b440278f6e009c02c816908b6013a02cd0f9008a004c0f780b7087211546d5800e804f43e43db80450026003421c80270bea002c0b4800f097a115c0c080b700b204a40bd4181881e170a013c0450f6e43e40898013001a10e40bf8169001e115c222855f0ae636ac05b802d004d05fe022805b0246459422a845b105620c4048886d016d03ce0798820824f0c341968329024d05f6124829505b209cc11a417b812e25920bbc45513e105ce0948066822710e40b984bf097a115c22a856f0aba172400790f9022636ac08b85ed001a188412484a110362154138883e82e717240b48461001a1e743e7416981fe12bc0074167806e004a01ec03d1aa60c6c68a400188da00020b2c5b10001058634d8000800b1784002415d832600120acc5d1000905562e68004829306540024147831a00120a2c5e5000904f632b86f48277035c0db40b9a59e02e209bc181058503e622680f882631b040a240b3808a02ca096c3bd0f25040e18b82028023040c0098045079a0014174801081bf15140754041808a010201ec04501be43e401e8007018607e43e281b31eba3a72080c0010aee044434d8d7681571bac39880390ebe17e41e5862b0f560ff2008c0111dd20dd4062810101190046096801121f204c409b837b1bbe02ac26f836c826f0ab41de87250cae3ee409b412d82761bec096413b8d821bec0e882ad0e4a195c09bd0d7032a1e0a096c6c103a2377c26f84030ba20db4910410f81d603a4095809106a201143fa8f8901b503d612285150122203402287e101b5038e12281ff0d9e442414e8190815b16f44904083815a020c75a82b91d7d020e04182bc817743e4009409f818e07e405d40458822261408780f5008a0fb438787630c1e0012022c037025a035407186e91f8e0fac38f87630c26027c2f3819d12ca0c941858137055e01144be41379f8e1c7487e85e71c821c7c37483eb21f20c2c1578799052904b607a812d021a1aba087c6bb186e08d43a4827f0472154a056cfad1d460aec7db408d9b322bba004c3bd0136023405484fd0066002408c80ac805b0ab41de86c71b2600b41cc810e82671504000410fa1f200b41e581ef047e043c00980a10fee0dd4091402d8d8e0ef492a400f801e00b2003c00f000d04ae00784f880cb003c0324127801e059a091c00f059d03fe00780fe823b003c23d4117801e1492089c00f0e5d0446007857c821f003c6664105801e1eb2081c00f125503de0078a3481e3003c60440ef801e306a076c00f15f503ae0078b7081d3003c5f540db801e323206cc00f18f5034e0078aa08197003c55940c7801e290a061c00f16a103060078b2e817f003c58f40bb801e2b7a05bc00f1665029600788ea8143003c60f4099801e33d2048c00f192102160078cb080db003c6704063801e29a202dc00f156d010e0078b08807f003c564403d801e296200fc5e70009004e5d5800f807a003c00987c9007a003c0488012801f010c02d811b010a00f401f805b0236003c036801f1286112a021c23f00b6029401e803f00da010c00780a1003e02645e380630dee0302050c085008703bc021405b80b6010c32580bb259e1af405083a1016e1ccc06d8467000a0ccc26f8d1d0c49016e05f805b0123001495480990686011c0d88419026a04fc04840bf80b6021404c405b807a004c02d808583be21f43fa823f014a43e40368005069e0214247405b807a004c0528da7007e01b4007805b14c22f245688bb7062a02540e640a5817e00f4052801304920c9c00240bf81de007a052c0ef013102163998b9e80eb137c002403d807a01ac00f891f000900f601f8e97007a01ac042801e807b01ac00f8343077e160c03a803d1ee206340c48251193e0f9418090c9014a04dc3e9876e816f0d0c394406b877e41dc0fe8004808721e400f403f807e000c00f403f90f2010c194803f00d60f4c423406b807e1dfc00f403f80861a140218d130132004c124801f00d61ce4193803e8087000c036804300d60264009823f016e03042d780bf198103060368dc91a4d02fe1dc8099002637ec21d90f906be179c03580d309920ebc00f897d045a)) (q (ReplayFast.packedGroup 6 0x2c43c81410aee024405b8de900b5002e007800b003b00041e2802a80170134001801921f2004c04c8091016e00d402d8245012a0e5c005801d131e05846788662803b15dc62085c100f6131c1ab85290215002e04a843925aa198c0058d1e8033231c000c001008e001c00c813b067603dc1dc83d5136d006687c800110f2011c00380190942004c007802d047e4cea00cc047000e1284009800f22ce02da000c0010906015435e86bf0d7605a400c801c805717cc04b808f04b2009e0478036803b04440038577023a41ea000c5850cae01d401585c1005e10dc2c892090056170403a86570b7a04f401780f902d2161421b8397003a03fc35d86c1096604440138ee520f6257c000402fa34200da015c02b0d12000c00a80070b0a01d400e802f005600c439b84d3003e001401b83ad04b214e42554039806a0242000c00100c900de04b811680670514921402383ba1e12008c08f0c96017c33680710a1e370c385400780c200dc0268011008a43e4011803f079a030c003806900920c5401e4023806600dc02680110126008c07880d3017e0c5401d801b80360d3a011c011012600cc02685450086031c0318073001e09147c5834f032203fc3fe829d11a2008c16b803902aa0172039c31508ce08fc1a781910ff20a743bd80bd0b5501463f0880b0fea0d3c01dc23f048a00ea021c0330022024c01b804d008a01f4021809f00fe03fc028800f10f201ca03fc097003e010c0528037008a1cc43288729069225e4039c57702ca01ca03ec011012600cc026807d001e0914046807e812700dc022804e811b07e404a8545062a197c05581bc80ff003c1228095006e0114077801f0a8a025c70c826b106e34cc68f837f00ae15dc21c85c1200501f60198095006e01340088045028201f407785451a3e21e42bb407d8c961af401b804d002205040198095008a07e40278d171a1a151418a87dd01ce042c6a94033806e0134008804521f2036c07680eb01b20184074810f02560c5409483ff003e025c03380f5102216742d785c1001e214c019862e80f3050468a401190560042028c545012e007c02e92b300a2217c43084cd10a61ff403e83510bf204a46fe81b480bb10e467885c10b2d014696e92b28023003c01b86c1008a43e46e18011077a0d9c156849900a200340de8127020a03bc16d90d3018a10b40534051a1f20044007933b047e2bba025c64b017203046ef403388b60442016c891004b0094016917f05820ef415680dd11de43441d9834b0066012c066807f0d8e0cb416d404b91de1b848bf86d30642029c8694033855a0ef48af81590e1900961608079068648840128ee900660464028804a806700948698ee90516009486982ad077a01e47028ee9051a0d0c36081d1006605bc0848cfb05021df2019c0251dd201e41a192210582047c12a804a804b0b0401280a9013a0232012c2c100f200cc058834324420ab41de8e050d8207440258125023e024c4fb877d004a028c02e816f05e2053a02ec289050a0312012c201004a05ba025c34324420ab41de8e051afa1b040e8805d060627dc0ab809280670d0c91082ad077a381436081d1023204b4025803300ba026c4fb8735015d02c61c48079858201e2053c2ad253a032c06e4079855a1b040e883bd014e1c9435b8079076602d405880cb813a030603a84c8816b0ab4392812f1896434c857832b02ba04da03cc0a70d820ea4125807881631b04004808c814f0ab436083bd014e434441680cf1fce0c2416d90d30d6a002626c800880ef0524002407180be023c285406b811e3cca02cd2370025015600f920880a700dc04c404f809e0304029800f048a013408280551fea369c69d40558182036c0658095048a04140d481291a1a345c0b6806680a7014c02680ca80a7036c0608199012a050443c81110aee347a027c39702be0262024c06901be0f3201dc467001d00d604c854500d9009e05a91f70161006618280ff001e006425781bd08f21d4404c40198d0a43e40078019004e43e407f81670032003c87c8685006a4044052803b07be02da01dc00f00320d443fc884b25660b9c678403581da40440754027818240441e6401ba292045200cc509025200dc24882f10076129a005c027001600d4027801b0032007422b845d0092014c6c78d690bda00341bc85bd0ca61c7c268816b0d05013e0278027089a00d40068055021a041c265824d14d50156005804f08b611540138d950af614ac2948981022d013e01a8027009e109c27b8f9f08c644b402a8571012e17b4006805902a21a1c46f807700f2121435681c480b3025c2f6827904ea0eec242807700f1015602784f7006a009c8968a21099a003c21c805921f2059c048805b00e202da027c055001e013c0b084b5004e00d425f800d087243e4310841504ea1a1c173826701f6234491b816680b320a401a4055804e00d4007804f02c200341f78620809f013c896800b004e288404c404f8016009c2819225013100d601a800b009e15fc2bb845d09ee009c6c78981022e28844a8404f896a115c0138981001600d4023928f02ee12d425e84bf001e009c21c801f008e28843d1811700f212142cc812921f209d414a823f11a21ff41a98012806b009c294852d0d0e09ec01385290a5a1a1c005803500b212fc0278054806b) (q (ReplayFast.packedGroup 5 0x240008003000e001407440078002002427180070141002600480030016046c04b8781003e01341358007012202dc02d8099012a110c18a80030002347c03c86bd0c962862005c01f0012025c026826b000e0004005800d012202dc042806d0246016c0b2809500dd0036775800280170024003804d0026013c0038001016e048c028400980060016364845b0021000e0018001002a000c0268001000a048c02d800901220adc04a802125aa0dbc6868d1702c6019a002c017001a02cc001804d00b600240488001004a02dc04a8019001e005c00580050872111496a8809013218ec50291a31a35005e00080090006007c04b8025009a43e40488001002e000c0078085002601b409180191c320594099884f0c5d005e87c8167001e005c0018009012233c46d540178006000400ac025016d00360018001004a013400180b70012006c0054009a1f201340008003004a00240068047010a01b400c812302ca14544278227004d00360008003004a43e40238005000216f400a800d003a00a40458017010e032406a80d7255e098c19e847f010500760b380ad0d7e196400e808f0d61007602385bd001a003c011801d02c2014a00ec1732021002e00180010141001602680048013000c00940058012002c0018001000a0034050801ba1f2000c02d80030122026400c8013062a006a002c01d00160004001800f0142024402d80b7003202540158da90cc21fb4266885f07ee007c04b80048057000c02d80b701220254000800f087201040918021803e025c135836f0b2d007600580010006003c00e80a10122016c05b8095003200ac21c804100da048c1fd880b00421ee40e34019800602dc00c800e8057000c007866110c243e402c40058f7e0694002401d80160004001800f0142024402d8099016e0c541fc880b0fca045400cc2450175002e004800b001a00040018047001e1afc050811d0132058407180ba801b000c05b400b8006011c035811c8013000c00080248007001c3eb800700061afc38e808f0102009a001c097000e17cc0018599002a163c09a80070be6015c02280010272022c043800d136236e40524003808a001c31680470be616f435f8f0300060bb474784c90242023c03b40038d7e164c09a813f024218dc1a484e68003000c6838000800700241dc80030066215c680400980020064026800b003a17cc02386cd1e061b340238651055a312c6ef8103095a499426480091afe022200ec00b003201345778131000219446ef814b0132025c62582ad003e01d46fc84c911ae012c33f832f001e434c08082010b8203f2005c01d003200e400c801d009a) (ReplayFast.packedGroup 0 0x1edc001882b21f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32117 : (runProg 6 (evenMask 217) (s32117,get4 s32117 0) p32117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s32117 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,Z7673,(R u1 Z5 1)⟩,⟨(R Z783 u12 12),Z4684,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1633,(R (R Z5631 u45 45) u63 63),Z1633,Z1633⟩,⟨(R Z2426 u63 63),Z6802,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,Z7829,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),Z5009,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1814,Z5740,Z1814,Z1814⟩,⟨Z2656,Z6905,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z363 71),Z4272,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5278 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1961,(R u61 Z6011 61),Z1961,Z1961⟩,⟨Z2897,(R Z7126 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),Z4494,(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨(R u76 Z1423 76),(R (R Z5389 u63 63) u107 107),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2082,Z6715,Z2082,Z2082⟩,⟨Z3352,Z7378,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R Z7735 u28 28),(R u65 Z25 65)⟩,⟨Z804,(R Z4707 u63 63),Z804,Z804⟩,⟨(R u1 Z1666 1),(R Z5654 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z6827 u116 116),Z2461,Z2461⟩⟩,⟨⟨Z287,Z4055,Z287,Z287⟩,⟨(R Z1046 u53 53),Z5040,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1830,(R Z5802 u107 107),Z1830,Z1830⟩,⟨(R u117 Z2746 117),(R Z6944 u116 116),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4302,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R Z5297 u63 63),Z1212,Z1212⟩,⟨(R u7 Z1995 7),(R u61 Z6087 61),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z7179,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z663,Z4534,Z663,Z663⟩,⟨(R u93 Z1476 93),Z5409,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2194,Z6735,Z2194,Z2194⟩,⟨Z3417,Z7471,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R (R Z7757 u28 28) u116 116),(R u1 Z44 1)⟩,⟨Z869,Z4934,Z869,Z869⟩,⟨(R Z1734 u42 42),(R Z5684 u45 45),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2503 u128 128),Z6849,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4119 u63 63),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5201,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1865 u116 116),(R (R Z5827 u45 45) u63 63),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6988,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u106 (R u76 Z482 76) 106),Z4347,(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5325,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2041,(R u61 Z6323 61),Z2041,Z2041⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7252 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z703,(R (R Z4618 u63 63) u107 107),Z703,Z703⟩,⟨(R u126 Z1541 126),(R Z5485 u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6755,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3458,Z7547,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,Z7800,(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,Z4960,Z910,Z910⟩,⟨(R u106 Z1758 106),(R Z5706 u63 63),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6869,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z4235,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1127,(R Z5246 u63 63),Z1127,Z1127⟩,⟨Z1919,(R Z5852 u63 63),Z1919,Z1919⟩,⟨(R u117 Z2854 117),(R Z7020 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u76 Z582 76),Z4451,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1341,Z5361,Z1341,Z1341⟩,⟨Z2064,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z2064,Z2064⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7290 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4648 u45 45) u63 63),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1588,Z5596,Z1588,Z1588⟩,⟨(R Z2346 u125 125),(R Z6777 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3521,Z7613,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R Z7694 u28 28),(R u1 Z13 1)⟩,⟨(R u76 Z790 76),(R Z4689 u63 63),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1640,Z5636,Z1640,Z1640⟩,⟨Z2435,(R Z6808 u28 28),Z2435,Z2435⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R Z7838 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5023 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1818,Z5745,Z1818,Z1818⟩,⟨(R Z2663 u116 116),Z6920,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4282 u45 45),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z5283 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1966,(R u61 Z6035 61),Z1966,Z1966⟩,⟨(R (R Z2904 u54 54) u64 64),Z7145,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z629,Z4503,Z629,Z629⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5394 u45 45),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u121 Z2126 121),(R Z6721 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z7421 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R Z7741 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),Z4724,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5658,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6833,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z292,Z4074,Z292,Z292⟩,⟨(R u93 Z1054 93),Z5045,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1834,(R Z5808 u107 107),Z1834,Z1834⟩,⟨(R u117 Z2757 117),Z6964,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z440,Z4307,Z440,Z440⟩,⟨(R u84 Z1219 84),Z5304,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2010 71),(R u61 (R Z6131 u28 28) 61),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7195,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4547,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1485 93),(R Z5416 u63 63),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2210 u41 41) u59 59),Z6742,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3425,(R Z7484 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7763 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z891 84),Z4939,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 Z1743 106),Z5688,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 Z2535 121),(R Z6854 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4203,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1104,Z5206,Z1104,Z1104⟩,⟨(R Z1869 u116 116),(R Z5835 u45 45),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u126 Z2815 126),(R Z6995 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z493,Z4362,Z493,Z493⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5345,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2047,(R u61 (R Z6411 u28 28) 61),Z2047,Z2047⟩,⟨(R (R Z3120 u122 122) u128 128),Z7258,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4625 u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),Z5496,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u76 Z2287 76),Z6759,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3471,(R Z7559 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R Z7810 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z932,Z4989,Z932,Z932⟩,⟨Z1768,(R Z5723 u107 107),Z1768,Z1768⟩,⟨(R (R Z2607 u116 116) u122 122),Z6874,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4247,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5252,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,Z5860,Z1931,Z1931⟩,⟨Z2860,(R Z7034 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z588 76),Z4464,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5366,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2070,(R u61 Z6599 61),Z2070,Z2070⟩,⟨Z3318,(R Z7305 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z748 71),Z4655,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1592 93),Z5603,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 Z2382 126),(R Z6783 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3531,Z7618,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3618,Z7713,(R u1 Z17 1)⟩,⟨(R u76 Z796 76),Z4697,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1649,Z5641,Z1649,Z1649⟩,⟨(R Z2448 u107 107),Z6813,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨Z261,Z3899,Z261,Z261⟩,⟨(R u84 Z1013 84),(R Z5029 u45 45),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,(R Z5752 u63 63),Z1822,Z1822⟩,⟨Z2669,Z6926,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z389 1),Z4286,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,(R Z5287 u45 45),Z1191,Z1191⟩,⟨Z1976,(R u61 Z6051 61),Z1976,Z1976⟩,⟨Z2920,Z7155,Z2920,Z2920⟩⟩,⟨⟨Z638,Z4508,Z638,Z638⟩,⟨(R u76 Z1432 76),Z5398,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u106 Z2173 106),Z6726,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3384,(R Z7446 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R (R Z7746 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z4730 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R Z5673 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2482,(R Z6839 u28 28),Z2482,Z2482⟩⟩,⟨⟨Z296,Z4099,Z296,Z296⟩,⟨(R u117 Z1062 117),(R Z5050 u63 63),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1838,(R (R Z5816 u63 63) u107 107),Z1838,Z1838⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6972 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4311 u63 63),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1223,(R Z5311 u63 63),Z1223,Z1223⟩,⟨(R u71 Z2018 71),(R (R u61 Z6227 61) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3055 121),(R Z7217 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z686,(R Z4598 u107 107),Z686,Z686⟩,⟨(R (R u93 Z1496 93) u125 125),Z5437,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2247,(R Z6746 u116 116),Z2247,Z2247⟩,⟨Z3441,Z7508,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,Z7772,(R u65 Z69 65)⟩,⟨Z899,Z4945,Z899,Z899⟩,⟨Z1750,Z5693,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6859,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4218 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1110,Z5216,Z1110,Z1110⟩,⟨(R (R Z1897 u45 45) u53 53),Z5840,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z2831,Z7002,Z2831,Z2831⟩⟩,⟨⟨(R Z518 u12 12),(R Z4434 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5350,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2052,(R (R u61 Z6487 61) u116 116),Z2052,Z2052⟩,⟨(R u126 Z3209 126),(R Z7270 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4631 u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5507 u63 63),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2330,Z6764,Z2330,Z2330⟩,⟨Z3498,(R Z7593 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,(R Z7815 u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z944 84),Z4996,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1782,(R Z5729 u45 45),Z1782,Z1782⟩,⟨Z2613,(R Z6879 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z339 7),Z4256,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5257 u63 63),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5867 u63 63),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2865 117),Z7061,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4478 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1378,Z5371,Z1378,Z1378⟩,⟨Z2074,(R (R u61 Z6667 61) u116 116),Z2074,Z2074⟩,⟨Z3325,Z7336,Z3325,Z3325⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨Z1598,(R Z5620 u107 107),Z1598,Z1598⟩,⟨(R u126 Z2390 126),Z6787,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,Z7636,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7721 u116 116),(R u65 Z21 65)⟩,⟨Z800,Z4702,Z800,Z800⟩,⟨(R Z1657 u128 128),(R Z5646 u63 63),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2452 u107 107),Z6822,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z269,(R Z3939 u107 107),Z269,Z269⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5034 u45 45),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1826,(R (R (R Z5795 u45 45) u63 63) u107 107),Z1826,Z1826⟩,⟨Z2677,(R Z6936 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z418 65),Z4291,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),Z5292,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1987 7),(R u61 Z6067 61),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7165 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z652,(R Z4512 u63 63),Z652,Z652⟩,⟨(R u84 Z1438 84),Z5403,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6730,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3390,(R Z7459 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R Z7751 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z4926,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R (R Z5679 u63 63) u107 107),Z1712,Z1712⟩,⟨Z2491,(R Z6843 u28 28),Z2491,Z2491⟩⟩,⟨⟨(R u7 Z305 7),Z4110,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z5193,Z1077,Z1077⟩,⟨Z1848,(R (R Z5822 u45 45) u63 63),Z1848,Z1848⟩,⟨(R (R u117 Z2771 117) u125 125),Z6978,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),Z4326,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1227 84),(R Z5319 u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2023 71),(R u61 Z6271 61),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,(R Z7225 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z699,(R Z4603 u107 107),Z699,Z699⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5475 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u106 Z2279 106),Z6751,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3452,Z7518,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3776,(R Z7785 u116 116),Z88⟩,⟨(R u84 Z904 84),Z4950,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1754,Z5699,Z1754,Z1754⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6865,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4227,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1123,(R Z5239 u45 45),Z1123,Z1123⟩,⟨(R u117 Z1903 117),Z5845,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2850 u63 63),Z7016,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z531,Z4446,Z531,Z531⟩,⟨(R Z1336 u122 122),(R Z5355 u45 45),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2058,(R u61 (R Z6543 u28 28) 61),Z2058,Z2058⟩,⟨Z3256,(R Z7276 u116 116),Z3256,Z3256⟩⟩,⟨⟨Z728,(R Z4643 u45 45),Z728,Z728⟩,⟨(R u93 Z1583 93),Z5591,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2339,Z6772,Z2339,Z2339⟩,⟨Z3505,Z7602,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3854,Z7823,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z950 84),(R Z5001 u63 63),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1792,Z5733,Z1792,Z1792⟩,⟨Z2632,(R Z6891 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z343 7),Z4266,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5265,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1954,(R u61 Z5963 61),Z1954,Z1954⟩,⟨Z2876,Z7075,Z2876,Z2876⟩⟩,⟨⟨(R u76 Z598 76),(R Z4484 u45 45),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1390,(R Z5384 u107 107),Z1390,Z1390⟩,⟨Z2078,(R u61 Z6699 61),Z2078,Z2078⟩,⟨Z3333,Z7367,Z3333,Z3333⟩⟩,⟨⟨Z774,Z4675,Z774,Z774⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5626 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R Z6791 u116 116),Z2401,Z2401⟩,⟨Z3568,Z7663,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R Z7683 u116 116),(R u1 Z6 1)⟩,⟨(R u76 Z785 76),Z4686,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1635,Z5632,Z1635,Z1635⟩,⟨Z2429,Z6803,Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R Z7830 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),Z5010,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1815 u107 107),Z5741,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2660 u116 116),Z6910,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4278 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5279 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1962,(R u61 Z6015 61),Z1962,Z1962⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7130 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4495,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1425 84),(R Z5390 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6716,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3353,Z7380,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7736 u28 28),(R u65 Z26 65)⟩,⟨Z808,(R Z4708 u63 63),Z808,Z808⟩,⟨(R u1 Z1672 1),(R Z5655 u45 45),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z6830,Z2463,Z2463⟩⟩,⟨⟨Z289,Z4058,Z289,Z289⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5041 u63 63),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1831,(R Z5804 u107 107),Z1831,Z1831⟩,⟨(R u117 Z2748 117),Z6952,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4303,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),Z5300,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1996 7),(R u61 Z6091 61),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7181,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4535,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1479 93),Z5410,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2196,(R Z6738 u28 28),Z2196,Z2196⟩,⟨Z3418,(R Z7472 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R Z7759 u28 28),(R u65 Z62 65)⟩,⟨Z873,Z4935,Z873,Z873⟩,⟨Z1739,(R Z5685 u45 45),Z1739,Z1739⟩,⟨(R Z2504 u128 128),Z6850,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4191,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5202,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1866,(R Z5829 u45 45),Z1866,Z1866⟩,⟨(R u126 Z2809 126),(R Z6990 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u106 Z484 106),Z4348,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5340,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2042,(R u61 Z6331 61),Z2042,Z2042⟩,⟨Z3107,(R Z7253 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z704,(R Z4621 u45 45),Z704,Z704⟩,⟨(R u126 Z1542 126),(R Z5486 u45 45),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6756,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3465,Z7548,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,(R Z7801 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,(R Z4983 u45 45),Z915,Z915⟩,⟨Z1761,(R Z5707 u63 63),Z1761,Z1761⟩,⟨(R (R Z2586 u54 54) u58 58),Z6870,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z4243,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,Z5247,Z1128,Z1128⟩,⟨Z1924,Z5854,Z1924,Z1924⟩,⟨(R u117 Z2855 117),(R Z7025 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u76 Z584 76),Z4458,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1358,(R Z5362 u63 63),Z1358,Z1358⟩,⟨Z2067,(R u61 (R Z6567 u28 28) 61),Z2067,Z2067⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7297 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4650,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1589,(R Z5597 u63 63),Z1589,Z1589⟩,⟨(R Z2347 u125 125),Z6780,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,Z7614,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3615,Z7698,(R u1 Z14 1)⟩,⟨(R u76 Z791 76),(R Z4690 u63 63),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1643,(R Z5637 u63 63),Z1643,Z1643⟩,⟨Z2437,Z6810,Z2437,Z2437⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R Z7844 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5026 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,(R Z5746 u63 63),Z1819,Z1819⟩,⟨(R Z2664 u116 116),(R Z6922 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4283 u45 45),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1177,(R (R Z5284 u63 63) u107 107),Z1177,Z1177⟩,⟨Z1971,(R u61 Z6039 61),Z1971,Z1971⟩,⟨Z2907,(R Z7150 u116 116),Z2907,Z2907⟩⟩,⟨⟨(R u93 Z631 93),Z4505,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1429 84),(R Z5395 u45 45),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2128 121),Z6723,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R Z7432 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R Z7742 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z4726 u63 63),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z5661,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6834,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z293,Z4078,Z293,Z293⟩,⟨(R u117 Z1056 117),(R Z5046 u63 63),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1835,(R (R Z5810 u63 63) u107 107),Z1835,Z1835⟩,⟨(R u117 Z2758 117),Z6965,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z446,Z4308,Z446,Z446⟩,⟨(R u84 Z1220 84),Z5305,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2012 71),(R u61 Z6143 61),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3045 121),(R Z7200 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z679,(R (R Z4590 u45 45) u107 107),Z679,Z679⟩,⟨(R u93 Z1487 93),(R Z5417 u63 63),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2212 u41 41) u59 59),Z6743,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3427,(R Z7491 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R (R Z7764 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),Z4941,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,Z5690,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6856,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4206,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z5207 u63 63),Z1105,Z1105⟩,⟨(R Z1870 u116 116),(R (R Z5836 u45 45) u63 63),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u126 Z2816 126),(R Z6996 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z512,(R Z4367 u63 63),Z512,Z512⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5346,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2048,(R (R u61 Z6443 61) u116 116),Z2048,Z2048⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7262,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4626 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,Z5497,Z1553,Z1553⟩,⟨(R u76 Z2288 76),Z6760,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3472,(R Z7562 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z7812,Z141⟩,⟨Z935,(R Z4993 u107 107),Z935,Z935⟩,⟨Z1770,(R (R Z5724 u63 63) u107 107),Z1770,Z1770⟩,⟨(R (R Z2608 u116 116) u122 122),Z6875,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4248,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5253,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,(R Z5861 u63 63),Z1937,Z1937⟩,⟨(R u117 Z2862 117),Z7046,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4466 u63 63),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1372,Z5367,Z1372,Z1372⟩,⟨Z2071,(R (R u61 Z6623 61) u116 116),Z2071,Z2071⟩,⟨Z3319,Z7308,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z749 71),Z4662,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1594 93),Z5606,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u126 Z2384 126),Z6784,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3533,(R Z7621 u116 116),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7714,(R u1 Z18 1)⟩,⟨(R u76 Z797 76),Z4698,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1654 u128 128),(R Z5642 u63 63),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2449 u107 107),Z6814,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z262,Z3911,Z262,Z262⟩,⟨(R u84 Z1017 84),(R Z5030 u45 45),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1823,(R (R Z5790 u45 45) u107 107),Z1823,Z1823⟩,⟨Z2671,Z6927,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),Z4287,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,(R Z5289 u45 45),Z1196,Z1196⟩,⟨(R u7 Z1981 7),(R u61 Z6055 61),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7156 u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4509 u63 63),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5400,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u106 Z2177 106),Z6727,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3385,(R Z7447 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R Z7748 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z4731 u63 63),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5675 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2485,(R Z6840 u28 28),Z2485,Z2485⟩⟩,⟨⟨Z297,Z4100,Z297,Z297⟩,⟨(R u117 (R u93 Z1064 93) 117),Z5054,(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1839,(R Z5817 u45 45),Z1839,Z1839⟩,⟨(R (R u117 Z2767 117) u125 125),Z6973,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4312 u63 63),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1224,(R Z5312 u63 63),Z1224,Z1224⟩,⟨(R u71 Z2019 71),(R u61 Z6247 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3057 121),Z7220,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z687,(R Z4599 u107 107),Z687,Z687⟩,⟨(R (R u93 Z1497 93) u125 125),Z5440,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2248,Z6747,Z2248,Z2248⟩,⟨Z3443,Z7509,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,Z7777,(R u65 Z70 65)⟩,⟨(R u84 Z901 84),Z4946,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1751,Z5695,Z1751,Z1751⟩,⟨(R u121 Z2547 121),(R Z6861 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4223 u45 45),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1113,Z5220,Z1113,Z1113⟩,⟨Z1899,Z5841,Z1899,Z1899⟩,⟨Z2832,(R Z7007 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u76 Z520 76),(R Z4438 u45 45),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5351 u63 63),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2053,(R u61 Z6515 61),Z2053,Z2053⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z7273,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4639 u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1580 93),Z5587,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2332,Z6766,Z2332,Z2332⟩,⟨Z3500,(R Z7594 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3829,(R Z7817 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z945 84),Z4997,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1787,(R Z5730 u45 45),Z1787,Z1787⟩,⟨Z2619,Z6880,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z340 7),Z4262,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5260 u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5868 u63 63),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2866 117),Z7063,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4481 u45 45),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1384,(R Z5372 u63 63),Z1384,Z1384⟩,⟨Z2075,(R u61 Z6675 61),Z2075,Z2075⟩,⟨Z3326,Z7337,Z3326,Z3326⟩⟩,⟨⟨Z761,(R Z4670 u63 63),Z761,Z761⟩,⟨Z1604,(R Z5622 u107 107),Z1604,Z1604⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6788,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3563,Z7639,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7725 u116 116),(R u65 Z22 65)⟩,⟨(R u76 Z801 76),Z4703,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1658 u128 128),Z5650,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2453 u107 107),Z6824,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z270,Z3947,Z270,Z270⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5035 u45 45) u63 63),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1827,(R Z5796 u107 107),Z1827,Z1827⟩,⟨Z2678,Z6939,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z421 65),Z4292,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z5293,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1990 7),(R u61 Z6075 61),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7168 u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z653,(R Z4518 u107 107),Z653,Z653⟩,⟨(R u76 Z1439 76),Z5405,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6731,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3412,Z7464,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R (R Z7752 u28 28) u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z4929 u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1718,(R Z5680 u45 45),Z1718,Z1718⟩,⟨Z2495,(R Z6844 u28 28),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z306 7),Z4111,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z5197,Z1079,Z1079⟩,⟨Z1849,(R Z5823 u45 45),Z1849,Z1849⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6979,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4335 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1228,Z5320,Z1228,Z1228⟩,⟨Z2030,(R u61 Z6295 61),Z2030,Z2030⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z7241,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z700,(R Z4610 u107 107),Z700,Z700⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5476 u107 107),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u106 Z2280 106),Z6752,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3454,(R Z7520 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R Z7792 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),(R Z4951 u63 63),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 Z1755 106),Z5700,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2560,Z6866,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z328 71),Z4230,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1124,Z5241,Z1124,Z1124⟩,⟨(R u117 Z1905 117),(R Z5846 u63 63),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7017,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R Z545 u107 107),Z4447,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1337 u122 122),Z5356,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2059,(R u61 (R Z6551 u28 28) 61),Z2059,Z2059⟩,⟨Z3257,Z7277,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z733 71),(R Z4644 u45 45),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,Z5592,Z1584,Z1584⟩,⟨(R Z2342 u125 125),Z6774,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,Z7607,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3858,(R Z7825 u116 116),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z952 84),(R Z5004 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1794,Z5736,Z1794,Z1794⟩,⟨(R (R Z2635 u49 49) u59 59),Z6894,(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩⟩,⟨⟨(R u7 Z344 7),Z4267,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5266,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1955,(R u61 Z5971 61),Z1955,Z1955⟩,⟨Z2878,Z7077,Z2878,Z2878⟩⟩,⟨⟨Z599,Z4486,Z599,Z599⟩,⟨Z1391,(R Z5385 u107 107),Z1391,Z1391⟩,⟨Z2079,(R (R u61 Z6711 61) u116 116),Z2079,Z2079⟩,⟨Z3335,Z7370,Z3335,Z3335⟩⟩,⟨⟨Z778,Z4676,Z778,Z778⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5627 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2406,Z6792,Z2406,Z2406⟩,⟨Z3569,Z7668,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3611,(R Z7690 u28 28),(R u1 Z7 1)⟩,⟨Z787,Z4687,Z787,Z787⟩,⟨Z1637,Z5633,Z1637,Z1637⟩,⟨Z2430,(R Z6804 u116 116),Z2430,Z2430⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R Z7832 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5021 u45 45) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1816 u107 107),(R Z5742 u63 63),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2661 u116 116),(R Z6915 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4279 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5280 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1963,(R (R u61 Z6023 61) u116 116),Z1963,Z1963⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7135 u28 28) u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z626,Z4496,Z626,Z626⟩,⟨(R u76 Z1426 76),(R Z5391 u45 45),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6718,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3355,(R Z7381 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3656,(R Z7737 u28 28),(R u65 Z27 65)⟩,⟨Z811,Z4722,Z811,Z811⟩,⟨(R u65 Z1689 65),Z5656,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6831,Z2472,Z2472⟩⟩,⟨⟨Z290,Z4059,Z290,Z290⟩,⟨(R u93 Z1051 93),Z5042,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1832,(R Z5805 u107 107),Z1832,Z1832⟩,⟨(R u117 Z2749 117),Z6955,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4304,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),Z5301,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1997 7),(R (R u61 Z6095 61) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7185,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4542,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1481 93),(R Z5411 u63 63),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2198,Z6740,Z2198,Z2198⟩,⟨Z3422,(R Z7477 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R (R Z7761 u28 28) u116 116),(R u65 Z63 65)⟩,⟨Z882,(R Z4936 u63 63),Z882,Z882⟩,⟨(R u106 Z1740 106),(R (R Z5686 u45 45) u63 63),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2505 u128 128),Z6851,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4194,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5203,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1867 u116 116),(R Z5830 u45 45),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z2812 126),(R Z6993 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u106 Z485 106),Z4358,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u121 Z1276 121),Z5341,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2044,(R u61 Z6379 61),Z2044,Z2044⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7254 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4622 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),(R (R Z5487 u45 45) u63 63),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2285,Z6757,Z2285,Z2285⟩,⟨Z3469,Z7549,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R Z7806 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,Z4985,Z917,Z917⟩,⟨Z1765,(R Z5719 u107 107),Z1765,Z1765⟩,⟨Z2596,Z6871,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z333 71),Z4244,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z5250 u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1925,Z5855,Z1925,Z1925⟩,⟨Z2856,(R Z7029 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u76 Z585 76),Z4462,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5364 u107 107),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2068,(R u61 Z6583 61),Z2068,Z2068⟩,⟨(R Z3263 u125 125),Z7300,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z745 71),Z4651,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1590 93),(R Z5600 u45 45),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2377 126),Z6781,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3528,Z7615,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,Z7708,(R u1 Z15 1)⟩,⟨Z794,(R Z4691 u63 63),Z794,Z794⟩,⟨Z1644,Z5638,Z1644,Z1644⟩,⟨Z2441,Z6811,Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R Z7849 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5027 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1820,Z5750,Z1820,Z1820⟩,⟨Z2667,Z6923,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z370 71),(R Z4284 u45 45),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z5285 u45 45),Z1182,Z1182⟩,⟨Z1974,(R u61 Z6043 61),Z1974,Z1974⟩,⟨Z2908,Z7153,Z2908,Z2908⟩⟩,⟨⟨(R u93 Z635 93),Z4506,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u76 Z1430 76),(R (R Z5396 u45 45) u63 63),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u106 Z2164 106),Z6724,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3375,(R Z7442 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R Z7743 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z4727 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5662 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2479 u64 64),Z6835,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z294,(R Z4086 u107 107),Z294,Z294⟩,⟨(R u117 (R u93 Z1058 93) 117),Z5048,(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1836,(R Z5814 u107 107),Z1836,Z1836⟩,⟨(R u117 Z2761 117),(R Z6969 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z457,(R Z4309 u63 63),Z457,Z457⟩,⟨(R u84 Z1221 84),(R Z5306 u63 63),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2013 71),(R u61 (R Z6195 u28 28) 61),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R Z7205 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z680,(R (R Z4592 u45 45) u107 107),Z680,Z680⟩,⟨(R u93 Z1490 93),Z5431,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2213 u41 41) u59 59),Z6744,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3428,Z7505,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R (R Z7766 u28 28) u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),(R Z4943 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 Z1746 106),Z5691,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2541 121),Z6857,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4207,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,(R Z5214 u45 45),Z1107,Z1107⟩,⟨Z1871,(R (R Z5837 u45 45) u63 63),Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4422,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1288,Z5347,Z1288,Z1288⟩,⟨Z2049,(R u61 (R Z6455 u28 28) 61),Z2049,Z2049⟩,⟨(R u126 Z3207 126),Z7265,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4627 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1558,(R Z5498 u63 63),Z1558,Z1558⟩,⟨Z2323,Z6761,Z2323,Z2323⟩,⟨Z3489,(R Z7590 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3825,(R Z7813 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z938 u20 20),(R Z4994 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1773,(R Z5725 u45 45),Z1773,Z1773⟩,⟨(R Z2611 u122 122),(R Z6876 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4251 u63 63),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5255,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5862 u63 63),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u117 Z2863 117),(R Z7051 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4467 u63 63),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1373,Z5368,Z1373,Z1373⟩,⟨Z2072,(R u61 Z6635 61),Z2072,Z2072⟩,⟨Z3321,Z7313,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z751 71),Z4666,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1595 93),(R Z5607 u63 63),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6785,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3534,Z7627,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7715,(R u65 Z19 65)⟩,⟨Z798,Z4699,Z798,Z798⟩,⟨(R Z1655 u128 128),Z5644,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2450 u107 107),(R Z6816 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z267,Z3923,Z267,Z267⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5031 u45 45),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1824,(R (R Z5793 u45 45) u107 107),Z1824,Z1824⟩,⟨Z2672,Z6934,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z398 1),Z4288,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R Z5290 u45 45),Z1197,Z1197⟩,⟨(R u7 Z1984 7),(R u61 Z6059 61),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7161 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4510 u63 63),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1435 84),Z5401,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u106 Z2180 106),Z6728,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3386,(R Z7450 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R Z7749 u28 28),Z35⟩,⟨(R u65 Z849 65),(R Z4732 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5677 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2487,(R Z6841 u28 28),Z2487,Z2487⟩⟩,⟨⟨Z298,Z4102,Z298,Z298⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z5055 u63 63),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z1845,(R Z5820 u45 45),Z1845,Z1845⟩,⟨(R (R u117 Z2769 117) u125 125),Z6975,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4318,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u84 Z1225 84),Z5314,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2021 71),(R u61 (R Z6255 u28 28) 61),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),Z7223,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z689,(R Z4600 u107 107),Z689,Z689⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5446 u45 45),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2250,Z6748,Z2250,Z2250⟩,⟨Z3446,(R Z7510 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7778,(R u65 Z71 65)⟩,⟨(R u84 Z902 84),Z4947,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1752 106),Z5696,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 Z2548 121),Z6862,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4224 u45 45),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,Z5235,Z1114,Z1114⟩,⟨(R u117 Z1900 117),(R Z5842 u63 63),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2848 u53 53),Z7009,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4439 u45 45),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5352,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2054,(R (R u61 Z6527 61) u116 116),Z2054,Z2054⟩,⟨Z3254,Z7274,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z723 7),(R Z4640 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1581 93),(R Z5589 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2334,Z6768,Z2334,Z2334⟩,⟨Z3501,(R (R Z7595 u28 28) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3830,Z7819,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z947 84),Z4999,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1788,(R (R Z5731 u45 45) u63 63),Z1788,Z1788⟩,⟨Z2620,(R Z6881 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z341 7),Z4263,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z5261,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5872 u63 63),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2868,(R Z7066 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z596 76),(R Z4482 u45 45),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1388,(R (R Z5382 u45 45) u107 107),Z1388,Z1388⟩,⟨Z2076,(R u61 Z6679 61),Z2076,Z2076⟩,⟨Z3327,(R Z7355 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z768,(R Z4671 u63 63),Z768,Z768⟩,⟨Z1606,(R (R Z5624 u63 63) u107 107),Z1606,Z1606⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6789,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3564,(R Z7641 u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R Z7728 u116 116),(R u65 Z23 65)⟩,⟨(R u76 Z802 76),Z4704,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1659,(R Z5651 u63 63),Z1659,Z1659⟩,⟨Z2454,Z6825,Z2454,Z2454⟩⟩,⟨⟨Z285,Z3955,Z285,Z285⟩,⟨Z1023,Z5036,Z1023,Z1023⟩,⟨Z1828,(R Z5800 u107 107),Z1828,Z1828⟩,⟨Z2680,Z6941,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z422 65),Z4294,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),Z5295,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1992 7),(R u61 Z6079 61),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7170 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z654,Z4526,Z654,Z654⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5406,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6732,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3413,(R Z7466 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,(R Z7753 u28 28),(R u1 Z40 1)⟩,⟨Z859,Z4931,Z859,Z859⟩,⟨Z1724,(R Z5681 u45 45),Z1724,Z1724⟩,⟨Z2498,(R Z6845 u28 28),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z308 7),Z4114,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R Z5199 u107 107),Z1082,Z1082⟩,⟨Z1855,(R Z5825 u45 45),Z1855,Z1855⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6980 u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4342,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1232,Z5321,Z1232,Z1232⟩,⟨Z2033,(R u61 Z6299 61),Z2033,Z2033⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z7248 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z701,(R Z4614 u107 107),Z701,Z701⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5481 u45 45),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6753,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3455,(R Z7522 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,Z7798,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z4958 u45 45),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1756 106),(R Z5701 u63 63),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z6867 u116 116),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z4231,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1125,Z5242,Z1125,Z1125⟩,⟨(R u117 Z1911 117),Z5850,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2852 117),Z7018,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u76 Z577 76),Z4448,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1338 u122 122),Z5358,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2061,(R u61 (R Z6555 u28 28) 61),Z2061,Z2061⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7285 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4646 u45 45) u63 63),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,Z5593,Z1585,Z1585⟩,⟨(R Z2344 u125 125),Z6775,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3517,Z7608,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3859,Z7827,Z194⟩,⟨Z958,Z5006,Z958,Z958⟩,⟨Z1797,(R Z5737 u63 63),Z1797,Z1797⟩,⟨(R (R Z2637 u49 49) u59 59),(R Z6899 u116 116),(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩⟩,⟨⟨(R u71 Z361 71),Z4270,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z5267 u63 63),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1957,(R u61 (R Z5991 u28 28) 61),Z1957,Z1957⟩,⟨Z2885,(R Z7080 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R Z620 u29 29),Z4490,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1392,(R Z5387 u107 107),Z1392,Z1392⟩,⟨Z2080,Z6713,Z2080,Z2080⟩,⟨Z3339,Z7373,Z3339,Z3339⟩⟩,⟨⟨(R Z779 u12 12),Z4682,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5629 u45 45),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2408,Z6798,Z2408,Z2408⟩,⟨Z3570,Z7669,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7691 u28 28),(R u1 Z12 1)⟩,⟨Z788,Z4688,Z788,Z788⟩,⟨Z1638,Z5635,Z1638,Z1638⟩,⟨Z2431,Z6807,Z2431,Z2431⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R Z7835 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5022 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1817 u107 107),Z5744,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2662 u116 116),Z6919,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4281 u45 45),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z5282 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1965,(R u61 Z6031 61),Z1965,Z1965⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7143 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),Z4502,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1427,(R Z5392 u45 45),Z1427,Z1427⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6720,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3357,(R Z7409 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3658,(R (R Z7739 u28 28) u116 116),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z4723,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5657,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6832,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z291,Z4060,Z291,Z291⟩,⟨(R u117 Z1053 117),Z5044,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1833,(R (R Z5806 u63 63) u107 107),Z1833,Z1833⟩,⟨(R u117 Z2755 117),(R Z6957 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z436,Z4306,Z436,Z436⟩,⟨Z1217,(R Z5302 u63 63),Z1217,Z1217⟩,⟨(R u71 Z2007 71),(R u61 Z6099 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R Z7192 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4546,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1484 93),Z5415,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2207,Z6741,Z2207,Z2207⟩,⟨Z3424,(R Z7481 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R Z7762 u28 28),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),Z4937,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,Z5687,Z1741,Z1741⟩,⟨(R Z2506 u128 128),Z6853,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4202,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5205,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1868 u116 116),(R (R Z5831 u45 45) u63 63),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z2813 126),(R Z6994 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u106 Z486 106),Z4359,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u121 Z1277 121),(R Z5344 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2046,(R (R u61 Z6395 61) u116 116),Z2046,Z2046⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z7255 u28 28) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4623 u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),Z5488,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u76 Z2286 76),Z6758,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3470,(R Z7550 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3820,Z7808,(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z4986,Z928,Z928⟩,⟨Z1767,(R Z5720 u107 107),Z1767,Z1767⟩,⟨Z2605,(R Z6872 u116 116),Z2605,Z2605⟩⟩,⟨⟨Z334,Z4246,Z334,Z334⟩,⟨(R u7 Z1135 7),Z5251,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1928,(R Z5856 u63 63),Z1928,Z1928⟩,⟨Z2859,(R Z7032 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z587 76),Z4463,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5365 u45 45),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2069,(R (R u61 Z6595 61) u116 116),Z2069,Z2069⟩,⟨Z3317,Z7302,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z746 71),Z4654,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1591 93),Z5602,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6782,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3530,(R Z7616 u116 116),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R Z7710 u116 116),(R u1 Z16 1)⟩,⟨(R u76 Z795 76),(R Z4692 u63 63),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1646,Z5640,Z1646,Z1646⟩,⟨Z2443,Z6812,Z2443,Z2443⟩⟩,⟨⟨Z247,Z3881,(R Z7851 u116 116),Z247⟩,⟨(R u84 Z1010 84),(R (R Z5028 u63 63) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1821,(R Z5751 u63 63),Z1821,Z1821⟩,⟨Z2668,Z6925,Z2668,Z2668⟩⟩,⟨⟨Z387,Z4285,Z387,Z387⟩,⟨Z1184,(R Z5286 u45 45),Z1184,Z1184⟩,⟨Z1975,(R u61 Z6047 61),Z1975,Z1975⟩,⟨Z2914,Z7154,Z2914,Z2914⟩⟩,⟨⟨(R u93 Z637 93),Z4507,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1431 84),Z5397,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u106 Z2171 106),Z6725,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3382,(R Z7445 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R Z7744 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z4728 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R (R Z5672 u45 45) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6837 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z295,Z4094,Z295,Z295⟩,⟨(R u93 Z1060 93),Z5049,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1837,(R (R Z5815 u63 63) u107 107),Z1837,Z1837⟩,⟨(R u117 Z2764 117),Z6971,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4310 u63 63),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1222,Z5310,Z1222,Z1222⟩,⟨(R u71 Z2016 71),(R u61 Z6215 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z7208,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z682,(R Z4594 u107 107),Z682,Z682⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5435 u45 45),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2242,Z6745,Z2242,Z2242⟩,⟨Z3430,Z7506,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R (R Z7768 u28 28) u116 116),(R u65 Z68 65)⟩,⟨Z897,(R Z4944 u45 45),Z897,Z897⟩,⟨(R u106 Z1749 106),(R Z5692 u63 63),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 Z2542 121),Z6858,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4211,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z5215,Z1108,Z1108⟩,⟨(R Z1893 u45 45),Z5838,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2825,(R Z7000 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z515 u12 12),Z4426,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5349,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2050,(R u61 Z6471 61),Z2050,Z2050⟩,⟨(R u126 Z3208 126),Z7268,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4628 u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1559,Z5500,Z1559,Z1559⟩,⟨Z2325,(R Z6762 u116 116),Z2325,Z2325⟩,⟨Z3495,(R Z7592 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3827,Z7814,(R Z163 u12 12)⟩,⟨(R Z940 u20 20),Z4995,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1779,(R Z5726 u45 45),Z1779,Z1779⟩,⟨(R (R Z2612 u116 116) u122 122),Z6878,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z4254,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5256,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1947 u54 54),Z5866,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u117 Z2864 117),(R Z7058 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z593 76),Z4470,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1374,Z5370,Z1374,Z1374⟩,⟨Z2073,(R (R u61 Z6647 61) u116 116),Z2073,Z2073⟩,⟨Z3323,Z7325,Z3323,Z3323⟩⟩,⟨⟨Z754,Z4667,Z754,Z754⟩,⟨Z1597,(R Z5619 u107 107),Z1597,Z1597⟩,⟨(R u126 Z2388 126),Z6786,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,(R Z7628 u116 116),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7716 u116 116),(R u65 Z20 65)⟩,⟨Z799,Z4700,Z799,Z799⟩,⟨(R Z1656 u128 128),Z5645,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2451,Z6818,Z2451,Z2451⟩⟩,⟨⟨Z268,Z3927,Z268,Z268⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5033 u45 45),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1825,(R (R Z5794 u45 45) u107 107),Z1825,Z1825⟩,⟨Z2674,Z6935,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z415 65),Z4290,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,(R (R Z5291 u45 45) u63 63),Z1198,Z1198⟩,⟨(R u7 Z1986 7),(R u61 (R Z6063 u28 28) 61),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2928 u128 128),Z7163,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z647,(R Z4511 u63 63),Z647,Z647⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5402 u63 63),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6729 u116 116),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3388,(R (R Z7451 u28 28) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,(R Z7750 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z4921,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R Z5678 u107 107),Z1706,Z1706⟩,⟨Z2489,(R Z6842 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z302 7),Z4103,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1076,(R Z5056 u63 63),Z1076,Z1076⟩,⟨Z1846,(R Z5821 u45 45),Z1846,Z1846⟩,⟨(R (R u117 Z2770 117) u125 125),Z6976,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u106 Z473 106),Z4322,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1226 84),(R Z5318 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2022 71),(R u61 Z6267 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3069 u107 107),Z7224,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z692,(R Z4602 u107 107),Z692,Z692⟩,⟨(R (R u93 Z1499 93) u125 125),Z5458,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2259,Z6749,Z2259,Z2259⟩,⟨Z3449,Z7515,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z87,Z3764,(R Z7780 u116 116),Z87⟩,⟨(R u84 Z903 84),Z4949,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 Z1753 106),(R Z5697 u63 63),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6864,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4226,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1119,Z5236,Z1119,Z1119⟩,⟨Z1902,Z5844,Z1902,Z1902⟩,⟨(R (R Z2849 u53 53) u63 63),(R Z7014 u116 116),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u76 Z525 76),Z4442,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1326,(R Z5354 u107 107),Z1326,Z1326⟩,⟨Z2057,(R u61 (R Z6539 u28 28) 61),Z2057,Z2057⟩,⟨Z3255,Z7275,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z725 7),(R Z4642 u45 45),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1582 93),(R Z5590 u45 45),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2336,(R Z6769 u28 28),Z2336,Z2336⟩,⟨Z3503,(R Z7596 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3832,(R Z7821 u116 116),(R u84 Z183 84)⟩,⟨(R u84 Z948 84),Z5000,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1791,Z5732,Z1791,Z1791⟩,⟨Z2623,(R Z6883 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z342 7),Z4264,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5262,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1951,(R u61 Z5955 61),Z1951,Z1951⟩,⟨Z2869,(R Z7072 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z597 76),(R Z4483 u45 45),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1389,(R Z5383 u107 107),Z1389,Z1389⟩,⟨Z2077,(R (R u61 Z6683 61) u116 116),Z2077,Z2077⟩,⟨Z3328,(R Z7356 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z772,Z4674,Z772,Z772⟩,⟨Z1614,(R Z5625 u45 45),Z1614,Z1614⟩,⟨(R u126 Z2394 126),Z6790,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,(R Z7645 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R Z7734 u28 28),(R u65 Z24 65)⟩,⟨(R u76 Z803 76),(R Z4706 u63 63),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1663 1),(R Z5652 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6826,Z2459,Z2459⟩⟩,⟨⟨Z286,Z3963,Z286,Z286⟩,⟨(R Z1044 u29 29),Z5039,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1829,(R (R Z5801 u63 63) u107 107),Z1829,Z1829⟩,⟨Z2683,Z6943,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z424 65),Z4295,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,Z5296,Z1210,Z1210⟩,⟨(R u7 Z1993 7),(R u61 Z6083 61),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z7172 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z657,Z4531,Z657,Z657⟩,⟨(R u93 Z1475 93),(R Z5407 u63 63),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6733,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3415,Z7470,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R Z7754 u28 28),(R u1 Z43 1)⟩,⟨Z864,Z4932,Z864,Z864⟩,⟨Z1731,(R Z5682 u45 45),Z1731,Z1731⟩,⟨(R Z2501 u128 128),(R (R Z6846 u28 28) u116 116),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z4115,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R Z5200 u45 45),Z1088,Z1088⟩,⟨Z1857,(R Z5826 u45 45),Z1857,Z1857⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6985,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4343,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u121 Z1265 121),Z5324,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2035,(R u61 (R Z6311 u28 28) 61),Z2035,Z2035⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7250 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z702,(R Z4616 u107 107),Z702,Z702⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5482 u45 45),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u106 Z2282 106),(R Z6754 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3456,(R (R Z7529 u28 28) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,Z7799,(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z4959,Z909,Z909⟩,⟨Z1757,Z5705,Z1757,Z1757⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z6868,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z4234,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1126,Z5245,Z1126,Z1126⟩,⟨(R u117 Z1914 117),(R Z5851 u63 63),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2853 117),Z7019,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u76 Z579 76),Z4450,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1339 u122 122),Z5360,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2062,(R u61 (R Z6559 u28 28) 61),Z2062,Z2062⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7288 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4647 u45 45) u63 63),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1586,Z5595,Z1586,Z1586⟩,⟨(R Z2345 u125 125),Z6776,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,(R Z7610 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R Z7828 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z5007,Z969,Z969⟩,⟨(R Z1813 u107 107),Z5738,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2651,Z6901,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z362 71),Z4271,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5277 u45 45) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1959,(R u61 Z6003 61),Z1959,Z1959⟩,⟨Z2888,(R Z7105 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R Z621 u45 45),Z4491,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1393,(R Z5388 u107 107),Z1393,Z1393⟩,⟨Z2081,Z6714,Z2081,Z2081⟩,⟨Z3351,Z7377,Z3351,Z3351⟩⟩,⟨⟨(R Z780 u12 12),Z4683,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5630 u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2425 u45 45) u63 63),Z6801,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3572,(R Z7671 u116 116),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32117 ok32117)
