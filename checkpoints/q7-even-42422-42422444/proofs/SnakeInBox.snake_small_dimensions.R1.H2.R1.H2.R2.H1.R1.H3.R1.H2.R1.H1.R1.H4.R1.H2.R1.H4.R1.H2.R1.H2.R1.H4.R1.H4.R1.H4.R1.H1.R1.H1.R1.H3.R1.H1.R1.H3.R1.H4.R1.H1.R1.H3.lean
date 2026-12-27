import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s20654 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139652205281406) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 7305793435686459179020) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 936845485422542896) (lf 14027399367) (lf 14027399367)) (lf 210015244632158)) (node (node (lf 106507) (lf 1117024662674341964) (lf 106507) (lf 106507)) (node (lf 11879686315) (lf 7453367392674450538516) (lf 11879686315) (lf 11879686315)) (lf 114912858317001) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 7305541231908302716936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7453232287984164061210) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 69825498701903) (lf 83571943637016)) (node (node (lf 85232590957989897477251082) (lf 7305766411889671651336) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691389089) (lf 855774095059959844) (lf 106115691389089) (lf 106115691389089)) (lf 61030076604459) (lf 1144013271600185368))) (node (node (node (lf 1204363) (lf 8265006136212335362102) (lf 1204363) (lf 1204363)) (node (lf 30239724199971) (lf 6125012668180596998164) (lf 30239724199971) (lf 30239724199971)) (node (lf 8634004080183119200394) (lf 111063023157322) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3260675)) (node (node (lf 918813498284261508) (lf 136355147186282) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702699) (lf 7453178242589612261398) (lf 11879702699) (lf 11879702699)) (lf 8855446076609906933904) (lf 3506491)) (node (node (lf 954862087049461892) (lf 5903633718300100444168) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184537) (lf 882790195266093082) (lf 136902151184537) (lf 136902151184537)) (lf 53332690018385) (lf 98967590330412)) (node (node (lf 4228112411) (lf 999873890375893000) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 855775194571587622) (lf 15235342531) (lf 15235342531)) (lf 62129856897103) (lf 14228553756))) (node (node (node (lf 4630814725) (lf 1116998273186922554) (lf 4630814725) (lf 4630814725)) (node (lf 12416508041) (lf 7453223277486374420500) (lf 12416508041) (lf 12416508041)) (node (lf 114362968211596) (lf 7453376426261984362564) (lf 114362968211596) (lf 114362968211596)) (lf 3293453)) (node (node (lf 1433759) (lf 108861583835156) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 792716003695263766) (lf 12953460911) (lf 12953460911)) (lf 14295793812) (lf 3195211)) (node (node (lf 18143619768341) (lf 693629115311538184) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581229) (lf 7453277327278972731424) (lf 1581229) (lf 1581229)) (lf 15369789603) (lf 116560715898938)) (node (node (lf 18144022470681) (lf 675616915825278988) (lf 18144022470681) (lf 18144022470681)) (node (lf 8412670172896167502018) (lf 101166478983210) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9372026984762366017742) (lf 139654620758044))) (node (node (node (lf 1122439) (lf 136354744238144) (lf 1122439) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 7453277320681902964756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 8781650092559614853200) (lf 13893198023) (lf 13893198023)) (lf 3195163)) (node (node (lf 10805715081) (lf 111062486171696) (lf 10805715081) (lf 10805715081)) (node (lf 12148170901) (lf 909809594007109654) (lf 12148170901) (lf 12148170901)) (lf 1794139) (lf 3375473)) (node (node (lf 88520954912905) (lf 828755799051681800) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551833775) (lf 909815091565248544) (lf 140200551833775) (lf 140200551833775)) (lf 131407143526599) (lf 136354072715354)) (node (node (lf 123708011454609) (lf 747674509863337996) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503777987) (lf 909828291610361904) (lf 15503777987) (lf 15503777987)) (lf 1859795) (lf 136351925567546)))) (node (node (node (node (lf 286739) (lf 125359359426656) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 8191246158425383026700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 909831590682116158) (lf 1663051) (lf 1663051)) (lf 140204310388959)) (node (node (lf 1155211) (lf 136354475966560) (lf 1155211) (lf 1155211)) (node (lf 11879686285) (lf 7674737328758622568468) (lf 11879686285) (lf 11879686285)) (lf 123709085556937) (lf 3260715)) (node (node (lf 10182728842672787832836) (lf 5903624711100845686792) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639157) (lf 765696604954247194) (lf 12416639157) (lf 12416639157)) (lf 140202833862875) (lf 1008889888475185176)) (node (node (lf 981886983751221386) (lf 7674728314962298044424) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115288670369) (lf 7674755351953225105444) (lf 106115288670369) (lf 106115288670369)) (lf 131407411962059) (lf 1116994972370288664))) (node (node (node (lf 1597587) (lf 136353670414390) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 7305604288900155785236) (lf 11745419427) (lf 11745419427)) (node (lf 1679437) (lf 130854232637528) (lf 1679437) (lf 1679437)) (lf 3449251)) (node (node (lf 81605370723245044590002182) (lf 1117024664687607914) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 720658409657204758) (lf 11745452199) (lf 11745452199)) (lf 14295916739) (lf 3350935)) (node (node (lf 10256524826167014998022) (lf 7231799291609604079624) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576050203) (lf 7674755346455666966554) (lf 34638576050203) (lf 34638576050203)) (lf 1585320401457315872) (lf 136350985707564)) (node (node (lf 6375858207) (lf 6124985642184786214924) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 7674737338654227218470) (lf 117111478853827) (lf 117111478853827)) (lf 132507192090855) (lf 136351656099868))) (node (node (node (lf 13221568645) (lf 1144030866067931194) (lf 13221568645) (lf 13221568645)) (node (lf 12416491657) (lf 828753600833699860) (lf 12416491657) (lf 12416491657)) (node (lf 6376005711) (lf 8781541999571487998020) (lf 6376005711) (lf 6376005711)) (lf 3260687)) (node (node (lf 1187857) (lf 111061009776666) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 101165136805910) (lf 16174686353) (lf 16174686353)) (lf 16577716423) (lf 3391835)) (node (node (lf 48930482233367) (lf 7453205256490795139080) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244535) (lf 936849888300892192) (lf 35738356244535) (lf 35738356244535)) (lf 15772442819) (lf 981890281211904064)) (node (node (lf 35736342700049) (lf 7305604284502109274124) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412670172895966150788) (lf 8781505956480817807402) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9372026984762097385646) (lf 125358554054700))) (node (node (node (lf 1122313) (lf 1117024661869035584) (lf 1122313) (lf 1122313)) (node (lf 129205167022243) (lf 882806691967041556) (lf 129205167022243) (lf 129205167022243)) (lf 16040714439) (lf 3375389)) (node (node (lf 14027202705) (lf 111063425695806) (lf 14027202705) (lf 14027202705)) (node (lf 12148056213) (lf 999881586957287446) (lf 12148056213) (lf 12148056213)) (lf 190221619118106) (lf 3187075)) (node (node (lf 6789122479188201341064) (lf 7010555456314998652936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9371810785588751548574) (lf 7305658340891777351716) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1892581) (lf 16644866187)) (node (node (lf 1008911880453079184) (lf 828759097855049740) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453701) (lf 7453340386469849055280) (lf 44535120453701) (lf 44535120453701)) (lf 17114800375) (lf 136352328220736)))) (node (node (node (node (lf 1106053) (lf 136354878357606) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 1071933684510818316) (lf 12148056227) (lf 12148056227)) (node (lf 99740291179273090748661770) (lf 891820490707484740) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140204243140798)) (node (node (lf 1155085) (lf 136354878619750) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 909808494495481876) (lf 3288719403) (lf 3288719403)) (lf 123709085556881) (lf 3244337)) (node (node (lf 99516071190661) (lf 828743704423596040) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 855785094605422618) (lf 12416639129) (lf 12416639129)) (lf 140202833862815) (lf 136349643530264)) (node (node (lf 15944730714125) (lf 7674737322161552801800) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 7453250308979743342630) (lf 5033730115) (lf 5033730115)) (lf 130857656139946) (lf 136353670168600))) (node (node (node (lf 872488965) (lf 136354744156214) (lf 872488965) (lf 872488965)) (node (lf 127005338427555) (lf 6272613642368306118676) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 7453376422963449479230) (lf 44535388872717) (lf 44535388872717)) (lf 3178761)) (node (node (lf 1433745) (lf 81373255860236) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 738672808166719510) (lf 16040452263) (lf 16040452263)) (lf 1728659) (lf 3506497)) (node (node (lf 10671562903) (lf 675614716802023432) (lf 10671562903) (lf 10671562903)) (node (lf 12819325083) (lf 999883785980543002) (lf 12819325083) (lf 12819325083)) (lf 15101313232) (lf 123157383012448)) (node (node (lf 14966595743) (lf 7231790286609372577804) (lf 14966595743) (lf 14966595743)) (node (lf 117111747322053) (lf 909818390100131878) (lf 117111747322053) (lf 117111747322053)) (lf 140203907735759) (lf 136352327270428))) (node (node (node (lf 11074183301) (lf 1144050657277231162) (lf 11074183301) (lf 11074183301)) (node (lf 1515697) (lf 8781397857995132813332) (lf 1515697) (lf 1515697)) (node (lf 7449731147) (lf 936857580050448454) (lf 7449731147) (lf 7449731147)) (lf 3195157)) (node (node (lf 2214731785) (lf 111061412429856) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 8191210135125922136086) (lf 12148170899) (lf 12148170899)) (lf 135254830104774) (lf 3318163)) (node (node (lf 48929945329673) (lf 7231862342004387381256) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823350956087) (lf 855771896036704288) (lf 69823350956087) (lf 69823350956087)) (lf 125909249589412) (lf 1008916276754251848)) (node (node (lf 87046201075363972919820312) (lf 7010483400919983849484) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 56630151028807) (lf 7674737340853250474026) (lf 56630151028807) (lf 56630151028807)) (lf 202317723467824) (lf 1144050656337707052))) (node (node (node (lf 9740205143286557491204) (lf 1117015866312753224) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633913990596238000266) (lf 101165002588180) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 53331750412361) (lf 3244321)) (node (node (lf 1812127763) (lf 13959364688) (lf 1812127763) (lf 1812127763)) (node (lf 170428463505430) (lf 7010483408616565243930) (lf 170428463505430) (lf 170428463505430)) (lf 122060489244874) (lf 3383707)) (node (node (lf 828750302635278472) (lf 792708307113869320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1581121) (lf 765702102512386084) (lf 1581121) (lf 1581121)) (lf 1974501) (lf 139654620864638)) (node (node (lf 2617548835) (lf 855785093665898508) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 882802289893998640) (lf 44535120453641) (lf 44535120453641)) (lf 2089207) (lf 1080973873812209736)))) (node (node (node (node (lf 1597573) (lf 954865387798216758) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 7305586274501646270484) (lf 15369412773) (lf 15369412773)) (node (lf 129206375243971) (lf 936857586492899398) (lf 129206375243971) (lf 129206375243971)) (lf 3187075)) (node (node (lf 81000834017446539126980612) (lf 136354744451162) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1071938082557329428) (lf 3154468903) (lf 3154468903)) (lf 132506252353681) (lf 3359035)) (node (node (lf 810731505810817156) (lf 7453151213295266594824) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 7453340374375221149722) (lf 12416622745) (lf 12416622745)) (lf 17114587343) (lf 123154362794012)) (node (node (lf 2214846491) (lf 8191264170624869285896) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 7453277330577507614758) (lf 14161584323) (lf 14161584323)) (lf 1957999) (lf 1117019161626460184))) (node (node (node (lf 1409392645) (lf 1144050657008795702) (lf 1409392645) (lf 1409392645)) (node (lf 1368229) (lf 7453205263087864905748) (lf 1368229) (lf 1368229)) (node (lf 114912724033677) (lf 909831584239665214) (lf 114912724033677) (lf 114912724033677)) (lf 3293449)) (node (node (lf 1695883) (lf 111060070252556) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 7453250300183650320406) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14295908548) (lf 3227975)) (node (node (lf 12282159251) (lf 7010456377123196321800) (lf 12282159251) (lf 12282159251)) (node (lf 1581243) (lf 7453232291282698944544) (lf 1581243) (lf 1581243)) (lf 15101198496) (lf 139650057355275)) (node (node (lf 12819095703) (lf 8781316788803793485836) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 7305703380186586021930) (lf 125908377247941) (lf 125908377247941)) (lf 131407411994799) (lf 125359358738460))) (node (node (node (lf 73735) (lf 1144030866470584384) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 7453250299084138692628) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 999910174259609674) (lf 14027448523) (lf 14027448523)) (lf 3277079)) (node (node (lf 5436219409) (lf 104465013653546) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 7453376400973216923670) (lf 12550824083) (lf 12550824083)) (lf 135254830006422) (lf 3514795)) (node (node (lf 101715094462613) (lf 7231871349203642138632) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691372719) (lf 882793493800976416) (lf 106115691372719) (lf 106115691372719)) (lf 16040911047) (lf 119860995645530)) (node (node (lf 123708011454623) (lf 7453223273088327909388) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736546106338197510) (lf 8191264189316566958122) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507124760752) (lf 136351657132086))) (node (node (node (lf 10268844169) (lf 136353670594636) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131661) (lf 7674701299961603538964) (lf 26941055131661) (lf 26941055131661)) (lf 62127843418185) (lf 3162407)) (node (node (lf 14161191059) (lf 5682227753418909384712) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 7305649328194964455450) (lf 105015777091735) (lf 105015777091735)) (lf 999919527894007962) (lf 3506559)) (node (node (lf 32437539397651) (lf 909828288926007304) (lf 32437539397651) (lf 32437539397651)) (node (lf 1441187619047604256) (lf 855785095276511268) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1974473) (lf 837768496938434584)) (node (node (lf 11476967587) (lf 101164465717260) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 7674755358550294872112) (lf 48933166948361) (lf 48933166948361)) (lf 2023607) (lf 119860995981402))))) (node (node (node (node (node (lf 286725) (lf 125358956773466) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 7453376395475658784780) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 999895880608448560) (lf 114912455614601) (lf 114912455614601)) (lf 210015244632126)) (node (node (lf 221195) (lf 1144050658485190732) (lf 221195) (lf 221195)) (node (lf 11611234469) (lf 882786896731209748) (lf 11611234469) (lf 11611234469)) (lf 123709085573325) (lf 3162411)) (node (node (lf 1220629) (lf 7453115184498247565320) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 747682206444732442) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12913153249393756454942) (lf 774702707851493400)) (node (node (lf 837756402512576650) (lf 7453340364479616499720) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691323553) (lf 7453367401470543560740) (lf 106115691323553) (lf 106115691323553)) (lf 199018987479114) (lf 7084369463003828371480))) (node (node (node (lf 1335435) (lf 1026926280371077174) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 6272586620770541846548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478226456714) (lf 114361558040656) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3293443)) (node (node (lf 7527046280383705464964) (lf 1117021365884239974) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 693636811892932630) (lf 11879702695) (lf 11879702695)) (lf 8855446076609772716176) (lf 3522875)) (node (node (lf 954862087250813060) (lf 6051207670890045292552) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711622809) (lf 7453376403172240179226) (lf 16711622809) (lf 16711622809)) (lf 53332690018337) (lf 819749699241558060)) (node (node (lf 6375596059) (lf 1071931485487562760) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 7305793449980110340134) (lf 14161633475) (lf 14161633475)) (lf 69826572574799) (lf 16644472860))) (node (node (node (lf 9463472261) (lf 1117004870256787514) (lf 9463472261) (lf 9463472261)) (node (lf 1515687) (lf 738671708655091732) (lf 1515687) (lf 1515687)) (node (lf 1695823) (lf 7674737355146901635140) (lf 1695823) (lf 1695823)) (lf 3162383)) (node (node (lf 1695903) (lf 87971265249306) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 855785094336987158) (lf 16174686383) (lf 16174686383)) (lf 14967005383) (lf 3293515)) (node (node (lf 13745439023113) (lf 828750301493461000) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482925) (lf 792721501253402656) (lf 1482925) (lf 1482925)) (lf 15772475619) (lf 1053944576715079738)) (node (node (lf 35736342732825) (lf 6125012663782550487052) (lf 35736342732825) (lf 35736342732825)) (node (lf 7822338331541218279556) (lf 7453340383171314171946) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9372026984762366017710) (lf 136351522848812))) (node (node (node (lf 1237127) (lf 1144039662563606592) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 792714904183635988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 1071978764487606360) (lf 14966972619) (lf 14966972619)) (lf 3244315)) (node (node (lf 14026940553) (lf 12752191550) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 8191264178321450680342) (lf 99517816152213) (lf 99517816152213)) (lf 52232909840411) (lf 3457393)) (node (node (lf 101715631349909) (lf 7453250292487068925960) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200551833759) (lf 8191264183819008819232) (lf 140200551833759) (lf 140200551833759)) (lf 135805726941383) (lf 1035951068658057312)) (node (node (lf 864779649745617040) (lf 7305676342096147333132) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15503843527) (lf 936849889374634032) (lf 15503843527) (lf 15503843527)) (lf 1859763) (lf 1144016572014116922)))) (node (node (node (node (lf 548883) (lf 136354475704416) (lf 548883) (lf 548883)) (node (lf 1315075282931302404) (lf 7674755338759085572108) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 58829979623499) (lf 936853188446388286) (lf 58829979623499) (lf 58829979623499)) (lf 140203773386943)) (node (node (lf 1269899) (lf 128658163007594) (lf 1269899) (lf 1269899)) (node (lf 11611185293) (lf 891794095985967124) (lf 11611185293) (lf 11611185293)) (lf 132505178579145) (lf 3309867)) (node (node (lf 99516071190675) (lf 6051198663690790535176) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 7305703371390492999706) (lf 101717107974297) (lf 101717107974297)) (lf 15101321423) (lf 1035911486239457304)) (node (node (lf 8043618172539877081226) (lf 882780299661443080) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 869299194036617376) (lf 909817290588504100) (lf 869299194036617376) (lf 869299194036617376)) (lf 131407411962027) (lf 1026926278357811224))) (node (node (node (lf 1597603) (lf 1144030865799495734) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 7453178241490100633620) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 7305793463174249873470) (lf 44535388921925) (lf 44535388921925)) (lf 3482023)) (node (node (lf 1187979) (lf 1144050660498456682) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 8781370837496880168982) (lf 12819226795) (lf 12819226795)) (lf 14295916691) (lf 3375425)) (node (node (lf 10256632915856673923078) (lf 7305586267904576503816) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 172627486793770) (lf 909811793030365210) (lf 172627486793770) (lf 172627486793770)) (lf 1585320401457250336) (lf 1144008872412823596)) (node (node (lf 10805829787) (lf 6272559594774731063308) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 891803991590617126) (lf 117111747289283) (lf 117111747289283)) (lf 140203907735787) (lf 1144014369366392860))) (node (node (node (lf 10000375941) (lf 136354744188986) (lf 10000375941) (lf 10000375941)) (node (lf 1515685) (lf 7010510426915794632724) (lf 1515685) (lf 1515685)) (node (lf 7449747535) (lf 936856480538820676) (lf 7449747535) (lf 7449747535)) (lf 3293455)) (node (node (lf 1140957193) (lf 10335485978) (lf 1140957193) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 7305766419586253045782) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14966907031) (lf 3473755)) (node (node (lf 48929945346057) (lf 720650713075810312) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244511) (lf 101165807894560) (lf 35738356244511) (lf 35738356244511)) (lf 15772442787) (lf 136352327852096)) (node (node (lf 53330676293657) (lf 7453178237092054122508) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172896167501956) (lf 7305793452179133595690) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1974385) (lf 136353670332460))) (node (node (node (lf 9739988966106397196292) (lf 1144050657679884352) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6862972516324592599178) (lf 891813891221798932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16040845519) (lf 3490077)) (node (node (lf 1204243) (lf 114361960628286) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 1071939182068957206) (lf 828761849185206420) (lf 828761849185206420)) (lf 122610245066955) (lf 3219847)) (node (node (lf 720660063086346376) (lf 7231916385199915925512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9371810785588751483038) (lf 7453232293481722200100) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1974503) (lf 136355146457194)) (node (node (lf 8265006124671624741008) (lf 7305703363693911605260) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 48933166964805) (lf 855780692129726512) (lf 48933166964805) (lf 48933166964805)) (lf 2040055) (lf 1144019870549000256)))) (node (node (node (node (lf 1138821) (lf 136355146793066) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 5682272796012252938260) (lf 15369281699) (lf 15369281699)) (node (lf 120410416455883) (lf 909834889216999492) (lf 120410416455883) (lf 120410416455883)) (lf 140203706269886)) (node (node (lf 42334217805837) (lf 136355147055210) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 8781559987581718446100) (lf 3288719399) (lf 3288719399)) (lf 132505178579089) (lf 3260721)) (node (node (lf 117108257235077) (lf 7010429355525432049672) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622839) (lf 909828290133966874) (lf 16711622839) (lf 16711622839)) (lf 14967070927) (lf 100064886702108)) (node (node (lf 18143888187405) (lf 891787498916200456) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 765703202024013862) (lf 5033746499) (lf 5033746499)) (lf 130857655943338) (lf 1026943870544117784))) (node (node (node (lf 1409359877) (lf 1144039661892517942) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 6493974571253223391252) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 7674737351848366751806) (lf 114912724082885) (lf 114912724082885)) (lf 3211529)) (node (node (lf 1695889) (lf 87970325725196) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 7305658333195195957270) (lf 16040583343) (lf 16040583343)) (lf 14698569923) (lf 3522881)) (node (node (lf 12282175639) (lf 8781325793804024987656) (lf 12282175639) (lf 12282175639)) (node (lf 12550758555) (lf 1071941381092212762) (lf 12550758555) (lf 12550758555)) (lf 15101313184) (lf 16644472967)) (node (node (lf 10671579287) (lf 7305577262904345001996) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 8191264187117543702566) (lf 125907840344261) (lf 125907840344261)) (lf 140203907735727) (lf 1144019866924613660))) (node (node (node (lf 13221666949) (lf 1117002671636152384) (lf 13221666949) (lf 13221666949)) (node (lf 1450121) (lf 6494019607249497178132) (lf 1450121) (lf 1450121)) (node (lf 6375989319) (lf 8781587036667273412678) (lf 6375989319) (lf 6375989319)) (lf 3162391)) (node (node (lf 3288473609) (lf 10738139168) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 7305793441184017317910) (lf 12282388643) (lf 12282388643)) (lf 122059885166742) (lf 3342687)) (node (node (lf 48930482233353) (lf 7305649318299359805448) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216705591) (lf 8191210140623480274976) (lf 69823216705591) (lf 69823216705591)) (lf 1892455) (lf 136352864723016)) (node (node (lf 87046201075363972919787536) (lf 7305631306099873546252) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630151012419) (lf 891806190613872682) (lf 56630151012419) (lf 56630151012419)) (lf 16175194321) (lf 837769598329110582))) (node (node (node (lf 9740205143287027277830) (lf 136354744303688) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633913991695749628042) (lf 1071957876316946452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 62127843434569) (lf 3277089)) (node (node (lf 10134659219) (lf 130855843250256) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 7305631313796454940698) (lf 105015777091763) (lf 105015777091763)) (lf 122060489244826) (lf 3408255)) (node (node (lf 828750302635262088) (lf 855785093397463048) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738356162593) (lf 7305703376888051138596) (lf 35738356162593) (lf 35738356162593)) (lf 2040037) (lf 125354526343192)) (node (node (lf 2885984291) (lf 882806691430170636) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 7453376415266868084784) (lf 48933166964745) (lf 48933166964745)) (lf 17114783927) (lf 136352865091656)))) (node (node (node (node (lf 1204359) (lf 1026922981836144694) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 7453160227091591118868) (lf 15369281669) (lf 15369281669)) (node (lf 129207314784459) (lf 108863999901766) (lf 129207314784459) (lf 129207314784459)) (lf 3195139)) (node (node (lf 112709673787525) (lf 1144050659424714842) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243499) (lf 5903651740395191353366) (lf 4228243499) (lf 4228243499)) (lf 8855446076609906966728) (lf 3391803)) (node (node (lf 954846693886673028) (lf 7674512142180183867400) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711622837) (lf 855768597501820954) (lf 16711622837) (lf 16711622837)) (lf 17114587295) (lf 128652189450268)) (node (node (lf 2214846487) (lf 8781559980984648679432) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 909828290939273254) (lf 15235326147) (lf 15235326147)) (lf 62129856929895) (lf 1117024659184680984))) (node (node (node (lf 2483134469) (lf 954868686601584698) (lf 2483134469) (lf 2483134469)) (node (lf 12416589991) (lf 720657310145576980) (lf 12416589991) (lf 12416589991)) (node (lf 114362968260804) (lf 936853182003937342) (lf 114362968260804) (lf 114362968260804)) (lf 3178765)) (node (node (lf 1302663) (lf 114358605185036) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 765694405930991638) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14295908500) (lf 3260743)) (node (node (lf 12282224791) (lf 7231817306008113594376) (lf 12282224791) (lf 12282224791)) (node (lf 1532085) (lf 747685504979615776) (lf 1532085) (lf 1532085)) (lf 15504023779) (lf 139650057461886)) (node (node (lf 14966579351) (lf 5682272791614206427148) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 7453277332776530870314) (lf 117111747289221) (lf 117111747289221)) (lf 140203773485263) (lf 136354475016220))) (node (node (node (lf 188423) (lf 9371927879724791709760) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 765693306419363860) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 1071967769371279434) (lf 14027448519) (lf 14027448519)) (lf 3293463)) (node (node (lf 9731940489) (lf 111062083518506) (lf 9731940489) (lf 9731940489)) (node (lf 6863008549520194945170) (lf 7674737329858134196246) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1108007568218308758) (lf 3457387)) (node (node (lf 88520954929289) (lf 7305658325498614562824) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691372703) (lf 7453376406470775062560) (lf 106115691372703) (lf 106115691372703)) (lf 16040911015) (lf 123159530496096)) (node (node (lf 106113677861009) (lf 738667310608580620) (lf 106113677861009) (lf 106113677861009)) (node (lf 13490512067) (lf 999892582073565226) (lf 13490512067) (lf 13490512067)) (lf 2023651) (lf 1144014372990861366))) (node (node (node (lf 13490069641) (lf 1117012568046256204) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 855765298966937620) (lf 24741897609229) (lf 24741897609229)) (lf 62128917192781) (lf 3211559)) (node (node (lf 10403111059) (lf 5903588682303826657288) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 7453223280784909303834) (lf 105015642841239) (lf 105015642841239)) (lf 1826911) (lf 3539327)) (node (node (lf 50031738724379) (lf 936849886690279432) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926222913568) (lf 909828290805055524) (lf 175926222913568) (lf 175926222913568)) (lf 2040009) (lf 116560313384984)) (node (node (lf 12013838499) (lf 7305766414088694906892) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 909823887658270768) (lf 48933703852041) (lf 48933703852041)) (lf 16712122552) (lf 123159530864736))))) (node (node (node (node (node (lf 548869) (lf 136354073051226) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 7674737324360576057356) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 882809992917844030) (lf 114912455598217) (lf 114912455598217)) (lf 210015244501054)) (node (node (lf 352267) (lf 136354073313370) (lf 352267) (lf 352267)) (node (lf 11611234445) (lf 8781532965983954173972) (lf 11611234445) (lf 11611234445)) (lf 132505178595533) (lf 3195179)) (node (node (lf 15944596496403) (lf 630578720528236552) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 7305676349792728727578) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12913288357932668928030) (lf 900803497418096664)) (node (node (lf 981871590588432522) (lf 855758701897170952) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953526433) (lf 7674737337554715590692) (lf 12953526433) (lf 12953526433)) (lf 199018987479082) (lf 1116992773347000344))) (node (node (node (lf 1597579) (lf 1116998272918487094) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 6493947549655459119124) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058123378647646346) (lf 999913478834339920) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3318163)) (node (node (lf 918828891648401546) (lf 1117024664419172454) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819243183) (lf 8191048005539336503318) (lf 12819243183) (lf 12819243183)) (lf 1745107) (lf 3211583)) (node (node (lf 1237015) (lf 6493929528659879837704) (lf 1237015) (lf 1237015)) (node (lf 9150449853405433594008) (lf 7674737332057157451802) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 53332689952801) (lf 864785695515344940)) (node (node (lf 4228112407) (lf 5534689831825006821388) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 882796792335859750) (lf 15235375299) (lf 15235375299)) (lf 69826438324327) (lf 139650057355292))) (node (node (node (lf 10000343173) (lf 125358554169402) (lf 10000343173) (lf 10000343173)) (node (lf 1368201) (lf 6272640663966070390804) (lf 1368201) (lf 1368201)) (node (lf 5436465227) (lf 891820484265033796) (lf 5436465227) (lf 5436465227)) (lf 3211535)) (node (node (lf 1695919) (lf 93468823470106) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 909828289865531414) (lf 12953460909) (lf 12953460909)) (lf 14967005335) (lf 3342681)) (node (node (lf 48929945346069) (lf 7231844327605877866504) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565599989932) (lf 855785095008075808) (lf 105565599989932) (lf 105565599989932)) (lf 15504007363) (lf 136351925231674)) (node (node (lf 53328528777241) (lf 6272586616372495335436) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 7674701312056231444522) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8855513644349823500462) (lf 1116992774689177644))) (node (node (node (lf 1368199) (lf 1117019164310814784) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 8781442893991406600212) (lf 129204361732267) (lf 129204361732267)) (lf 16040714443) (lf 3277083)) (node (node (lf 11879587985) (lf 13557497930) (lf 11879587985) (lf 11879587985)) (node (lf 12416622741) (lf 8781559988681230073878) (lf 12416622741) (lf 12416622741)) (lf 190221820583962) (lf 3482023)) (node (node (lf 101715094446217) (lf 765686709349597192) (lf 101715094446217) (lf 101715094446217)) (node (lf 7084410014100092207262) (lf 936836689329520672) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 9076870067985174806694) (lf 136354475335776)) (node (node (lf 1008894837821472912) (lf 7453250294686092181516) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8486430125394151096454) (lf 101166881636400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1728691) (lf 116561118920768)))) (node (node (node (node (lf 548899) (lf 128658162745450) (lf 548899) (lf 548899)) (node (lf 1315075282931302404) (lf 909804096448970764) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 58829979639883) (lf 104465953390654) (lf 58829979639883) (lf 58829979639883)) (lf 140204243271902)) (node (node (lf 1400971) (lf 131956697890928) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 8191246162823429537812) (lf 792728653582860428) (lf 792728653582860428)) (lf 114912724066449) (lf 3178801)) (node (node (lf 117108257235091) (lf 6124985639985762959368) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526455) (lf 7453277323980437848090) (lf 12953526455) (lf 12953526455)) (lf 17114603743) (lf 1080947482513244184)) (node (node (lf 18143888236565) (lf 8781532959386884407304) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 936838888352776228) (lf 1597507) (lf 1597507)) (lf 131407411765419) (lf 1116998270905221144))) (node (node (node (lf 7158066364012550996100) (lf 1117012566569861174) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 693635712381304852) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921869) (lf 7453367415764194721854) (lf 44535388921869) (lf 44535388921869)) (lf 3514795)) (node (node (lf 1187975) (lf 1144050660901109872) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 7305649325995941199894) (lf 16040452267) (lf 16040452267)) (lf 1794259) (lf 3408193)) (node (node (lf 10256632915856606773254) (lf 7453160220494521352200) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 172627486793754) (lf 936833390794637338) (lf 172627486793754) (lf 172627486793754)) (lf 1585320401054597152) (lf 14228553863)) (node (node (lf 10805829783) (lf 6493920523659648335884) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 8781541983078813581350) (lf 125907840311491) (lf 125907840311491)) (lf 132507192090831) (lf 981886979388424220))) (node (node (node (lf 11074117765) (lf 1144039662160953402) (lf 11074117765) (lf 11074117765)) (node (lf 1351817) (lf 7231871355800711905300) (lf 1351817) (lf 1351817)) (node (lf 5302214727) (lf 999906875724726340) (lf 5302214727) (lf 5302214727)) (lf 3326223)) (node (node (lf 2214731789) (lf 104464342564896) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 7453340372176197894166) (lf 12282405043) (lf 12282405043)) (lf 16577716375) (lf 3244383)) (node (node (lf 18143619751945) (lf 8781370829800298774536) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956091) (lf 7453340377673756033056) (lf 69823350956091) (lf 69823350956091)) (lf 8634112179769926238370) (lf 136352327884864)) (node (node (lf 87045020344130017658339344) (lf 693631314334793740) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 43435608825923) (lf 7453367404769078444074) (lf 43435608825923) (lf 43435608825923)) (lf 202317723713616) (lf 136354744074284))) (node (node (node (lf 79791760533807327459983364) (lf 1117004871196311624) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 909828289731313684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1712209) (lf 3178785)) (node (node (lf 1543675923) (lf 130854635290686) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 6125039693076896153626) (lf 1499191) (lf 1499191)) (lf 122610245066907) (lf 3416479)) (node (node (lf 828750302635278484) (lf 7305703361494888349704) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9371810785588483047582) (lf 7305676355290286866468) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 2040039) (lf 136355549077616)) (node (node (lf 1008911880453030032) (lf 7453277316283856453644) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 40136939708425) (lf 7305793455477668479024) (lf 40136939708425) (lf 40136939708425)) (lf 16712130743) (lf 918844287226576968)))) (node (node (node (node (lf 1204357) (lf 136355549446256) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 6124994653782087483412) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206509478091) (lf 936856486981271620) (lf 129206509478091) (lf 129206509478091)) (lf 1148553160883421374)) (node (node (lf 80999653353768227677749252) (lf 136355549708400) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 936830092259754004) (lf 4228259887) (lf 4228259887)) (lf 132506252353737) (lf 3309873)) (node (node (lf 117110136316053) (lf 7231790284410349322248) (lf 117110136316053) (lf 117110136316053)) (node (lf 136901614297241) (lf 936849887898239002) (lf 136901614297241) (lf 136901614297241)) (lf 17114587355) (lf 105562444922908)) (node (node (lf 1279039888305635348) (lf 7674755336560062316552) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356277955) (lf 7010555472807673069606) (lf 13356277955) (lf 13356277955)) (lf 129207784521898) (lf 1117015863091527704))) (node (node (node (lf 2483101701) (lf 1117019163639726134) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 7010483405318030360596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 891817185730150462) (lf 114912724082829) (lf 114912724082829)) (lf 3227913)) (node (node (lf 1302667) (lf 12349177868) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 7453232285785140805654) (lf 1450033) (lf 1450033)) (lf 14698569875) (lf 3547567)) (node (node (lf 100615985488019) (lf 5903651732698609958920) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911211163) (lf 7453223284083444187168) (lf 105015911211163) (lf 105015911211163)) (lf 123709957996704) (lf 16644472971)) (node (node (lf 12819095707) (lf 7453151215494289850380) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 936839987864404006) (lf 125908377215173) (lf 125908377215173)) (lf 140203773485287) (lf 136353132675100))) (node (node (node (lf 13221798021) (lf 1117004870659440704) (lf 13221798021) (lf 13221798021)) (node (lf 1515657) (lf 828755799856988180) (lf 1515657) (lf 1515657)) (node (lf 7449731143) (lf 999907975236354118) (lf 7449731143) (lf 7449731143)) (lf 3211543)) (node (node (lf 5435957257) (lf 111061680865316) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 7453367393773962166294) (lf 12282388627) (lf 12282388627)) (lf 135254830104726) (lf 3408225)) (node (node (lf 88520954929301) (lf 738665111585325064) (lf 88520954929301) (lf 88520954929301)) (node (lf 96111964126363120197550110) (lf 7305793446681575456800) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 61029808136231) (lf 136353133191244)) (node (node (lf 106113677910169) (lf 7453205258689818394636) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027628456416746422278) (lf 7674755355251759988778) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16175194289) (lf 864791196093382710))) (node (node (node (lf 10268778629) (lf 1117024662405906504) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 7305766418486741418004) (lf 1417261) (lf 1417261)) (lf 62128917192783) (lf 3195173)) (node (node (lf 10403094675) (lf 5460866824533992112136) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 7453205266386399789082) (lf 101717107957927) (lf 101717107957927)) (lf 122060489179290) (lf 3441023)) (node (node (lf 1269787) (lf 882806691161735176) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 7453277329477995986980) (lf 175926223028272) (lf 175926223028272)) (lf 1876169) (lf 136349642620952)) (node (node (lf 2886000675) (lf 909828289194442764) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 7674737344151785357360) (lf 48933703852101) (lf 48933703852101)) (lf 2023655) (lf 1080976072835465292)))) (node (node (node (node (lf 1335431) (lf 1116994974383554614) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 675621313871790100) (lf 125906229436549) (lf 125906229436549)) (node (lf 129207314768067) (lf 999907981276201030) (lf 129207314768067) (lf 129207314768067)) (lf 3227907)) (node (node (lf 112711552868493) (lf 136354744500320) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 7010456384819777716246) (lf 4228243495) (lf 4228243495)) (lf 8265082710607389065360) (lf 3440955)) (node (node (lf 954862087250813074) (lf 666607517547266056) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953526425) (lf 8191210137324945391642) (lf 12953526425) (lf 12953526425)) (lf 9371954918371161129118) (lf 16644104220)) (node (node (lf 4228128799) (lf 936823495189987336) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 101166210547750) (lf 13624729795) (lf 13624729795)) (lf 69826572574827) (lf 1144050654995529752))) (node (node (node (lf 4630618117) (lf 1026926280639512634) (lf 4630618117) (lf 4630618117)) (node (lf 11879637129) (lf 8781370836397368541204) (lf 11879637129) (lf 11879637129)) (node (lf 114362968260748) (lf 8191291221909447508030) (lf 114362968260748) (lf 114362968260748)) (lf 3195149)) (node (node (lf 1433735) (lf 9395961868) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333678096) (lf 7305703369191469744150) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 117112082825364) (lf 3293511)) (node (node (lf 6715326495144419672198) (lf 7305604282303086018568) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1532077) (lf 7453250305681208459296) (lf 1532077) (lf 1532077)) (lf 15772459235) (lf 981884783653765174)) (node (node (lf 14966841503) (lf 7305586270103599759372) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 792726998811541546) (lf 125907840311429) (lf 125907840311429)) (lf 140203773485231) (lf 16644866076))) (node (node (node (lf 319495) (lf 1026943873228472384) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 7010555462912068419604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 999913472794493008) (lf 14966989007) (lf 14966989007)) (lf 3326231)) (node (node (lf 10805715085) (lf 130853293113386) (lf 10805715085) (lf 10805715085)) (node (lf 12416622771) (lf 891795195497594902) (lf 12416622771) (lf 12416622771)) (lf 53332287234073) (lf 3285391)) (node (node (lf 101715631349911) (lf 7453232278088559411208) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200686117047) (lf 891800693055733792) (lf 140200686117047) (lf 140200686117047)) (lf 16577781959) (lf 16644735111)) (node (node (lf 123705863905425) (lf 7305658327697637818380) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503794375) (lf 855785096081817648) (lf 15503794375) (lf 15503794375)) (lf 2023635) (lf 864793395116638266))) (node (node (node (lf 13490135177) (lf 1117015866581188684) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 8781505944386189901844) (lf 26941055082509) (lf 26941055082509)) (lf 62128917192777) (lf 3227943)) (node (node (lf 12013723795) (lf 828739306377019400) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 738675007189975066) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332690034767) (lf 83571943604235)) (node (node (lf 85231410240267290920763402) (lf 101164197281800) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575609) (lf 7305766427282834440228) (lf 12953575609) (lf 12953575609)) (lf 1117024664420122824) (lf 125356406407192)) (node (node (lf 15235063971) (lf 7453340366678639755276) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614661) (lf 8191264192615101841456) (lf 114912455614661) (lf 114912455614661)) (lf 2089087) (lf 15302557876))))) (node (node (node (node (node (lf 155659) (lf 1144034164200161370) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 891789697939456012) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 891817192172601406) (lf 13490495625) (lf 13490495625)) (lf 1720444884026638398)) (node (node (lf 614411) (lf 125359359688800) (lf 614411) (lf 614411)) (node (lf 11879686309) (lf 7453376399873705295892) (lf 11879686309) (lf 11879686309)) (lf 123709085573321) (lf 3244331)) (node (node (lf 10182728842672787832836) (lf 5682263782215928414216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 7453250302382673575962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321435) (lf 116558434197528)) (node (node (lf 981886983952621706) (lf 7305793433487435923464) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953460897) (lf 891802892078989348) (lf 12953460897) (lf 12953460897)) (lf 199018785882154) (lf 8633913979596758794264))) (node (node (node (lf 1335443) (lf 1117004869988352054) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 7010456383720266088468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478159274122) (lf 122058139484248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3350935)) (node (node (lf 918828891447050372) (lf 1144050660230021222) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040468655) (lf 7453205264187376533526) (lf 16040468655) (lf 16040468655)) (lf 14698586323) (lf 3277119)) (node (node (lf 84022336846697872777953286) (lf 828744803935240200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 891797394520850458) (lf 1531963) (lf 1531963)) (lf 53332287299617) (lf 1053936879865249836)) (node (node (lf 6375596055) (lf 5903624713299868942348) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181763) (lf 7453376409769309945894) (lf 42336097181763) (lf 42336097181763)) (lf 110620845065368920025317422) (lf 864791188308672540))) (node (node (node (lf 11074084997) (lf 136353670447162) (lf 11074084997) (lf 11074084997)) (node (lf 1450149) (lf 6494001592850987663380) (lf 1450149) (lf 1450149)) (node (lf 5436465223) (lf 8191246189211708604484) (lf 5436465223) (lf 5436465223)) (lf 3244303)) (node (node (lf 7600842271574581133446) (lf 104463939911706) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 936849887629803542) (lf 12953460881) (lf 12953460881)) (lf 14161600663) (lf 3359067)) (node (node (lf 18143619768329) (lf 7305631303900850290696) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 909828290536620064) (lf 1564735) (lf 1564735)) (lf 15504007331) (lf 900825487650652224)) (node (node (lf 53330676293661) (lf 7010456379322219577356) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 855777393594843178) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9372026984762365821102) (lf 1116998272247398444))) (node (node (node (lf 1630343) (lf 1117021363334103104) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 855785094202769428) (lf 129204361715875) (lf 129204361715875)) (lf 14966972615) (lf 3293467)) (node (node (lf 14027071633) (lf 15973417070) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 936831191771381782) (lf 101716973625493) (lf 101716973625493)) (lf 1558297154224209946) (lf 3252619)) (node (node (lf 101715631349897) (lf 828759097586614280) (lf 101715631349897) (lf 101715631349897)) (node (lf 9371810785588751548590) (lf 1071944679627096096) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16711999717) (lf 16644866183)) (node (node (lf 1008911880453079192) (lf 765688908372852748) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1646665) (lf 7305766433879904206896) (lf 1646665) (lf 1646665)) (lf 135255098540210) (lf 125357211942976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644866228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 160531180961796) (lf 999876089399148556) (lf 160531180961796) (lf 160531180961796)) (node (lf 99739700883462732043010058) (lf 1071961177267748926) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140204243271870)) (node (node (lf 1663115) (lf 16644866260) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 7674755343157132083220) (lf 1433647) (lf 1433647)) (lf 132506252353741) (lf 3211569)) (node (node (lf 117110136283283) (lf 6493920521460625080328) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719513) (lf 792718202718519322) (lf 106115288719513) (lf 106115288719513)) (lf 15101321375) (lf 136349643497496)) (node (node (lf 18143888236557) (lf 7453376393276635529224) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 999889283538681892) (lf 4765294659) (lf 4765294659)) (lf 130857656139978) (lf 1117004867975086104))) (node (node (node (lf 1089541) (lf 9371927874227233570870) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 6125039689778361270292) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 882809986475393086) (lf 42336231399437) (lf 42336231399437)) (lf 3383707)) (node (node (lf 1302673) (lf 111059801817096) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 7453223278585886048278) (lf 12819226791) (lf 12819226791)) (lf 1728707) (lf 3473729)) (node (node (lf 10268893331) (lf 7674521149379438624776) (lf 10268893331) (lf 10268893331)) (node (lf 12819325099) (lf 8781587012478017601562) (lf 12819325099) (lf 12819325099)) (lf 123710025113761) (lf 14228553867)) (node (node (lf 12819112095) (lf 7010429357724455305228) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 7674755353052736733222) (lf 125908377182403) (lf 125908377182403)) (lf 132507192090799) (lf 125357210992668))) (node (node (node (lf 13221601413) (lf 1117024661466382394) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 7453232284685629177876) (lf 12416589961) (lf 12416589961)) (node (lf 6375989323) (lf 1071964470836396100) (lf 6375989323) (lf 6375989323)) (lf 3178773)) (node (node (lf 3288473613) (lf 108862389141536) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 855766398478565398) (lf 12148170915) (lf 12148170915)) (lf 16577519767) (lf 3277151)) (node (node (lf 48930482233365) (lf 828752500516749320) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356211743) (lf 7674701306558673305632) (lf 35738356211743) (lf 35738356211743)) (lf 15369543845) (lf 116561655423048)) (node (node (lf 87046200935750735069642768) (lf 6272613637970259607564) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56629748359235) (lf 882798991359115306) (lf 56629748359235) (lf 56629748359235)) (lf 202317723713584) (lf 1117019162968637484))) (node (node (node (lf 9740205138888510980100) (lf 136353670561864) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695816810634) (lf 936849887495585812) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 44535523156041) (lf 3211553)) (node (node (lf 1812111379) (lf 114362765934666) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 6272613645666841002010) (lf 34638307581975) (lf 34638307581975)) (lf 122610245001371) (lf 3359103)) (node (node (lf 828746454143238280) (lf 7453277314084833198088) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9371806279240076607646) (lf 7453250307880231714852) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1892553) (lf 136355549110384)) (node (node (lf 1335331) (lf 792710506137124876) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 7453367408067613327408) (lf 48933703852103) (lf 48933703852103)) (lf 17114783975) (lf 125357748813896)))) (node (node (node (node (lf 1335429) (lf 139654621200510) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 6272568606372032331796) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 107764488273988) (lf 120410282221763) (lf 120410282221763)) (lf 3162371)) (node (node (lf 81000833945388945089052676) (lf 1117015867520712794) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 999880487445659668) (lf 7449485359) (lf 7449485359)) (lf 123709085524113) (lf 3424567)) (node (node (lf 117110136283269) (lf 7305577260705321746440) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 101165405241370) (lf 12953526453) (lf 12953526453)) (lf 14967070879) (lf 14228185116)) (node (node (lf 1279039888305635340) (lf 909801897425715208) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 7305703377987562766374) (lf 13624713411) (lf 13624713411)) (lf 1071985919098699946) (lf 136354743910424))) (node (node (node (lf 4630585349) (lf 1117024661197946934) (lf 4630585349) (lf 4630585349)) (node (lf 12416508069) (lf 7305631310497920057364) (lf 12416508069) (lf 12416508069)) (node (lf 112713566560397) (lf 7674755366246876266558) (lf 112713566560397) (lf 112713566560397)) (lf 3260681)) (node (node (lf 1433739) (lf 104463000387596) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 747680007421476886) (lf 62126769446957) (lf 62126769446957)) (lf 117112149942421) (lf 3162439)) (node (node (lf 10671546515) (lf 828747002958528520) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 738678305724858400) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709957996704) (lf 139650057429118)) (node (node (lf 14966579355) (lf 666609716570521612) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 999890383050309670) (lf 117111478853765) (lf 117111478853765)) (lf 131407411994831) (lf 16644735004))) (node (node (node (lf 1105927) (lf 136353670496320) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 7231889370199221420052) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449862223) (lf 8781587038866296668234) (lf 7449862223) (lf 7449862223)) (lf 3227927)) (node (node (lf 3288604689) (lf 111061815083046) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 882787996242837526) (lf 12550824099) (lf 12550824099)) (lf 135254024700054) (lf 3490145)) (node (node (lf 84122774184073) (lf 828753600028393480) (lf 84122774184073) (lf 84122774184073)) (node (lf 96114251527134608856825886) (lf 7453367399271520305184) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15504007367) (lf 119860995612762)) (node (node (lf 123705863954585) (lf 720652912099065868) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217785703672605851654) (lf 909820589123387434) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16174948529) (lf 116560447832118))) (node (node (node (lf 110511187370117) (lf 125358554316876) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131685) (lf 7453340371076686266388) (lf 26941055131685) (lf 26941055131685)) (lf 53331750395977) (lf 3227941)) (node (node (lf 12013707411) (lf 5534653800828964536328) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 720660608680460314) (lf 101717107957911) (lf 101717107957911)) (lf 120410617757850) (lf 3473791)) (node (node (lf 32437673631771) (lf 891813890416492552) (lf 32437673631771) (lf 32437673631771)) (node (lf 175926223028256) (lf 792723700276658212) (lf 175926223028256) (lf 175926223028256)) (lf 2040049) (lf 1116987275788779544)) (node (node (lf 11208532131) (lf 936849886958714892) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 891809489148756016) (lf 44535120437257) (lf 44535120437257)) (lf 16577781943) (lf 136353133527116)))) (node (node (node (node (lf 1597575) (lf 954868686333149238) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 8781325800401094754324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043708269824413548682) (lf 936859785516154954) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3252619)) (node (node (lf 774698310208405636) (lf 1117024664016519264) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468967) (lf 7305604289999667413014) (lf 7449468967) (lf 7449468967)) (lf 8855378520966094717072) (lf 3473723)) (node (node (lf 7822230218758660702340) (lf 8191020976244990836744) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711688377) (lf 7305793443383040573466) (lf 16711688377) (lf 16711688377)) (lf 1843297) (lf 16644136988)) (node (node (lf 2080595991) (lf 8781587002582412951560) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 7453340380972290916390) (lf 14161600707) (lf 14161600707)) (lf 69826572574823) (lf 136350984929308))) (node (node (node (lf 2483200005) (lf 8633941019886220738618) (lf 2483200005) (lf 2483200005)) (node (lf 1450151) (lf 7231862348601457147924) (lf 1450151) (lf 1450151)) (node (lf 112713499443340) (lf 999903577189843006) (lf 112713499443340) (lf 112713499443340)) (lf 3244301)) (node (node (lf 1695879) (lf 104463537258516) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 7453277321781414592534) (lf 11879702701) (lf 11879702701)) (lf 117112082825364) (lf 3342663)) (node (node (lf 1253401) (lf 7453178234893030866952) (lf 1253401) (lf 1253401)) (node (lf 1581237) (lf 765699903489130528) (lf 1581237) (lf 1581237)) (lf 15369789635) (lf 136351656796214)) (node (node (lf 1318945) (lf 7453160222693544607756) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 909828291207708714) (lf 125908377182341) (lf 125908377182341)) (lf 140203773452463) (lf 136355548889116))) (node (node (node (lf 581639) (lf 1117015865775882304) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 7231916391796985692180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 1071971067906162768) (lf 16040730831) (lf 16040730831)) (lf 3162395)) (node (node (lf 14026940557) (lf 104465416306736) (lf 14026940557) (lf 14026940557)) (node (lf 12148170917) (lf 7674755344256643710998) (lf 12148170917) (lf 12148170917)) (lf 189122443157528) (lf 3309935)) (node (node (lf 101715094462601) (lf 747672310840082440) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117039) (lf 7674755349754201849888) (lf 140200686117039) (lf 140200686117039)) (lf 15503777959) (lf 16644735115)) (node (node (lf 123708011454617) (lf 7453232280287582666764) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893165251) (lf 882806693846089776) (lf 13893165251) (lf 13893165251)) (lf 2023603) (lf 116560716267578))) (node (node (node (lf 7379382255801213173892) (lf 136354744336460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 7305793440084505690132) (lf 97318390292645) (lf 97318390292645)) (lf 53331750363153) (lf 3260711)) (node (node (lf 14161240211) (lf 7231754255613330292744) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 7305658335394219212826) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 69825498701915) (lf 100064618266635)) (node (node (lf 85232590831888008332066826) (lf 7231979435594699227144) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575601) (lf 7453340379872779288612) (lf 12953575601) (lf 12953575601)) (lf 1925227) (lf 136351522684952)) (node (node (lf 11476983971) (lf 855760900920426508) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 8781560002974881234992) (lf 13490512069) (lf 13490512069)) (lf 69826438225983) (lf 16644735156))))))
set_option maxRecDepth 524288 in
private def p20654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x286c570815119d5187e06980a91a96114c56f8ad918e62b5401b806f07f22b821e6c29d00ba0f3449f8b0d160e2a84069808503ea06946908ca9196a2bd433e81430dce28ac3438d0104ea097a1d3c3a70c3e1b1c5cc8b9112ba2c0455a89df052a021419481a101e209e413086870dce195c02c8d598252354e0a58bb08d8f0bbc6a98aa08c3f0e9c36383a7010606841e68b991722257455a89df052a0ca402c80f104f2187c13043cd8342020c02e829d079a2eec55f832903ea03c4618c2630c3f187c34343cd853a017404183cd065207d413186870dce19f465443cd853a06846ac8ab8874f2e7c5f48b191786260c56689fd00ba0a4c04181f501a6067c078803104f2097c67286870d0a1a2c2a986e70dd61b4430e86350c8a1a3c320800f00de02a415d8099074e0f34616c473185a30c46398c368d8f2c0458689cb160e017414e808104f21b1a6adc66504c535664b180d3196a355e0a58bd69aab1474685c4ad09ed199668586649aa70684041805d053a0bbc55f892d157226fc069832903ea00c413c82630d0e1a1434586e70dd61b4431a86450d1e1904035806f01520aec15c80950132070c1f384430b9611cc2148aa715be039c24f4ac597360bbc562465f8dd2197a340c081019e09f401d80948c47003c31186809aa303b40a081269a9f00a41e44cf999f2098a202c0490809353602e82249a97036422480a89a9319240544d4788ba031a33cc679013135160f882229a870b0406342c38586031a35bc6b70c61350613a82b89a7f18c40394d3d800601aa69dc29919511b0637586c08847023c2114427811e109a69cc2ef19690026131800902f934de0188098847f08fc2ec4d3599e21a1a326c64d015134ce34386e70cae34c602c81470251349e05780b51a4d34be32180a8995b32b41124d2d8d021b4432d812c9a0b34143404d2380b2348a65bccb70d0d34ae67886909a5318c437486530251349e21c80a09a4b01640394d23806a01aa690c14701a20a4c65a42bd86e60af265ac05919ba1b4434082230012000c65a4cdd80b218e432d8cdc8d4f1b743534cbd801e02a465e861a9a3f1b443454d1d83720bfa68dc0f305f119e633c80a89a3319140544d1799e6073268ac059019602540368d1399e218fa688c0f1024d0976194825c9a1f0a941b54d0d810a0972376c6f30d371bb434d4d0b8dba1a22684c0951a0f1a2c682c6d10c81338e0ef85388c471b4431146c98dda1b22325c64b0151323e3418c8f05711b1e0fa8ce319511a661ba86c70d31340e1a9832c9a0303746664cff88be031a67ec0db0c4d328e05780b519450be603181b905f204f267dc167070203840f14cf9815232f43424cf78dd21a0a67ac6e70cf933ce3388cf18dce18d2675c05d19d5191e02d86468de31bc434c4cef86220d9a323c0a90c8e187e30f8657025933b63428cd90575322e0228c8a99d700cc035463d8dd618f2346c68d057533a606f8ce7809a027a672c08500ba07d466f8ce384be19ec667c6eb0d091afe02e8cde8d7b06640c780a9012e19e632186e90c75189e0448043013d189635f80a90c4e193230cc6790d02186431286310d7a333a670c6470151333e667806e8d731b9c35c4cdf83ea089266ec06b0002049a66dc095057218f466cc6eb0d1d335e0478459018d334e66980a899a333440544cd58dce195a669c6570dce191a668c6491912049a34ac6250d29333e00283d6999b02246514ccb8dd2194a65dc05b1975332602d803501a2051c652c06b015232943184cc78dba19921fec3fd078932c66588678998b067c0934cc3855e0c0a660c6e90cf132fe37586608d6f1ba435b4cbd8dd619121c1c38306d5061e0458186997703c465cc0a90c8e32de30f8657025119fe079813c8cb3196436e867e996b049c0358cb38ca632c637486308ca31bac3284cab811a32aa657c6250d0132b634080a90c4a192a655c2ab04dd062e045818a995307d4111418b81f6062a653c2b90d1b02a43468ca58dd2190a651c04b013d1b8e37b85cf0c5718ac37143698116062a1b3c36901820d9a101c3b10971080610082030bcd328603c81708d2f1a5c317c62f0d320cb264fc133060506560bd81948d8f18bc355462d8dae18b4358c6b106ed1a5e35583768c531bc436342f18c521a5c1784c9d8bce326e01380290a991bbe155826a8dc30ee421d44a38c02173437786f10dc1126e24d80b30945326600a80290785325e0fc828304d5325626584c302010b8e17180f7023131de1ce8c769927023c230839d084d32460aa80f30231323e374868c990b321426b4c8d80ce17d41f24c8b80c203840b0807e99131b7432c4c8787ca15762ab855d0bcd32160d885f10a3907f605c80bf005907ee0fd81fd0bcd134e2fa84d300ce11841f24c8381c206b40ad81e29903176c2f084d498ff02b40f6c0bb03d1079e0f680af03cd17a62f485fa98fb14bc22e84a098f70e1c63cc0e5059531de0478461083d136626c85dd09a531d626a84d30bea31ca10ec08f072e0872639c45b00ce0ff41ca83e498e306c4297845d0a39101603080e3080a01fa10ec43308b2107a10ac21d042a00b224bc1ff04d5121e2438497018d31be37886ee98db03fc0c24c6b895212ac01645d1856e1742634c3490655319e0ff82a90469319623c847d10f9) (ReplayFast.packedGroup 6 0x5645df46498a9200b2039c0f300c604f403982bd82a62f5a039c1bb17b2030c057837301a601cc0e9852317ad01ce06982950ce219cc37386dd0c6a1924349807300d6352c15e83e7006e2f542e58bcd0872127a348c0d3029a063468b8cea8b433514280c15d177d0f3e3138225185a0f3c3488357127e2bd42298a2b08eb0564589435783ea017409f8085052a018c0d08329071a098c34386850dce1bac33e86450cde1a3c352850102b230845a3897901a20dcc0e982bd19be02a41ab84750a46168425145018652068402e813f010a0a5448c8a3901a60dcc0e982bd0152337c1ab84750b4214042514691852a25745808b3901a6068419483730012293c0ac8b9a879f2ecc1e7893f15ea114c5158b130d0703cc330c04b0c870b9408c445386e6067406981f500ba021414a8089029a33ac31886350dd21b9c32186830ce21a44054825f03a60af413a827708ea2bec6748b28879f07d402e8085052a018c0d0832904c61a1c34286e70dd618d433e86450d1e0e3433080f3027a06ec1e780d30152337c2a9899506e62d8c6a5845316be2d6c6398b6116ae00dc1fc806e932b0a5415c827519450f3e0dd80f30096068414a89491332035c6a580a9132a114c4c784c70236349c25c438d852a02140fa832904c61a1437586450d0e1b9c33e86350c3a068402e80ef15ca06344a480d3006602a466f800f00de110c2a9838d079e0f9c1f28b5a8cc30a5404281f50652098c34286eb0d4a1a3c32286870dce19f40d0805d00c6246451c80d306e602a466f82bd06ae110c2a985cb0b4217f454985c901620304330813c9767021414a806312ba2c0459c80d303420ca41b98009149e03cc09e80af03762ecc6ad86eb0d0a168a6adc0590c8a19bc35280a906ae14040e98153176100260a6818d00120732616c085052a189c1128c2d03ea351409f815d02aa3564373868704c60ca45894d598c6a25e45368d5381a633aa6a2c1ad00c6350609e80151a6534fe1258afa9a7b07d402e80850d0e1a1437386eb0c3a18d433e8645001e01bc66f80a9079e0f9c2a9844307ca2c8a699c0dd0112027c696c34103c530b6313822512ba2c046168d2982ba2e6a616c1ad01ba018c09e8d29035a30b2694c01501a6037433081f316d6344606e8d0981120a2c04f4661802a0ca404282950112098c34286eb013e1a3c6a046278c4e19825a6c08301d603cc0be819114c1198612a8be08c4f089433086270d8f09545df4627852a02140fa86c70c4e2d344e58af504f2339e12f86850dd61a3c5bf4b4d83ea0a545a689f5168e33760678279031e32da61bcc3719b309e44fa4ccd81d603cc5728ccd031e06344da4ccd93aa064451c4b4d83ea2d3413c8277049227625a6c15f052a021419482630d0a1bac34786870dce19dc5bf89d5019e32dc0c88b4d008a28e265bc0850652098c34586d10c822b94000809496ff0a545bf4b4d93aa064451c80f302320b9c59a803b0415189e5a681f5010a0a54194826301b6189c13a8255186f1a14375868f052a2d1c5bfc0d706e60ae2363c1f5010a0a5403180e1035a056c09e80eb01e61b1c5bf89cb019e30c613c825f0d0a1bac34782b9185b0dc40f14b7f83ea0a545728c83070a27d40c88a6c969b09545894ae5810a06841948d5b02f9198614a8b9116020ca45728b3906e6035c1948295169a2e6a004c0850ce619bc36e86eb0d1219840044b4d810a09245b581f304ee323c1314b1999b21a12572c08500c606b40ad813d01e6293c36389df019e09e401c819115c7342413046c781c2320c1a08626844b08943638acd84aa3022363c6c7161a2e645dd8abf0106068419480f100ba0a740fa82ef1861100e14a8b9116022ad44ef808503420ca402d80f1019e09e413086850d161bac36886450d1e199c054817d031e064459c8a4f01c2058464582b906e2078c0d88bb31a96114c5d78403174d1b1e14a83a70d8e2c1c55c81a105de2efc078805d1a5a01741248d4516dd1b1e14a86c715420bbc0fa808500ba32a433e86e70d0e097c13b8ac595f6092458946c783ea021414a832904c61a1c373867d00ba0a5465482551589187e0d0805d05de34421d3c255173508961d38225173e2fa458c8bc313062b3430f814b1871187e078819f01a607d4041829300ba2b6453b861f0d8e2d3230fc0dd199a09d430f465381e2067c31886e90ca634c256cc0f1033e1b86069805d1a5233aa363c6c719ca097c2a986870d0a1b9c37586350c8a1a3c035807301520aec01b83d118591b1e0a380d300ba022413a827716fe013404f80df186e04a461c865307f61ba469f4657805600a410f86e10241187e65b825e844b0e9c1128b99172225745808ab50652068407883cd158a187c59c8d33010a0a5413181f304962daa30fc059052a03742d186870dce195c6ac45a3810a0224131826103e609d46738b6a879b354c0d080d300b20ca414a8d110ca61ba43188059010a3374368868b1a7a098a112c3a70112017414e83cd158a0bbc5508abf125a2ae404181a101a60ca40fa82630d0e1a1437386eb0c6a19f4322868f0d4a089405485530886187c57186c7154e0dcc15e83570572172c2d185fd04ea09dc5728aaf0b920134058809e8d8f034c06e81b10d8e0dc40f1813f02c633ac50d46c781a60a7415c82751a02)) (q (ReplayFast.packedGroup 6 0xe661cd83990bcd0d560b18474860b0e0406e81af03c50b8e2f8850d0c190af603580a98c6201ce6658128801301cc00480a9161a2eec5f481f505360ca41768354825b0a4c067803b04fa1bba054c8db001207d414980a900e60bb409689cb04f2097c3438cf50d0904b60fa8293060a098c12f832904f227f2054c00900e60bb41d3812d001201cc17680a9160e2f0c4b18403167a0dcc36d868b157229644ca82bd05c5114e1258b6e85c70bb436d8ab90526114c11181f105c5114e17686db1572034c65786391a460b8e1718b6e8807034c14984030a020a4c069840305da18740d6847514b20a4c1118caf0c720f4c2294475809634ca229c0d300d600bc69944039786068417682fd157232d409f814314b2198416a82e78bf20c1a054c009025a01cc05488e903ea0a4c17686850cf6333c131825f065209dc49f8af515f6114c36d8a2b154211d4171c0f3009a0b8c08c82e7079b17e417f40a983ea0a4c17683cd13061a1433d8caf199e18e412f82751a0229dc0548d52879b0bb406e81f505261a1433d8ccf04c6097c194827504ee2bec026809e825b002403982ed025a0e9e5f48b0d17760a6c19481f506ab098c182c68719ea088a17ec2fd0bbe0c12096c6c700120a4c03982ed03ea1a1433d8ccf04c6097c13b8acd06522b12004c07305da2c045cf8b9117320ca414d81a10012277c33f8279019e09843438689199e347c6788cd50d4e1a3c320869106e20dcc59c8b9b02c60d544ae80310db204b455a81ad03c6039c5d782bb08f201ba096c0f102590d56641840280132c045cf81a117220a6c1948b9900e60bb404483a712ba034c1e68ab500c627b459c837306aa00243528a4f199e012c079826304c207bc0f98275005a2dac2d180a701be195c1738b9a93db2c041e68ab51a522c041e68ab5035a068419480dd0536078c2d183710d121a9c1aa4009833200220c0c2910301195e00c86568ddf020466d4679810219e2375c05d19591af606686bc8dd3019c643461980be1862373c19b1991134e26984d484bb021412e46e58102345236fc19b1aa11b760cd8d308db7066c69046d9810234da36bc29919c901be02c806e80d70164035407180b201c2036c05900d905f6041817c8447017411140998102026212fc08504bd05fe041817e87af017c1eb409581020252208c08708210f5602f83d487b3017c1ec422780ba089a096c05b025904a602d81288257016c095412780b6049a207c087081d025e040809684c702141314261810a098233bc6e70ced1ad63748d2e8c2f1ba430b46b38d6a1aca351c6b50d451b4e36c86d68cd71b6433546d18dca1b6a354c6a90da51b1635486c48d9f1b4436f46758dba1b3a339c6dd0ce5186e375861a8c431bac33a400f8c42003a30dc61b001d185e30b800e871b034402c838c8d230ca40d0829b06a91a2e02c819901a60534019818d07191a1602e8d3a8d0703c402d8cc48b4306642d0467d835e33ea333c5eb0bf5191604686ee85c701441714635811a325a313c0e718f9107e047841e814f022405340a38112028a210c08f084110960478424846b019411a4273811a09ca135c08d04d509b6046826c84df02341374497811a125a138c08d04e10f9603383e4827b018c09e407f80c201fa050c0890141027e044809e814b0224052446f811631b20c2c08b0309060e04581828313022c0c4435782b2346a1a7c06518cd08961598cfe80e701cc4744181991e097a054c151187101ce11280630c4e01cc1a78b0d12de2e645dd89ed0106068402c829d065207d406582630d0a1a2c37586d10c8a19bc33380a9169a2f841ab8b41031e16840c08a6102b204f40dd869117f90d5e03181ad02ba04f21a7c295069e0d5c58089cb160e2bd4040827903ea339a1abc1a10cfa01741ab896313ca2cf4069803106e6063c15e838d9a2e01aa1abc05d0342020c14a8063065207d41c68357199a098c09e86870d0a1a2c05780c30dce1bac36886350c8a1a3c3208ae301a602a461b8b1308de2b94000806b0d062d6a237c0d300ba020c5ab8b5b006209e40c7806f1a6e0aec1f3842908de172c24f8b5e96b727540a98a0c96af0174691806b005e00c408c82e713b12c4e51c89b504f22dfa571c29512923374481468384f232da33ec083052a2e444ae8b3913be0ca4069818f006209e4571434f869e236a30ec1f116de092c5df43d382a22f5a1a7c3cf035a0a54031808507a628ac580893f139600cc02e81f501a609e412f86870d0a1a2c37386eb0da218d433e868f0c82354c65482b9012a04fc082834f027a00a469e43d3810a0f3c0d6829500c60684194867f03ea098c34386e707a604f409f815d1ab10f4e14a8085065207d413186850dd6191434386e70cfa18d430e805d034200a40758ae50d06034c0548cdf0886154c58981910066003c03783d307ce0f945014b138aa6110c4da8031001e01bc1e983e707ca2a1a341c9190322240a33fc08513be293c13c80ef03220984332817c879f06b403181550cfd01ce1128073161a2e645dd808303420ca414e81f504c61a2c368866717c20f3c5a085a114c205642d0868314c11a4627e81cf02a62fea2d0c08301de06340be43cf80c606b40ae8d4080e7189c11283cf160e2e444b18083034201742d08b3d06e61a4452c8073132b) (q (ReplayFast.packedGroup 6 0x150c2ca4203894a080a112c5ad018d06e60dc806304490606176868482ff18f4337410787320f1a051c53d0b29000600088e4809b33cc0e7400998b6115c62c400191c2000400488d70526028c06b804d160e272c0fa827904be1a1c678810714560d5c5508255127e00c40a3806a820f035c0c98039020d013602688db052607d445c803102fd0136026825512c501360268181057a052412a8996809b01340c082bd84aa240c496803906ae2462026c1f50526017412a80f10332020c06b890304f2063c12f8665064e01320c0c1f5052605fc12a890282ff035c0c7810784f211d2051c8d70526000400480a3160e272c57a81f504f2033c0d7825f0d0e347c67886410cfa24fc018806b00de1b64345813f08f229040738b2881470004004818113ca09544b180a31aae2ae41ab83d314b1028e12a89630062033c03586330c7a028c55c835714b2064404a827d08a5028e018807180d618c466586a48003002412a800117322c345dd896f00e22d040bf810717f205fc06881990106028c03586330ca20af455f835714c203bc0c68108857b03c415e40a381be0a640fa805d005e00dc5f78439014609d412f86d70d0e333c2a98cf11a3231cc69283d117e505fe0a6814714c20d5c55f410781a20664044817f157e06e41ab8a61006603440cc808305320e3403583710c62041c058826282ff03c415e803504962dd2038cb0d177605fc1828abf14c2050c01980708153322400740718106067c1aa80f1088602a403844438892013c221444981ba028421c844397f60fe45f74355870203740d7808917f2041e06a829900ba01ac31882630d6a02f4224400184aa00240008b91160e258c069810714b20d5c55c819f01e20c1459e8453028e02a46914305835e0d52083cb0701de00cc1828b3d031a05346a986330ca2041a182cb0701de05fc55c819f02861b820bfc38101ba06bc0ae81e2809b1a1c0bf8cd505da1a0a000c8c908e6037c02688d700120c1446883570002054c0a38ae080030d5c025819901be168c0008275014610e447485a301ae18741258b828003035c06f81f500ba0a44042825f0d161a1c66785cb19e2335468c806b1a4a110c000803707ce127c21c86dd15a90136026844a88e7232427e80dd0ca6235c00484730609187601b861c88e706640648472915f00ac1e2465383022bd227ec8ef027e235c0fa805d04aa002402680d70ca624fc59484fd1456012c1ab8aa10336073446a465391de013446b8009060a04fc45783570ca522be09f88ae809b04fc46b8255030224fc57a85a302c62bec4f6804d039923be46b82550012112c477893f09fa28ac1ab8aa1028e168c69f44fd83ea0a440a68d530b4618c457d8cf7009a13f2477c44b11ae0024182819901ae11ce0fa805d11a20d5c329814715be11cc474c24b155d11ce148808504ee00d412f868b0d0e333c6788d1908e601ba329c24b0b46035c5c48aaf0ca634941fd8b8a91ab0a44042825f0d161a1c6678cf11a3211cc69248d1915e05340a98a90915f092c46a444b801206044c18af48893112422581bd17f9112e221844b018e0acc5ff464f86de0ce41b644fd84be073613a809e82ff06643438689199e335466386731a3205fc0e781cd09fa0dc44cc83670c16266c22a8129131e132c496407380e6193a31dc8e906c9087e2ca853d0a96087a182c255115d0606468830513be235c00481810162039c06981f50522265431d8c1f13ea09e4018825f0d161a1c68f8cf10c8201bc23c86d88c7727640d780d303ea0a441c0835704c618ec31889bf04f200c436c868b00de11e447749d983ea0a4453b89f504f2276467b825e94ef06bc0fa82910702098c4ec89b502a228324ecc6310c76034c13c80310db20254345806f032211e4547499581a607d414889d9035e034c148838104c618c40358d250062282c1fd8a0c84c707d46608cf70446098c176832706c9060618289df01a6235c0fa8291001206044ca813f02c627664fa850184f200c42804995835e07d4520899513ea0d5c4dfc9bf029628324cac1f5035e29042d189d9049627d20c0c30513be235c0c0813f132a04fc0ae89ed04f226d456c89be93db07d414886d704be154c3438cf113d906064ef8305030129060698291010a30c20c0c009035e235c4c181e301a607d40428180932b07d414889f514da09e46a98d3504bd0c161828b47060a00244ef8995148228e41ab8aa702962d82520c15116c1265618289df168e168c1258b348ccb05f43328262860b277c46b8009060a265447241fb83f6087a4fec4690cff0e541f24305860a19fc4fe49ed81a6354c69289ed15220fec1f98a8f18e62a1a4fec5a316f6168c0b1815d14822b6455743058cfe0c124f6c0d31aa601ac01b8a80860b0c145bd85a381a60a4413b85a2930706bc4c148d593da09dc46a49ed81a607d414885a304be29043438cf11aa5277e457825511c9265606e81af027e260e1c081e292bb0d9c1b285f111d30acc30646ef8be21832363c1b90d4f03cc09e46a5833e1a46078812883030dc466c81808d170a44676825e8cff0134688467b8c160acc1b646618a9e0f1a32bccf100d50e360cc818d00660e3230ec0f100d618c466586dc8b4707cc01a850184be34d40354475812a341c12f440399aa04a21d3c6b306ed) (ReplayFast.packedGroup 6 0x2d925cfc06700c2268c2aa89928cf702ec033806315ce31441778555187619ec62f4b658bd62e4433380bf017602b4033806500c601840f5857b04a2092c2b6857709421d6c4ce8ae7176a31445c68b651802051c3a382930dfa1c2c1e886e68eb72e7c5cd875a973f2e6c3834b89817e02ec0338063171214725cdc06700c62e6625284d68eb71d6c26e874e97230c7c3334b89895a135a4a1c94300c601844be8149124d250e03089429707006c008811a83cb02ec05681e496ff0d443028b7b86ea1d4635986fa8e8f1d4438281cb0e8d1b9601b83ed0dc926ee2b983c687ab02fc05689ba800b18dc35d83f107aa001403646198c3235325bac27316df0cf41364b6b83e20a7c6a64b6388d20f92367c397083d1b0e2f9860e89db0a5c0678ce086d313b41b445a78822169c36786c2917f037404f4513895e0e942f342278532089a209c4130a251b462988ae3090d1586073853285f7143417184fd13b22d1445f8531079e0bec25284d1097231cc2b085e68d971b443654495803e004429c8495091e0f1259cc4a5166b17e42f343138bda0c4c2fd4aef8bf21352566c1af15992a6e20d843e944717e42684a13802a353a4e8c35106ed231602780a684bf023c046825e8e2b032c0188678862f1c5418b87448e2b0c5c4e8808f011a2314394825b0e261d8438a817b0e3d274618b875e8b9b11e42e649cf872632f24ddc5d309410c5e18b8666917f129428685f109a91cf62448538862f0c7c18b469d8e7a1bd4194808901161a7437a48b7811e0224247843c8e93096c39ec08d14461cf40c7819114611cf65118089011a26ac0c689ce8e27023c04584a709ed0c5e18b87348d3b1d241778a131536064c4dd4321816a008409e88b7063a2ce438980b5116e199c38f873f016e0c841b784f90d3a1d82190c021016a04f419086670e3e022404589d116220f3c59a432186421cf438f48b78e26008405a813d016e0d9445b873d06461c7a45bc6670e3e022404588b7118e1d7c39a8191022a22fa39ec15d02b21bd2389cb39004202d409e87130e7a270e19186668e9302240458aed1442064c4e1473d8e7e0d243a64713967202d4010813d169a1cf4389817b011e02343a483410e521c5412d88c58ed6028c3b44715811a022c462469f8da21a7a389c7130e3e0d2438a87498642199a39ec7610e7a0d2433383210e91288e044808d0116271457781931445299e12d8aee946b14ec2f344f9811e022c256851509f1289e047808d08912746044808b14cd1bd6044808b0dea289a34ec1250d3926be53d819113fd1bd64d78a3503222742178c2f10de9289e5138af08d3b05ec19682f10d392d6e250843c96af2c6c5a8818f13fd2d36047808b1a152d1e018806d1a261b625a2c50d0a652cf64fc818f16952ce659c8b3d0e89289e5138193138d26be0c6818f135d2d060c889d6967b008405a832302792ce6333874494cf2c444f8819114cd2cd64f8818f16892c765388b17032227e258cc133094a12e426a84d708ce168a102c205040e179a325c0850522192a30bc05d03e2185a2d1c3950b452c4e043844f0d692c3606780d711f5082e0f8820a866b06d419a8182960f06bc0634b0181ca06c406341f983f209aa57dc3db00592b8e0318ae295eb296c2c08a9895cb050c0a88ac095c7019c26c4adf88d2183256cc293052e29420bec19f01e205f256ac6570c7d2b466898094959b023415580c6958b034c0354abf8722186c3194ab98d5a0dda331c05b1971100e0cf84030cc605f255ac05500592abe2868366954f15142fb85e6954b0e441c78bf295430a4415c8b191a190f2e23083ca953b066c669812a951f0cd432246f984b616745e446d38da61be2091c0f503050476091801502392a1e25384b887970e741f243c1878200641e54a778bc6154252cc4a70975290620d88b89457129c25f49ed84320baa4efc5f9060112f625284bc892b125429c49d9894a12ea4eac2cd05d5272e1dc8550937f17e40998300933714f42c749998bf204cc26a499585560daa4c7c5410a7e00b24c1c4ad09e525be2d980c692c70acc2e246f18de219a20cbc1c7032d18562f886149293021c22886b48d6f022406e80c687af013c05041a98352067c1eb41a983522a740d38b1c835306940d081a915490c16073830487af068c0d08ad080df0f5c35b806e927f06c40738d46925b150c2c748ef91d22fdc1fc8bec91d30fb41f98bf091cb23944a480cb13a9239606880cd1205238602180a091b7006c0c245138a2612b427848d7836603ec0c1446f89da11ba46ac5f10c1d17562ea82ca82ff02540bf81ce91a306cc464c1590279049e0d282ef024d1406069829903ea140245cc4ad0a0e13c2370c0f50daf06ac0c1468b818a127a324c54b0c911a162b085630bcd1a0e06081e2870f0e1c07281e28cfb1434298439f87420e7c2f34665810a0a6c1948cf88cb30bbc30f86590445194e17780ed0d0a1964093465187320f0a320c45b07c9110e17784428c3b129425c45ad8b6218322a9c1f11a4632c411140018aa600022d1c3ff07c9154e12888e489fb17c4286861088eb056408c4473837604f2229c5bb0c19112e144809e889316ac2c9444380ba1b7c32d8caf0d090f4e3438cd50c3d0d56065803100d50c1629781e8857b0ca40d0817c84bf)))) (q (q (ReplayFast.packedGroup 6 0x25fa3a3c31f07ce13b4172848f0d771aec386c3b90d7b169c5d9857c8d77006c00881208d73019c0328bab175e2ea2347cb8707f62e1218fc31f00ce018448b868f15120fec545468f80c2019c18f8917151a0f9c2768a8b07f229fc0308067122e018c50c8a8b029614bc0b58a37003e00444ec850707861d6c21c8a290d1e26ca276c501023e1d9218fc31f07e60fb428083e70d721aec05f80ad00ca12841ea84ed14e629242aa856b0ec51aee1f983f115291ae61f3831f07da0fcc1f88a9713b2141c54a806100c6007c008852f1506287451d816b0786051c21c875b136e28b4347c18f0e010c7e0308911123e1a3c08f891d07de0fac35c891b063e2452347c50100c2247c03089110d760fbc1f5891b122a1ae43b2831f80c20f9c02b801f0022141c4ec868f043a0c7c1e189091232242c21484390eb6021c22688f50d7a241a35dc06112391ae60308065121a0a4c128890e8d1f14bc48e83ef12351406030851f0a021a3c386891c800f1aec35c8c8919c2001c094470d8a3e1c32393c33f02311a3e28f811f017e02ec03380630eba13643a3851d0d1e2962386c501023e1c34347806112fa252c0f2816312951af601d86bc8e3b17842ed84d68e1b047c00d80110e3a046419f870c8e3b018c03081bf02e2047c18e870d8e3a071c3a5420f83e200d4068814700d618cc310820e8d7f0a7469c467b84a23002330cd4d05da19ea280c5010cc2047c17287328d1f13743ae870f022a1cca2d3c5f51735140628085a68d1b27643ae45a780ce2302280c66100de0fcc1f383ed152a13b605f80ad093a10a425085d70b960f5403284ed149a2a1452f84550a02169c5408435067226c40408c7f0d1a09f41258a3e8b4f01945268555053e115405f80ad093a10a425085cb017a00741c985a70afe16045b78a568a0301945268a850aaa0a7c22a84290b9602f400e850115020e4c2d3857f0b0209cc52b450180ca29342eb8a5f01a62a1414f84290b9602f400e843513620204347826b14ae09e435f8d050db113b621485d70b9610cc21c870d0e4e2a4438680bd003a021c226868f04d613b40f2813f14c626dc57a850114b51a3e05d80ad00ae006c13a8341030607a43468a33135a29945128031053e1af2346c06300ae034c149868d05761a3c31e86d9134e066c4d24727817602b4032806300ae006c5238a15149e26a40698ad9089a00c43938275068219e40c181e9033e066c576472780ca294452780bd003a09ac2c98a4504f21604393470d817602b4032806300ae0cf419c81e909da28bc5238a15149e26a4068819b15b2021c22680310cf21af413c8a2106662912276c06300ae13b450f8a65147a2a4c4dc80d30526051c0cd8087089a00c465244ed80c6018402b84550e1a239451c8a1b14c226d40a3819b010200c4276470d8aaa0a7c22a80bd00c6015c00e80870726169c2bf858104da285c4d58a53146200c40658147033613b60358cf109d9198603783e7017e02f4056806700ca00743308a6f14d62924250849d07da172c2148a6908660f545368a73089a0e4c14f85550b4e15fc2c08b7514a91986330806f07ce02fc05e80bb015a019c032801d0e1a309c5ce8c1b18460fb4250849d07aa305c2e58429185210cc22a829f0aaa30841c983050b4e0ce42bf858104e62f02386c06700de0f9c08f80bf017602b41f983f9183230743ae8c11093a10cc3a383051aaa0ce4370466180c6198426e8ac9028e2d2a330c11f00c601840b8870e863f007c008866080df019c030831f00de25dc1fd8c1a8e0b1c14579819113a51c160c9818d13911b9e2b883c480df1db41fd806f027e0794386447f828e2872037c76d07ee0fec18f847f07ce019c00f801100de11c438286e7078e3112382c0bf00ce018c03084a50e0a05ac52c8c848dcf1b9c1fb83fb00ce3112373c3fb0a9e019c032806300c22b745d58a8b02d62e1c0768d230c62332c0938c35070231fa238c11f0e1d01be3b683f707f60c7c238847f07ce047c037870e82570bbc14e8a9c80df019c00f801102c631145ae812b00de0f1a095c06300ce2b740cd8065175600742a78b87006a348c0f886310c66332c31086dd0256083400380f105de09d43738b27186a0a645478bd280df019c0328bab00c62b7405e80bb0e8e2e6c2fc806f063a0db461a476d863e047c03380610eda1374293875d0e1e251c0b189d88edb0c7c03080671325189631283d8863f11f418f811f0ed90c7e1f483f107de018418f898a91b7067c65d475b8176236a18fc01f00220f9c18f8571078d07ae05e80bb03d50c7e1f883ef08e211fc030870512fa0c7c3a3c5f117350c7e032806112be018c49880bf017a02ec00d8011171214742fc8a5905ca046409f8163129601bc4c281eb86fa0db2037c05705de0a7437f8a9c801b003447d8191126900360c9818d11f1000e006800300dd047e4e1875b16ca047c333831f03d51c16033806113420fc462a41eb817602b40f5857b00ce018400f80110aee15cc382870d13260fa44c58bb3078d1c36033806307e22b740a38b5c8e0b1c2423e870c823f15ec4e1875b017602b40318061003600443828667063e0c6c0f587471552252c0a185eb14762e6c08f475b938615ec2f5875a976717ac5cd4baf80ce019403083ef07f6256a5b2c6670646) (ReplayFast.packedGroup 6 0xa4c69c89fa866302f405d833106c90cce0848073000e0534081806700c6018460c816900de1c22026c007032600f414b819b00e6053406880330176019c032801b009a01bc5d4818306660cc45e88c33053234e2026c19b01a2013214bc00700ce018c56d89bd00de0a5a01ec0bb015a006c008803d013d0a5e0c98718821302ec0338063003604240cd8199033a2a7c3218aca82130a5c1f380bf015a194c24e842900e6001c0a680d10066019c031806b0c6218cc665863d0212195c4de4297817e02b41f38653094212740398007029a03440198011087210d403586310c721a5468482968caf03b436e42978bae172c068803300ce019402b85d30cae1b645d38bad052e252236cc0d1015a004414981cd0575195e0338bf3010e019c0328063172e2af45f68b7301da2a9430b465380e6001c0a680d10066194c32b86708ca7147c0398007029a034405d806700ca018c00d81cf03261b644ee8705137a060c198833313f6194c4f146d9815a00440508439086a02b4008809f031a053406880330176019c032806300ae006c142828b067a060c5918af9160a2c7c57f8a9f0722348c07686bd0c6501ce039800680df149403741098326042235ec08503ea186a084c0cd012d01ce03380611326018403381030176006c35e8073030a24f2039c06100ce018c495814502061af40398901015a004404f810913b21d5c0bd833d0e8104264ec871680e701840338063125603b43ad893d033e01cc08446bd80ce018c52c84d90a0e1aee08f875c821300e40c881088c9b02ec00d86438662060a305c5e1097d01360a3804d00d5140613e809889db140c354865c88df1934354850287b3167c1bec3510c050cbe1f983eb12e9001e003831f89f62b8a131c06707b207ae0f583f307e2308a0f5cc1b00170fec60c4007863e13b4003800b07e20fcc0f5826304a2308a131c3f3017a02b4031806100360044131825102e2175c10787270595083e00d8011068604620f5c00700160fcc1f8831f09da07ac2808c2283d70c7c276800700160fcc1f680bd0176019403182630a66083c5ac8c1715ae2e9447480d1028e066c36d82931a720bb461781eb06fa0d943058331065e313c5908bcf08aa155404181f50dd5083e18f84ed000e002c1f9820f04c714bc2378c26841f1cac276848f041e0f9c00f80110d7a0f1a107c31f00c6018400d801107722e0c0b882e50241002e18f84ed000e019c005820f07f6140460c420f80ce140460d400b80c6019c0058add09da0c7c00386430a5e2d740328bab1836092c1078b86801713b418f80070c8614bc1f3806700c601841fc8263182205c45c1800b091e1c3224ac6e7093d098e00383f909da0c7c321852f0d761b64390849504c514262fc8b1884c7034c2e9848f0a5e02fc05e80bb00ce0194031801f16aa2b4c5d18c49028e1b6c17782930e060bb46158a0103d60d940188509065e01ac20f8bcb0c6231042c082628e43019c0328063092a2d545698ba30db60bbc1be8c2a8db3175c03388ef092b15c424a46bb800e0fe4276831f0c8614bc03386bb16aa1b6412888ee8db3019c0318ad300ca2e8c36d82ed05de30ac1be80bd01760d9403382e5067a0cbc3918721179609e450046bb815a0f9c05f849f07ce0c7c17286ba8cb3034c033806516d2277401a827d15aa1b6212cc25918d1190e0338c1d08de14ca312c1a51a71001e276831f000e0f64280c53908df058c00d80110c850f66033806112ee25f41f7897a800f13b4571806300c214bc00381711286199c387400789da0c7c57185010cb2001a01ec33d0305001e31283e700ce0184003800b0e0624041f588fe800f189405683e7017e127c033806500c2007c008800712b60fac3738958800f189405683e7017e127c3958006801702b439240078a5e019c03085d70ba6001c172800b130e15544c6400b80ce01841f5803d12d9001e297806700c2175c2e982e5000e25ac1f5896c800f0244040806700c6018402b8293161a00f44c38929128a26340a4819b08aa198c003800b07b100f60308091161a019c03183eb007a24ac4a38149033611bc0bf827d0496254a237c0bb00ce018400d8011031e048449e846f0971189605683e7017e127c297806700ca018c0308057132624c44af894b03361c0c4828081019a1cac4c5838f0bae174c4b88b9f13460a4c22a86248e5702b41f38725817e127c00f80110dcd1c0e056801101411966276831f15c614bc05e80bb00ce0194031806100ae006c00884290e8e092c32c89931262257c4a589551316066c020825112e20a4c06b82e50e06241421a8723132e046413a8341067a021c2268311194e0d941b989848e070a4c0f8827d0e051c8e0568011013d1c0e33c809907a218fc67a8d4c8cb30c7c2768ae30e8e092c297806700c60184381892b128e0524030806704a225b4032895b0526254c0f882e50cb20184033825112da02b4008809f120209f4390465985ca0194033806112b6018c49580bd0176006c0088341067a048c08c893d062219641b289808e0714bc05e80bb00ca018c030801b00220fac4ac8929128a25440f8814904a225ac14982e50e060d0419e8123023224ec188865906ca25fa381c0ad00c20044381827d013e23fa381c0610e06143418e831103d61cac392872306a2)) (q (ReplayFast.packedGroup 6 0x6dc07f420d8552125a105c56b0af20f92001c555000507de15680c683db288c1e741eb8bca0c0a0f2c0df0149000e0018618839b07d411341a78a2a260a0c9c051024106464d78b1a80af015c5a08af680d700c403540ff81fe0da20bec1f1053a088a06dc0db11c105a602280f302ae046a0a2c4a709e5049e0db8122823f179c1cc81098a8e00b205fc55916c501ae0658ad100d502b62a484190b1d02560198ac480e703cc17b88c8807b07dc11a401d8b8203142e1400d809e027a003c0bf015a019403183e7000e00f400e800d00e60fcc01983ed07e22adc56b8ae7041609444e08ac10196025424e83d508522bac2aa824b156214046828b6a812b018c032800d007a001c00e807307e62adc1f88ae707da2b5c1288ac1041627040658033063e2ba42978aa90496064c04a8ab080e7018c030810312620fbc1f5892f1252082c47b807315c6018c0308931020614bc0b58921029e064c38040998c7e19dc106409789de061200fc19b012d00466868d1f0c950036008803d001a0fc41f9801f000e007418f8c5d0a7219ec0328bb5028603b40698d53052618c46658cc10496049c5c68c3b0aa607c41c08660803f001c00681430206018c030801f02d627643834057832606344e6401f85320046006800702860074081806300c2047c387816b017602b41c281e8801b00f402b83eb07de01840068989000e040c1f38099003e00444ec89ba8133040c346400d800e015c081800d053201ce4ec86ba801b0514081806700c601840b584d908e2141c039820b0eb60184006870080e7040c25e870680af001c01e810300c60184039805702d602641e8870b0b4e1c1a04cc07300c2001c081806300ae05ac37e894b003a066c032806112be03b412889710526025e06b866280af01cc00e803d000e018404c899d07d2111c4c58169021205f402b81a5012d015e076806100ae33440408087120a265c21b8702821302ec176801d000e03b403980610132267401e8447021202f4032895f05de26141b6867d01760184003801d01da01cc01e8099133a111c08480ad03d105a6032806112be0a4c0b4417d80c203640b4c25112e10426032806112be015c1c4838112e2261414980d905de069466886fd061e1bfa04cc01d070a02b414c81ec812f26140cf864d128101ce003801d00c205044a5838500c2001c09f8141129602ec05681e2803b001c030801d00e6050c0a2897c80e700f40318061124e0fcc564401d84c60184039803d003a0cbc4be401d800e01840318073124e03b40328957007a082c47e80390e5610a42198979089a0e4c00e8655024e025c4b9819f0c9a24da00ec08100ca01844ab80bd00ae0074360863d0c361af420881f112c215fc4a7826d04ea09fc04c80cf12cd025e0398061000e018c094892680e701cc06980cb007a0fc41f6809717c62f7c10589e8812f01cc065803d07da0fcc1f380bf015a025c2eb849f13f210e460b409780e6032c01e83f1015a004422589f680e7001c019806b04c601cc0848061000e040c0318096821318c46658633000e00cc01e83f302060f9c032806300c2015c0b486fd02fa2d2c5648b9d034e1b7c0cd80ed184211341c9810882fb001c0318631199600f41f88b49158e066c094c0ed0251042630d82210d6901ce01e83ed07e6305a026c339030500f6039800700c6019c026803d00c2040c0f5809782de0a640f2404d80e6001c1f380bf015a019c031801f00220944084817d15ca2fdc1fd8bf5092a019c10589eb019600cc214804d0c6601aa026c0cb00ce018c55e8065172e00cc00d863d012e0264125819116e62c2c13d804d1772154c19a82ef17cd05f6084803d000e01cc0198067015a004415d814302fa082c35c8d530c661884125868f03e2073410641a7803e0044219821d14b20f0a0bec2bb028600cc1f3806702fa1ae46a986330c42092c34781a7140a0fec50341a783e209f4106417d817e02b400f8011092a10cc21480ed0286034c0198067017601ac3188633199618f412586590526049c0be89fb034e0e04182417d80ce007404b80990322140413a827902fa2be45478b6c834f019c02b8a091406069c58942bb81a600cc03383e700c62b741fd815115b601ac31986390c7a1a5410589bd057610a404c827d04962ab215dc06300ce01945598293017e02b400f8011093e0f142e5854f057609f4556420b815a004421c80a0812b09f404a863f0cee082a04ac27d012905f60338063155a2df40768126821301cc0338007007a05f40844327856e0dea14cc52f15c505f61c2817c852f0a4c312417d84a2019c032806311de0a5c56e8bab028603b46a986311996049c61a8c7f0a5e193462a817d164d0a5e033806500c605441fc8ad3174603b46a98631199631fc033806315a601945d18127185614bc3268c47163e05f60d18128821304241fd83f91885042662283f718a101be0d286be807b00f403388ce809b019c00d8293053a0a645f38335177100f6084853902120ccc01e8073000e05340688033017a02ec033806500c6015c03586311996197c0268ba915b62c9436f818d02fa0e3430f82ed064e0dc41b28c32809b01cc003814d00de1c2418c8730807b01cc003814d01a2019c032803d052e066c0268a0513ba01bc384825113d61b6c176831d0662) (q (ReplayFast.packedGroup 6 0x15e02b827e923f0ee43a046938d26089a27ac3b50c3902e605c80b5011e022c27a491b846e0a3248cc35d09f905e622689ce82ef05dc0bc8cbc8767187c1d98740922f02dc05a831706c92456047808d0b2924460c781ce8c170ee430589ca921f00a425987ed89ee1fb4278490d811a023c05146ef8a2a1bba248c34d09220dda21cc22f0af90f5e21c83d6921708d412b41a5834a04a201bc0d5006d24260eb89078a1e14ca480c25104a605ba47fc5190b591b4628586d08b07102c2c148fd89ee049c27848af802e22ba47dc0d31a4523e602580a691eb0ee425c46dd8dba00b2477c5f10a36184241fc4ad0745207e02c805b00be24aa3c3c05901a60a446a44581903e348a149c4a50bf204cc26b41c9865211442c08293107e07243c348e9894a276425c805308e92396252899891c3276402984b888ab0d4c19543318a860cc2001c45500051d4600e85c508d6184234ccc6906921a62349c75113a115862b0853084ff26dc516818f1475026601d827d013209fa339c6730d25236e46d8153028e2b0246dc8e112491d4e46d81530ea523860a4897091b725540a4892291a3009c08c48cf804a0f12464c20504d523061028644903f34ac15c481d84021afa23ac0f308e91fd6018806c8fe302bc061849e8c031164300478b802a1e2a3f6c1b703051e4e0428083138909de0f9827715411e2e01483c48a4b00ac01482db0731148e29185248edb106c27b4765826605c21d2c5e109e613dc1d286328ec7118c20f475d8bca177c26a462f8942105421f458d8962135a0cbc1970692157e317866880ab01540a642f185e21812007c3910082003a1c1c1af07050aa62af85a284df023415480c6840f09bc13582070b1d0a662c68298886b037c22c84350142006420f475b8a7a16423abc5ab0b211d4e0a38ab08e9f2e741778c0c8c47089c3a883768bdb1a6c19643158bd61cca0bec1f10c4605f2002c447000909fe067827e825717b418a405d80ba04aa2eac2a70ba900de1fb803700d91d2e04188da8bdf014c64c811a808b011403f45bf8bde16fc307474780a60f0a2d8c5b112dd1afe4a08b1b16061afc55145cb869a172a3a0c089011e10fa398c08b011e13da395c3cb0c8210ea393c1390e4b135c37684d4860f04e41814301860208dc18346dd8d961b72391c13313321c862f289de8e33178c2ed83008e2f0c0c180822d06d51c3e18886b48e1b13ec299470b837a0daa375c6eb10d518e62fc86388b53141c4c143318b52164213dc5f506610536047814c84f309e45de89ef04f62dda13cc27904ee09f44f3427993b609e45b84709869a0cb2383c6cb0e051c161a487da85430a841374703895a2cd227acd5509e91c0615082a70b211bfe150826a893b02bc24e447f97ba27c413e8b7881f706cc07d813c829b0e5c0164143828628ec23f891c8287050c498814d1551050e0a0814312950e8e1d1841e8dfb2c3c1b98af68ddb119c1f246df8dbe1f42375c851069220e21bbc34d06ed1b9e1668b348d7b18cc27b401f810e114400f468d8d1a1af2370c0b1015e0daa36fc8ab04b6214236ec5f906611b6e2ca85af04d51b6616782d100591b2e16986ca8177019405e80ba8d970b5401646bd90820d4c412464b8f22192c44446bb8bf212c416a85e68d7317e464f46b582660bf2358c97d00d627e234acc0d17ca0dcc5a5468f90760d4c40f468d86a20d3440e467b81ee03e42f34677835e0daa05dc06301760dac17e46658fea11dc3f844a38b3a128a330c4d708e61342248c7510c05108e2488483018d0e2621183888b07160c36584e68cbf17d42f381098a8a042232cc3ab097d1596108821700590f8e1f185648caf12bc55346538a321832008c2910021193615b8b7a8ba30adc5bf4315862a17ea240c2b70ba2190c1ba438189020e02325c4dd10dd190e31586ae893b030c24e463f895e10da211c463084518e625785e68c67118c2104631998e003a173c13305cd189600b802b07850da620583688c430f3c63a461f8112023c05580b916b5186e2a082130aa1186623d847d0fd9149e25284368a47148c61e852716a5148e2918521169d14965a88c3b0a4a30fa16cc2d705b200b21c4cc9308460e2426d4403880610fa300c3970841173e16b85410bcd172e5bd86028b870adc2e7411f805a0b5c08f4529838e14a22e0c5f70a8e179a2d3c0530789161e2fa85e68ab3012c22045558cd61ac2164c5a50c0103b62fb8302803f03b400f42c385920b0a2a9c1df0a6514062fa8a3489d3119406344bd874a153224bc17513050cbe22c832e892b0e742308420874f0e9c37d448d85661762238c5d30c19112e2198459097212a4253842683db07b426c44378be2179a208c1c703861e4a201c42708b21102182c3050f5d0f5618682fc87a31b842994007800e1d4a1c6c4270713030c09e4385836a0daa1c0c48d018d0dee257802c86e304cc26c436d874a109a1b4c5870d9613a219ac513084d0cce01682d9066312c42f3432f88ca176218fc4890a610c3e2cf8602860b07143c542fb800e1d3a139c1ff055209ca15dc1ab03d10a76376860285330ab42e3417f819a05fa149c1a10cc9001606a800484ff00ec280426d81e2100a12ec29b04b9025e0db809684c717c417d422786a21812111c0fb11a108860d8830481ff) (ReplayFast.packedGroup 6 0x3244580836b165a032407581bb032a2a8c5878b1b0cd20a541a586290c8e1114273431587a201341a1833d068206ac29984f5035a06bc477875d19021fac40387e302f6200458d8b3906290f461a187a30bd6199c348811d094a12e40d987f511d20f42348c9d90f4113d62b081e30a65125e2ab85a288eb129463a84b887eb184433e80e716890f4626a895707fe046423380f70dd10bde0df870c8357158429981ab1a59013619e804d0b52235c28388b9095a135429884d90bea250a039c3d113b101361a0833d068601cc17b85f9009a125a18ac7050fc501360d3881710161a340d3836709c2238c3d187e90fb20c940e38813009a233217bc2f700e60cf41a181a7102d0bde256847509e6342c0398341067a069c1a184970fd21b4c348880b062a0bdc3d187d909f6204a18ac77f09ba1fcc27a880e85ef0fd42658a59095a12e402983970e621b2c3838517034e0c5440d854b04060bdc38b46d3895a13cc27d8073067a0d0c3f0834d0c0a202c36987a2892f01cc24ac3430ffd11d619e8475024e01cc1a18a590ffd11d6256833d10450f764ca828c865b0d2419640fd869a0d243d54073867a03f40d3807281fb17ac25685a90a0e208a039c33d068603f403983410fbe01cc3d087e510021fec1a681c706ee1ab4355869b18de181424b870880e717ac256861d13b2199c23a87f511fa01cc23083dd0b4503f619e80fc8827005416d40fd8ada03f21fcc4ad0f2503f62bd841307f217ac25683e509ae235c3b685eb09ae199c18985730646198407e8c9c85ef17e431984950a260bdc26b47938f2613c20d3c4ad0a2a069c2f8882391ae135224bc4fb092d09ce4ca827305f9206e25689d9062a0a4c47e815507950fee1fd89248feb17ac33388e909ad0fd652c84ad0bf20a4c26b80f307e90c56256873113b20fdc18a8b9a8f2712b44c188d709a51e1e1a7823505621d6a377c5df09ad11d627a84ad0bd618744ec8667077e0ebc47e84750ace134c37684d685e70bcc1b346d78b52141c36b85348d3f206c4114691862a2e221e8c5a90a0e0f422e0c5ab0ddd148628c8ade87ef0434089802c85df06641fb40e781ce0bba234c0f312e9105e18e869e87f3105c4874085810a1e1a1ebc06112f10e0e15283828533119414c426f80ca09ba15dc5f111fd0206040879283671294470418b8366062a0b0c0df07ad055616985c0809b01344ec81631819013627d84a502aa13542f5804d12a22294407404d89f6226c4ec8161021a058c27d84a502aa04fc15d804d097213ec25284d518ea17ac6058521112d07de2c7859508d207da026c1d5009a051215dc4fb094a13542fa84d907f20514543883d05750fe64b084fb09b2259c63b81a9162225cc5618c0913e21a4422780cb0cba322435486370a061fd429083f9181631d4602483d8166168a0aac4a502aa12ea0c2c4a509e2061230ac4730c290fde066891085470a8c58043f5823204740298a8683d717740f543eb87ea20f41f983ef07d626221fac3f711520fe41fa89909153310c1fd898687ef0fdc62243fd872a0ff2452c11513b11b4e36985289027071c349480d902615cc40642ef88be0bba44dc8e50c0f2764252860709710fde1fb8c508f83226c0bd87c09147228c45285a51151228e2ce859f114522ae45388ad0b3622aa4d2c5f509ad1b8e20d88fd096a046c029804b153518862ca858f055a1722303c5310c4214ca2afc4d701e61982268c269041106ee0bd81c30692157c0ca413d8b3e181a039c4a513b212e402983c500520e6c1ca84d109ae06ec0ac813d00e62ce2303c6e30c0d26760a38149120926665778a2302722bea4acc46312b1264e00b802702351a0e0588682931b014c083498181ba02924bfc04f020d25e60708acc8c7718ec308497582b20d5c477813c84ef035c1b9832904ed18c604181f30c620af24b7c459083d131e23083cb098e132c2f38543126d05e6043817887a72fdc2658c0283eb07d41e9825c92db06bc0f480b106c90f5605580b503d10dee07c837a847b08f41ea469f83b632822c2c50b0a6e116c26c432b8b0a1a7c195496b96be2ca40c78a0a92cf03d40d5818492c3037402580a08b5f16ac46a40ad805609ac13882ad01590eee2d5860e844b16bc112430b877612fa088c2cd061604441754051859a0c2c4df404780a2011c0b7495f859a0c2c35c495b888210f44acc397084d255e0148019023113a60478065056213a21fbc83d07ee264a4a9c5430a7a15f24a8c4a511e9115612d8454929f10ec21f894981be027a4a3c5e30bb60bfa177c2b3160d05f6177817c928b00742e484650b29250e20083ca927b14f42a8493b8a9e095a49bc4f3084d24d630685db0b1d08f611e838a90c7021414d8ce0909b0e6455a40d981b20a7c1f880028c0310cc30045ad818e16c42d6845d0bb120f641e898b07e2312a41ec3e907da2672419c68d104720cc43183491099206e40d882306a620f240dc351069a206a375c68d0dd524be36589de925704ec57749299912003a493c655199e0972492c0cb168d248e025812090b306d40804849872e0f1a0ebc1d70a6502e628e80b9018d01160718044905720ac424834910b124860c7817e8e87071c0ca4587894a161a34cc2b70d3109fe12d808f01120234045809313ca2714205817b0e85))))) (q (q (q (ReplayFast.packedGroup 6 0x1a409f804d067a0d0408180ef006605ac031813309960c841b38039031a034401886710cde33c465f806d0b4201044ff8c3502c20fb4617404181fa01043d9403981062d745a881a113ae016421a828505160a240b080df018e0a3c5b08b3f166e2d0c5ac8391089a07cc0698cbc806306640c680d1039d003e017852f002204fc28f803900ba003c64486a50061017628f80110a5e00bc01c80ef0a1a020c09f804d067a0d04338866f0cda335465f86a500ba0634035813302be0d9c4828985050a0af44b2406b9262270421a828b02c22b845588ad7072200fc30b8241156d003e28f80110a5e00bc01c813f001e00c602e8199031a073c06b803102be27041448ac080bb252c0af8aa8801f1a240778103005e14bc286850f0106004409f851f009a0cf41a0805b024a067c0b5805d00d610d4145828902c20c44120836702fa09b40648b61166e003c5ac40c9839e074406b80fd17d501ae0ba833d068209d44eb8057039e035c4f7828113ce097468789fe80bb067c0818175027e147c02e89d700ae073c06b89ef05020a1c4f381f313b50176081812502d6067c09f851f067a0d0421a828505160a240b0831104820d9c0be805d166e03945bb405d83e607c45c94039827e013403586a519aa3224338803900ba05944828285051625940f9895480bb22c4142828b14b607cc5214039807201ac0cf80f100b6020c09f80c902ca28ec02e80e581ae073a064c905086a0a2c0b0899712aa003c4c5405d810605d402b8435051605845488a43001e2a0a01cc03102ca22c41448a62806324141448970805f14bc00f8011027e147c13a802f00ba063c0cc82ef02fe19c401c803119aa1a94035c06b02b20594498406b943a057c48e405d8a5e147c0488175027e01743528aa902be05644a5805700d501760488175027e1954064863d02ca093c124805716861a0459b402f827e00bc02e40dd8bf2330c497402f868604fc13a812f1696063c0cc817f005e00e40908a70803f004409f804d06860cf41a0827513b2226c30e81270a5e058400f88e902ae2c5c5a589f9031e1ac200fc61d043a226c29789d9024e098c28f801f02ca2c5c30e851f13b2226c131852f043a007c0b2816113f227640b2889b0a5e04fc28f805d95921a9466a867105de2d2a020c3530f4d007e0b084a5027e007c02089a505260d9c02e80c90d4a24c4554818f00d5032666a8c890ce218dc177835512950176064881f13ae2704506890513fe281c35280d1089a3354037886313c20d3c4f34041894a019c2648c73072a03740b8810d027e0bcc02e83f704020814020405d8046023416d82f5008301044e089ff13ce07d44f04041819201044988aa900622482020c6a519aa19c41778b51167e07d459d401f82e20584093810d094a04fc5518af7165627340cd80cd003e1324639839500ce0374179804100460b6c17a86be808304fc40e83f6803f021c09f8293164e0d9c2268b1b00ba090c5814011868600440d989d9023203d4465801113b20d0c0d9811901ee03cc107861d094a0c542fe83d1009a0cf41a08275003e1a0c02085310a1e142c1b580dd0b461fd45cc85f9064a1a3460640dd894a161c2ab89a4819306840cf8ace808331c423a401f93b206cc08c80f701e603ac010861d094a14cc29c850f043a10140b0801f099231cc33d86850a760ff42148423051e01045548b611296275c02d819f088a1c52020c083031e06644e08a0d142224144ce845101a2198a00fc61d0a7205844ec81b3023203cc25287f5173217e41928b3c80230c542fe83d1009a0d0c19e8275023a06ac287850b030e007c03184cb01ba28b4545808300be032429c8057147610d4142828b051205840cc8a9114b6290c5318a83089a0e4c14881f30082035c0bb80108193017c19e8187145a018c1a082750d0614bc6968c830d6e0dac54a80c901ca24740c888b1088e298c01881a1052a072433c83291521037619e8187068604742fe83410fbe1fe40bd8b2701ba1a0c35b834b06d6064206ec05f067a0d0c3ef87f902f61cbc0c3811d0a72015c21a828505160a2406f80c7051e2bdc5958b0f16122bf406b803f03e61dec0e0810502f1007e19e804d0356143c0c38343023a0c542fe83d1068203741b386e106d60a9417681e3051e0acc29c8057086a05043ef84e7003d050651d8a2d143a298c54c8a910106066407880d708a2191a06ec33d009a06ac28781870a160d0c08e83150bfa0f441a081410a7234b406e819106971f7c1a687e4865310a421886cf15050726216834a82830cf40268187068604741a08c7100ae022421a828505160a240b080df0e5a031c14784430562164c0a08a3b145a29ec50e8a9914862a4452d805b03e607220a0c01f031a2d4459f83290fbd007e57b8aa316562c3c5998141003d110e2ff817d15ee2a8c58d8b0908862c0a0bec083031a03bc5548b5116c22cdc5ac8b3b00b60e4401f817c8bff28ec5168a7b04ef290c52d827714c506ae1a0833d062a06ac1a1804d07a214cc27a81af037e18a45988b1b0bfe1f7c24887e48c531f7c273c17b0ff11116226845116ba2d9c3428c728697111433c431587a201341a1833d06820c5427d850f0a1a142c0c387eb100e1cec3c087e30e721cdc0e1817b10022bdc0d989d90d0614bc69681190206) (ReplayFast.packedGroup 6 0xcf41a0800f008e01dc02186ed04660bf41c183dc803f0dac12286b4803704cc2fc81b313b218745cd829302c60e54007836b05521ad2007c0b70d960372004c341067a058c05d834300120e0c1b58995055e1ae416a892303260a32004c16302660d0c38c86b50d7609bc09089230326004c151828c800b00440008539037e14c428584fb0cfa0cf40268909030e04fc1a183410012003c333816302ba059c4ec801f003613ec01780310fb60d2458d8c3b159e261435280d50066322431b800500da00dc61a83e7185e130c2d183950ace1ba41e38017082500c61a683770d5631bc302402f945a29ec020834d069205ec417401f830e20ec3f587d506a62c6c61d8a7b130a00cc06a835300e20bc2007c909001214e40df853109f619f40c3800f0fba006e3e986930fc5003e0df800f00360d2458d86230f81006e00787db069a1ea4416817b1635003e412800f02c6276442b400f962e3034020835302f6216a000c33d009a0044484818700022c5c0088311067a01340088909030e00040078289139a0a1c57e803b027e147c1a0827500122c6c00d8af7033a05fc066805702b2059411d86be80370004008833d009a24240c3800f05022c2458d829b051202044e680e9027e0d04110816302ba059c5718b31145a2a8c26c8c81035225040d2805b00ba032c66a801b1655003e19e804d002224240c38001001e0c4458b400f80220cf40268909030e0004587813f0a3e0d040048b1b052a2c5c00786fd03ba08840b1815d02ce2b8c59884d9190206a45168aa312820174094805b01a62cac66a80870037113c670400f84ea0a5409f800f15ee058c0ae8167145a2a8c4a0809519660692007c19d00610026557895c800300440078533000200240ae8be50022003c299800902ba056c09983cf02ea04fc1448275163a1ac2004c0010022003c0eb8ae30ac2007c09f851f009a0d0c26c8c8100ba002415f84d908b62b8c063801300420484480400998062fec0178ac08003004400781d715c614cc2b08175003e04fc28f804d067a0d0400d80390eba1364640803508b6017462c8ae1159a068c3528bd70cb6197465786a912ba0bb431c803f06d60abc1598bb10002002462d81cd0b4a141201fc2e3080202fa01cc133064206e41718366806b2b8c09f84d908b62b3401c803f15d2068c22780350cea021402c403f827e2b8c26c845b159a00e41488c81081216540268275033e1a9432a865d1912333c3548035007e017c04289a102ce309a02fc451081a318c13080e702f61c6a01fc03f08a2318c3ac80e6807f1a9432a86c11912067c148874b010a033c4d08a0f01b605842148c4d0722103a01ccbdb157600be0d18060803700440078533027e147c026834104ea006c21a8285051600bc0d08039007e018c02f8bdb00c22aea031cb8f15620186271844f09da1a9202fc13f03e609743438cf119aa23ec35280599262059c564403f97ae2e2c57081f3124e1a9201cc15d02b6308414a81a112fa01640698c270106138c227846e805f30fc61c8bc70346138c22785030d9a19d466a80850d4a26146418ace8037004400781d715c614cc2b0813f0a3e013400d8c3f034600bc56784d919021a9402e865d18721aa401ac4e3089e140a017c15d1819006e27e8011001e075c299856102ea04fc026833d0682006c067802f0e4600d401c8ac9079e309c58e84e300821eb201cc2950e96113c6134035802200bc007853302ea04fc026827500720f3c0ad8c21043a00d44be8c17163a1b9460d40358022003c5718175009a133c01a85e3074231dc18f84c6806b075c2b080348073004400781d715c6158402684d9190200d602e8c20805f033c14a81a10022003c0eb8ae30a66158409f851f009a05740b384d91902116c01a8039005e00fc02eccd7073a31dc649831f04ca16442dc8640807f2b844cb806f176100e657489a1052e2eda01ac2b504de246a017c08309c6113c237874b00b224c200dc295027e283c4fc816302ba059c45889c1120a1a940698c890e9618dc22784571aa6283450884e913c1003e017800f13f2004400f852f001e2d2c0cc850b0a1a143c27d813f0a3e01341a1833d068209d40448435050a0a2c144816101be006c0308043018e0a3c01a892302da04cc1b386950062298c1e98beb177a2ddc5f880ef007e063402f838f0c6100d61478199027e00a4075812f02da03dc06e83670d2a00c4560805b00c500c606b82b90ce6074a00dc17102e604bc491400f805e14bc285850d0a1e020c00f8011027e147c0268343001e0164018801b13ae28ec21a828505160a24491816116c22cfc59b8b4301d62d640f98035157e23ea00dc51f0022143c286850b0a5e00bc0078031027e0664068803900362704352865b19aa322465786710c6e074c02e89ef050e348c4ed405d867a0d0447d837313b627fc141823706ce279c0c089e0803714bc008800f00d21434017851f0a1e142c018803902d6016400f813f009a0d0c19e834104ea022421a828505160a24491816101be006c07580c7051e018c02e8cef00b2020c5678c39178e2e0461786a5072207cc01a80a880c7020c5de8b7717f62fc456081f312521a9202ec0d103320dcc0e985810ce22ac466a86a480730cf41a0813302b20d9c4588a7b050a0a2c14482768063)) (q (ReplayFast.packedGroup 6 0x15040bb419f82aa14d201dc4a50075067629e86ba833717e4393401b8a7e006a0ccc493090a031a0cbcc9b0cf505062f983630281065664d86ba83270514231818c8323081c2c9418d894e23f20c4c0af016614720bbc11702ed060621d897f087905fe0d983c50c3905f6068807d018d05e607a8188825f14340974177821e00b2088c2170221047e257811e82eb150c2c3416f891e14e20b6c4d909a60f841e5416b8b6e16e40634167840a09c20b2c1c70177024c45940838b560eec04180ba82c71d44307416190e617a418d87ee82bf129408f415d819e12ea097c12f0c19056e058868a82ab02cc06181e2829f1464063414d829a053c216842b13e5053e609843113e905364fb8c1f085e30520a0c5110c2103be16380ee80fb078429c4007800e01f2036c00700d904be00383f480ef001c03b4087800e021a018c007006104a600383f6801f001c0074125800e0b0a090c00706f504260038108823f001c32f4105800e266207fc007044903f60038cd681ef001c4264055800e0152078c007131d02e600380b881df001c6a140eb800e0532074c0070db1039e003842281cb001c1c040e1800e159206fc00705b10376003811e81af001c49f40d3800e0852063c007018d03460038486805b001c01640cf800e31aa066c2470bb1032e2a4863e809f013c45f40838556081c04188c08177112405d8756810717741d1808308a503262a185b50b2d02fe003864880df001c10885650a9201ba05ec3270c86170a05dc5490ec502a6316852c81430eac25c409d8bca1bba04bc4e1083d02562f284be800f02543b3857b000e2ecc17d40958aea15cc00340918e9e2b22044c58f0b2a0ab446440878b9e0cca042c36311dd020e27584630745020605a833b06d501f663584be80ef18e436e40718052025a037c5e700db12d4259802c80d714e40d8853080d3030c20f40678456095a032c14b16cd018e1068cab05fd006e00d8c8080c303a4250405f914622aa02dc3a7061d016607f81270975003621e800d0875013603c8256808f23d42f089ca80030cf41a1804700020164026805a80b315cc3fe404d825617ac252861d0fea0134292805880bb05ec196405b894a276430e87f5009a255c02cc3ff0dd901362f584a500b100060268343067a1e8c40287e102f6016c02f804706862044026800106821fa419e87e10f46202c0e3880502f6016c030881500c6203439a87330daa1bcc29582c908da205c2f882bb00ba0d1c30788ef0b3216c42c187f7013a256a02ec34306820cf4026800100b6018440a804710221fa43f087a31016071c402817b00c6203437982c9102e0aec2f886d50a5611b429486ad0e6a1ccc13a8379056a17642cc85b30b061fdc02e895b012202740cb85ad06c61f6202ec05d11de079c0f486b701c2061c09f89c707f624e2031c80b00c617b435686d50de60de429582b508da17642cc85ab0c06205a031c347069a16bc40b40618f461fa440581c700c21b54295847d08f61fcc3fb82030ffd01863f087a3100a05ec02fc6c909c9016e1a18341000213ec0268805101613fc40b85f10c220d1c3d187e9038e2ae41a1833d0fc21e8c0bd85ec808f0d0c2b6833d0fc2011c026880502f60d043f480011016071c02d869680bb2bc45a981b7030d016e3f0880502f61fa440581c70e6a1ccc1a38349069a1f6440b88ef030e1ffc01881e71185016633388e909a900c625281550061011e1a1856d0f4500fe25284b9052600fc472404380fa1d9201fc3950dd900c625289d905260fdc1ca84b8803f15540ca40058026233a000c343000200e401f800500860d0419e801f002200040268343102e20143d1817b1a061a84351866b0df600c417b822680870cf400083430fc101062858532807f0d0c00f80010fb100e60818038802317c401f4001803e0d0c19e83410bd6000400887db007f14343088b45006f06bc31d40118002199c002804d06860d0401f8323002214343c087a5100e06ec0818036807f00041a1833d007e14343f1403f86820042000c341000213ec0084001803e199c2f583430002129430e860711d2135c285856d0b45000619e801f068217f41b380050002147c1a1803f06a2089c34986f30d36010468182f102921a9432e86c509bd0106333869306a20c8c12a811d0082053c3bc40419226054c3bc403f803e0d0c3eb403b8a1e24aa01cc9d90ffd00de4ec8800806b0dac152848c803f007c01a8509003e00d4149861d072a276408685f91736098c0d984a5067a24241a08155005a02dc1b5822f0e1d00d600f812b092900ce37a871e806320140ca87a2803f0d0c18987ff0bf212940d989d90c3a046407986bb1732007c26a4011802214c2017c5e30bc204e4080401b8dda1c72002c3430682001400d87e8803f142c24b401b8c3a12942f586670fea23a41ff839509aa1bb42b387e6802317ac333801b09b21d74008401b8a6605740d684f480230e7c200856d0c8100262dc892c800b0d0c1a087e480030d0419e80111212000433e8005001204cc2fc806500ce02f426b836b0bca0b9a004c3110022242400085310a7219f428581dd000a0d0419e801b001204cc2fc816f003e00bc26b8721055e07aa017c0b702660cf41a0802f00320e741ca83a103ee10ec13980a1057e0934146402f8266) (q (ReplayFast.packedGroup 6 0x5dc039c2cb00e60982030c033067e0cec1b3806100660b6c2be4109872e180436b838d0381025608a8c8b05d901d604a82ea806715a4019856d111d00ce01989d88013150c00481f90b2900ce19f856d0211002e33383430016086403a833b042209c419f83670dd6089c00582110066187c10b82e902b9047e425825b0f9901d6005807504320bba019c00b043204b41748211042e0b7c1778343067609c419f83670ada21cc375825d0066001c1e2878b023d04b61a1800b0432126c10b821105d20cfc19d836700ea0264096869f03e904b606784be81330f143c580eb0a920b6203ac2df042e084412f400b80ea187c00582eb0bc6081c00582eb00ea187c0df80990bbe17ec2be40998ada15a44474091851e0a1c2c887010519002e11b82e100ea0d0c19d833f0562002c2b985eb1386263411d8993012215342f381ab095a0742048c12d04761cac4c986e301220262096ccfd008a110204cc2ad031209da048c61f0bc20484143804b01620a02005c237067e0cec1b3800b00c3007402f86eb11d9002e158823705c201d430f833f06760d9c1a182bd0a7a24f41de83ad0dd60244085802d04f60824133800b0f96059c1b382cb04ae188463d829300c2106c28e852310e1002e03a861f05620cec1a18237025a0af449e83bd075a0cfc3758091021600b429e827b08520d9c04c87cb0016059e67e816680170b2c12b8061001502660f78b81052e33f412989ff01322faa14bc2a30596018412b427b869e09ea048c53d06ce079c325899302360a1c3c380f30e02024414b42bd846e15f2158c23700ea0684177427b84f6091c1588248850318bc2204237867e15b42b48109111d05d63258c0c82130b840ba810883eb07d4446416784a611fa053c0bf0502023412340758cce0cfc19d83670686029c17585e50bbe01d40b386eb046e15a443984bb04bb0af444a42458ad224f43c382b5050e012409ec70104ad01d619d8343014e0bac2f185df0bca0b44167813d025a0a1c38086610afa1e1c15a807504ad04f605382eb0bca15a425d888e814f0cfc19d8367014e1bac09e8237803a017c476413d867e15a4447810985c20d0c19d8587022e043c2a381090a8a07f405b82e6814f0cec1a182f3014e15f429e893d00a60f0c312839705b104b61e5829f07420f7c31040a785e60bc424d833f06760d9c1a18115022e043c0f380a70afa14f449e890d075e05dc09e807f04a609140578123025a302c12e8c65046d04f61b382cb04c20fe427d847303621e343cd879d0eee1e6415b813c859703140598249059607fc12b42f385c215a40ba888e85e30cec19f86ea85df199c2be428f85920a9c14782b104ad0bb6022853885cf171c04683670ed61ca43a287710ede1bac37c42219126088442340d994ba29e44898a4b14ea036453e42db843224f2136c549015b02b413642d98c42031414342c9816202cc2e44281803a02fc2c580b705010a6e2a4829a854f0a9c16542c390561a3c1a683511031089e46c8227111507d60fa88ea857f017c453886506fa20d215ec49b18ca2f1411388928573319412e42b5927a03ac044403387aa00ca0d8c1b11819074e3418c7904ae15bc11a41af83ce06ba0e2c1c50386217a048c0910d2a074c5a841af835e23320c4c2ad0a3a0624062828e855b0304057828e819f178448a80ce854b1e540e3878c825b1a545c089ff17422fac5ab812c83770074375805f181d05360a681bb0f690a8e61d898507e230d20ddc843104e21ec0dd8854853f0f945b183cb018a064214dc6db0b1d0a5e34a80910f050a5601482848527030405782ca85230304057826b0662164411a85d504ad0a3e165890a851b083412b428b8be216ec329428981d210da143c26b04910a1620e87ec8507245403b42818a92091c0fe85c884db10642ca417f8c3a0e640bf425f84be09b213dc61f017d09d613a81a10af909de35384da84eb08642be4273871200a4212426f85c6117c0dc426d8a8609ec08f802c84cb0f2c5b1899a84c31b3c310425d90ea21b423d8870849f156c12b424d927a03ac0514249928a1642123c5910b26023c05f424180a606aa11ec053078d08ee01480190235002e005897b07de25da005c3f3001508de44f84dd0f3508ce1dc849a844f211412d87c8844b1edc3c88889038a234a110c25b0f95087623b888081a7129c069839709ed086e48f860b1396043408980f0842b086453b820f863227b2103c2d1059e15441d683bd0059081609285d881a7129c35e8144808f247c02388f50772034c26041f78a76161a0fac87708f6221a0f9c3af01d107c664d8436832f065c08d414f8a36053a0ebcb75066d06864e5891f0342182a0d7c1d708220c1442e401b8a76006a097c5f1025d00ee01d81ae83d717c429041e9861a08f20eec4ad11f9000e14f800283af1ebc3b981cb0f71074e3d381c510410746025840282bf045c0af4193831a108406181230325073e2f38399096e1d1a0e6c5e5095612a407082ea810302dc04041c9859a17dc184822f060604e432b80e08383324c4ac84da837f179432c82cf02ee0c2c0744037806e1842069c10f0952034a0dcc4fd12c60b8a0d8cac3029625ca0d7c50f0c0d06b609489d8835719ec08d41a9805a03c431c41a586c216cc36141a38436084c01641a18a7e) (ReplayFast.packedGroup 6 0x1fe16682190612275416d85750a7a073c2f980530ae2243419f85ef02ce0ebc0bb8261016601fc16541bf8146149a0d8c0530a7a24343128c9902420ad20d2c5f105d617940d3808905161b3a092c6090ec6163a04dc02d01c208ac0d840358bf20b3419f802d04560bfc01a830280cf17e416681a5057602140d38195066a031c0928199087a10ec67e809b075600b40708066830317e416681a5057602140d383350af206040cc801302b906ee085818880e7045c08780728363175c12b4035827600d20d7c5f90af205fa0c4c5f9059a0cfc0888051026602043858077024200b41d084da82eb1c0c25e81dc80db0204036815082df08e40aac21704220b3419f85f905060c0c17f85490272020407040eb878a1e2c075829a820f0b3419f805112be04cc0aa822d021612c4080833b070901262fc82cd067627544c980d901aa01242e989930bf2041c047858900ee09042ac4049845a16442c9823f0926122c07e804902d304ec38e4107887a10ec0258579020d036616683031a3a03620b3c9d5021e045c05f82cd06760cfc253829502ee08ac104826702a20f320aec025011e02ac3a0800d09160f1a056c0bf015a00b20aac111059a0cfc028895f010208ac05f807681ab083432286ff01aa0bf20a8c3850e1613ca026c04d018d04f62a68b38825b043c08b82cd025a2ce2084c4a50976043c08b82cd067e0cec59c84b9025a0e6c2a6822b021215f4203825681b30b3417f833f13aa0cec68780d882130a4c1508d0f128e0822082c5f306c208b417f40f98042005407c8139033604144ef800f0e1503de108806d050a038206cc30301ab05a412b4073817a153401685e7096e1d02003c1cd000e179c64d8072819f080c2be40bd8756144c4a74095817e2ce2048c46b0c41020e19d81a7000500ce2d585f10b82020c3064003800615c4019407b8396070c3dd4061838a016c0e587ba80b71e340e287b08007001418c831b067e00cc001805b0f3621a4456833b109e15a402f80950921016e19f80050636000c19d831900c20d0c375807b012202f418786fb0d660dd415b805a8123219c048859d053902f641a82bf0f9e0d4432640618ad200ca001c033067e001418d83190676000c3cd8869106e22b44278061012b070c3df406186ee124435685990d3609643ad4003867e0cec1b380330aea15a416d853d00c2001412a824304a20c6c375809510d6000c1a187d0812b0cfc002831b067600cc2ba85690432094418c809480070adc2408375172a25a45f386af01aa0fc431580030b85025604a86eb06ce0d0c02d82b711bd016e3e7879f0b3e016a04ac6eb10a621942cf830f0dee18ac2e688550342215a02dc05b0f0a02543e2405b86a20f6402d86f7038618ac2e18776812b070c05e409190ce20943e38455108101ee3e88851115a21ac41c86df0d3101ae1d4817680c30f2c4fe858e80ab2764447404f854a1dd2019c0050636002e44782e513b1001600289c30066002c2b8888e80930f2c14f802b053500ce4528005801615e4005857700f6002c2b8800500d60d0c019848f009e33f402488490879013e00580610ae20014019848f116e0cfc19d834300aa01ec035816f0d060554027843d072e0f1c00b8015042e08d417582570bca177c2f1812505220422019c33f067600cc03dc06113b100160058579000901ce07b82ea800b0184035800b0ae20f0400281cd097501ae00585710aee223c2608061801615e4005857700c2002c2b8807b00d60254005857100d60cec19f86eb06ce00ec353807280f708ec11e406b867e0cec1b3818880c3002c2bc800b0aee018430e823b001615c402a833f06760d9c439806b1916011429a86ed0586302c60283e9180d01ae19f833b0016018430e8367058615c4035807383621e5a035c0f3079e11cc29940618c3a002c19f833b0af215dc01940558ad6002a019c6eb06ce05d2005c00b006622942ba803d8af6223a019c00b067e0cec1b3857b00c206ec0398061067e002c0ae813d00f615ec1a1833b0aea00cc1748211042e0b7c02a8a130912059c164853100d61a7c1b3873d14821a0c1c38187192a00f406c8797181a05444b9405580aa04b416c4033801615d40398061067e057409e807b068600cc029823b13260f240e9873c80e7018419f800b0af60cec1b381bb02ba002c1db807305d2084406784ba80e7057400583b70762018419f813d00f60d0c19d8033021e04b4039809080f701ec2028166827b199c0d7813d001500ce0ae800b080e00ca0d7c33f067605740058367076a062641981ae82bb199c0ae416780d6078c29c403386860cec19f803280eb01d425f8211042e033a0aec00b0c3a04f62ba888e8123029c048412d8a96029a030c56f001500ce17585e3059e0242005c00b043200cc177400b8cce00cc19f833b06ce018400581ba81470efc0f9400b86860cec0ae853d00160bac2f285df059e0b44122400b82ba14f4019800b06860cec19f812d1336028c31082c9054e083422f846b04ae322c29a412d80a60b840ae812d0066002c1a1833b067e0e5c1e18433027a322c29c413d8a7a04f40b3859103fe099c12b8c790a71059e14c89450452082209ec53d0f0e04f4143415d806615f2096c03300160d0c19d833f12a615f448a83b9077e0ebc07482eb012a)))) (q (q (ReplayFast.packedGroup 6 0x9409e815c80a316ac5138199019900ce0038571111e001c15d85f1000a229425289d9021e045c17080bd04161982003c343000d0046430884b0f7a226444e80510de21d0a003c00b000e2294008895f041a00cc0858057111d016e03b802d015a12f41cd894e80af257c1158111059a001410c824d038214fc31f403392be08e44ea4011834e001c0198179114a0cfc008833f108e20a442b87b7110a22241a4817b038e231c4b688c28067001c4528033111d0146425883100ba2262019c0050432083c10a85e50bbe178c16782d1075a0ef415a8056800f00cc003888e806700cc003c0070be6002c00282190aea068402189d5034e08ec028809f0aa1014611d85f3077a090406a811a800f0144003888e80a300cc003c33f000a08642ba81a1000d010e10c81a105b614f448683ad077a06ac17585e301d20ef42a84033819e0012005c24b0066002a01bc33f002100ce00281a10aea0c64184833f000f00440f3864b0449001619d8037006600141a1806b000e15ec02888f900860b3425685f9067e0774289806f00da026c116815113be235c2d481e700d2016c03d808280df23f421086330186048c2794007806e00cc0028313000d01b600284a70e260a5408780e102cd001e035803700660014166800700a201b4037819500fe026435c407f859a264c0ba406f800a0b3438184ad0bf20cfc10c80d9045a0e940a888d713bd01b601b8033000a0d0c003807f111d014600282cd0e0612b44ea8211043200f40ca84bd0fd900f60028b4d13aa085c10885f9059a0cfc0aa806f045a04e403689de800f00dc01980050bf201ac1668713000e043c08b80510151001e01b8005007a001a028c713000a03dc0b34043800a0b3419f86b90086014411686768137001417480d880d700dc0198005062601aa04cc22b045a0622035c06b111e00dc01980050bf201ac1a182cd0ae601fc0318571003a017c044c22111b901ae01b8033011215ec2ba87690c3a15d400284a5097615ec1a1806b042215e40844089806e199c04c8037006600141a182cd0112028c0d7857c806b001401a80450135028e25280bf0dcd001e16689d50422086410b8006813300dc01980050bf20d0c166807f02fd01d6115822d050d00f601b8005068601fc4ea8211042e01d4075809880670d0c0d3803d0aee00cc2b880b6807b00dc2f4803d0146223a01ec5750079020e43c87b701761f2a01ec57d014600f40418037067e086406282cd13aa069c47c808901961ae4088810b045606a2065c85703ce192c034807b11a5031619f803d018a028e01e81a7014615d405b40a3807a069c044803701460b3459c80b7017f086429f854102ee2752051c0830936069c01e8037016e0224252833f0432028c087811701e206fc08a88f9020617c4139814d00d1028e17580a3097d00f601e807f020215ec44781010af600f403f82cd01962ce44ec854b017d040601b803d00fe047a05fc76902ed00f601b80bf020200f401b80bf0202047e2f4857c820317c410c85750a7a0b6c0d881a4817f17c401b88a5094a04042f4857d13b2043c08b855f0ed202fc1ed8288820314f416d890d037d020e19f850d0202020c0dc826f03d60dc40cf4101806e199c080826302820a2c27e82e3056614343af8561018d040627e8917025d031641488931122215c4238221112a166c1a4832a816f21fc450884b0f7a226405b817b06d102de08f88a08153064c289818c80d3079c03440898ed61c7c3a287290eaa09fc3b040698f1a1ddc3c7877502ca1e5202dc1e700b5015e01680b7122e058a01bc2e50612000c02b857100d20c6408080370be2073409282d103e100de18d833f06760c2400185710af2058412a8319006e192c0f38089015100de1848003067617c419f850d006e0312080c3090006015c03485710af20b74080412588e606da054c78d038a1e343ca87750f1e071c23b80a8820312942f88437097e22bc1cc854c818b11c429a40578686015a044c64b0285015e19d80690612000c18c831b067e020c0d389d90be206d444785f103ce0954128824b0aea126c32580570aa2178429f801b011204dc31d86ed07d621ba044c5f10cc20be45b1861480af2314312805704e209e43cf4083837213f428680c312b901a61a1806880b71f1c3d8885500b602ea034c24306320c6c184833f06760b9403480ab016a0c8448b871f0e8a1cfc0f1869c80d30b9419d830900060c6c19f8083034e006400b80690112183430787630c8a164a044c1cf011101a600c85db024a022449a859100d2184a044c019002e16f42dd826b083e1652041c0890612020a044c1cb06760c24001833f0112183430781bd06ca031415585910b26152420f40898612000c19d81cb06360b9416e83190b760404065841f039a02240e7c53d00a9073625884c5036f0be430841018612000c2dd833b039606d417282dd0196107c0db85950bc2040405f41b78612000c2de831b0676072c16e88c9094a223c16d85750ca106d60c381b5036e18420e5c3090be2000a034c64505560d940158068838b1e241a48784824300b409080f309a9027e201804b1292027c21d80b306d9070610c830913aa042c4af822b005a07f40dc83b281ab17840cd407f84320c244ea82db00a615d419d807f022a042c31280d50499) (ReplayFast.packedGroup 6 0x15d4022c31300ed00fe01e849b13ed00e619d8734805300b413482470b2a119404b4019910221f400c88828013126c01e8073183d001e5c8800301222e4400180010f86001c0418339007d001e00380290012181a014cb9100d1001e1a08b9101022e4400187c30e6a026402d809b061a025402380390052001c2ba88b100c2092c042815b0fe2035c02286a71166015445e405b80062e4402d409b80062e4402d8095013602c405781e106820e2c19c8b910106000c048800306de1f0c004803e81372e440018341013502560018b91058a0b1c04a82510137029401488b4812b02540ec8906812b0b040018b910e6a02540738530812b000c5c88735012902665c8807680732e4401c40958a1603ba030c81500c21fda039cc2509c62c52032c3b50465009e013806515d6051c4d1403f80e600fa048c2630ffd01261f98048811b1384212404f8a2e013a044c507009d01d6157864e80e301d4132404d88b2013202dc7ff12a2203a01fc817002e1f8402d87d9002e1f8401f856900ed00fe2bf8073102e205400e88e700e20c343f44031806200fa042c0291175020e2bb80818ae201da03cc4290812102c027818d00f101ce40b8073102901fe28a804e80fb13c4027407b828a013a03cc0d3145501de001880e80eb32342b18461133501ce2ce880c80db1374024406188f20122027c04f00060182031c49b00da23ca024c04900c501c615b85ca809315cc024406d80da014a037c2130452095a021c3af008501b630c866480c315cc401404f80062012026c44b084100e60018038808f000c02640298fee1e8c04987c2804f01940a48153126500861ca85a68017002c09c85f900410056030804e80170054258813905aa17e4001811d0b1a1574005402187fe163200ac3110272011c0148015004e00842fc858d0242119c154406b894a157a032c94d00ca2aaa033c0030649018e00187ee80a7202c2b98808809b1df42b9877e8093000c3f940438a7e1542008c071002100de2708426805f07b429b402b80a6022c07a80dd024d006627f84a2802f000c406401189de1d8a007c01711a10036077804c8013019c1bf806b00c6019c1ac835d061a0ce40078043001214f42ba85690682092400681f9009100261a080630bf2019c1ad83590012031c0088543045e00da008c30d00ce0d641ad80630086002406386670da215f2004c043061a018c033835b06b20d7419c81e10a7202cc2fc86670006039c06880e3005e18d4004821f107e0042004c0150032060c2d4802b12de0022021c34100c60ce4033835b06b2010c24c807c80d7000c095873503be0d04033835b06b20d74186833900d601b429c819108be031c03c849905920024127406d86fe019a035c13300ce0d6c0ef83590a72105c07e406780ce0c34007866700d3000c3ff4067861a04cc0ef81e902e1018e186890d0cce1da202ec56d0dd9016e22a8353053901560a981490ea6236c13e88f680a3117c2e440478bf2011a024c53d00a224f2006c339123214f40ce800d00ea09b402a86210092068c169861b041203bc12b83cd08660f5c29c404b99fa260402540578a7a092202ac26d005a068c1de893c80a31894143404b91f205ca024c35b02760bf2023c2d5060d00ae2e48191083e00ac2a482868087031c07f832f032100de0b583e2801f000c00789d9036600dc08c400d81661054241800c801f003c005403785aa03cc01b403d8572227c10e8874806f08bc07640358122163a011c2d7004500ce0008344801f17e430e803b036627641d48119004e00840798121001e142c0be402f8872095a012c0e3093d008e2a584d0802712a40504011800607ea005c9d9036612944ab819b0231001e4c081e50a7100161af85be80070cec002856d000a17d419f800306120b3411782ff000e004400584f9010100460018309059a001411780ed0316001c09d85f505fe257c1a1833f0016023404780ab01021c7c39487450e9a1c443b080c903c6070c0bd8a670ed5002e00282cd061208bc07681390ad2057c4474007867e001400182cd061208bc076813b12be0d0c4ea8211042e072412f80ab0e3e1ca43a2876b03c61d22001c003034e0cfc00580130206001c0084013800e0152005c0370005001e2b48005800a0c6c333400586760014003800306860b340058013004615c40128211042e06540ae805a804b000c2fc82cd061200144ea80d9045608b40ba8025032e08ec0174023800e000c2fc801300160c241a18005020e010c0b780488027002c00389d90026045c0878005114a000c2fc80470686080c166830900e602f401180348027276408b810f000a001c0018047059a1da404a400b800e000c1a182cd0612002c00e805f0bf2018c0098088805f014c0e840258376000a009c005040609d2005c00700060d0c0028309001617e4083812d013601d41168043059a0cfc012801300a6012c220857d080205a40724025932608ec07c811a8017000c2fc82cd0612275401e8211042e0a0c2f080a7005e061c09a88590601001e1a18005000e002c01982cd020a009404282bb00a2015c0c08571000d015e00282cd020a021415d80510be62ce408b82e9017a06842a6802300cd01462d58a2703320812012c00b00660b340828005000e27542b88211042e0214028819500b6)) (q (ReplayFast.packedGroup 5 0x840018060801b001400480210026002c008804700ce0032008c0130c3a000446281150109003e00480210036149c0098009000a002c010849b007a001c0fb861d075e04340898003001e017c00e8062801f129401081f70e4a006c005890d00e200b426c8033006a00a401182690022013c03a8336800f019c0f38015169100160038047063a001c023861d0042002400780190eba001464580db00420cfc009833900b200fa002c009000e011c00c875d013a119c25280210c3a0ebc2ef8725001e006c086811302e207540ed802b005e000419c8005062e053a017c3af006202e46aa802d046201143194019802600840048007008e003c01e849b0c3a0ebc00d810d02261294293801902e207540ed8501005e00e401880c7005a0ce402c8d550c661c04037403988d6119c231899b00be00e2017c61d075e04340108013094a07b40b689fd04ca01f40c2805f18ae2cbc2718c608033004c0048021000e011c007803d09360cfc06d83410109003e0ef8ce30b0a00940b84007827e001c0098021067e00f424d805300da23c2006cac71846052c0a4897b19162d22004c00901e6002c252800d022618741d7800f121a14f401680df004609a42938501045215c402b400f8016002400680190a82003a00cc00b0012003430e83af0262044c0ab895101e6008400984a50032022c06f80870a4e140426684cf030a15c4210804d08ca017c017803d0073314c4cf804918bd0066009801700160024006861d075e055c08a89510042129400785cf067a133426788c500f6023400c87f7006f1e8c2058093141a240c0248a028033004c3e1400f8c3a0ebc00980390359003607980fb0d8e1a9c19d80c1001e04641df893d14ee075a004c0f300161294000804300120ee410d893d01f61a9c2398ca3018624dc21f4009808600040058321079e00842528003003200240988129068a15c401b8ce30aa601040ad84cd0402003201bc0130012187403280030002012c010803d0109002607980210026002c07d86a708e6030c01d807b012e15c400440198ad2000c07980430002002c1e7802108d205641ab82230d4e11cc47c800f0182030c01d849d00f615c41358057006e006201fc065007a00fc3d18b15031e2d22022c701127500660098017004200f42e287a311aa25ac03c8018804315d403b801393b215cc2f5800b0af6270c035861d0042129425c800b0bd6270c035857b0026135435380c30ada19fa009c013001617ac4e1806b0af60172018c08b011e00c2005c0450ae6002a018c0b51aa9002e0d989d90062002c30e40318062000c08c403180aa000c39a803080ab) (q (ReplayFast.packedGroup 2 0x2c02987350fb21e8c3f480df1026071c3f088170692007c03f4001801a004c002800900160004131875d09f6000c3ec87c3102e1fa42e88814801b004c0048021001e18740008263075e07dc462800d08ea056c313845d00a219040448025012e266c00b805f004e011c08a87f7006e1f0a006c00d0026) (ReplayFast.packedGroup 1 0xc00087fd0ae6000c3ff8001802601dc4ec861d0a9e15c44a8800d0026001400481030042002c000849b007a001c08a81130c3a1d741d784fb0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20654 : (runProg 6 (evenMask 217) (s20654,get4 s20654 0) p20654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h78 h84 h94 h107 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s20654 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5381 u26 26) u42 42),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z7009,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1850 116),(R Z7723 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5750 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 Z1104 94),Z7146,(R u94 Z1104 94),(R u94 Z1104 94)⟩,Z2057,Z3505⟩,⟨⟨Z436,Z6724,Z436,Z436⟩,⟨Z1390,Z7326,Z1390,Z1390⟩,Z2409,(R Z3974 u78 78)⟩,⟨⟨Z623,Z6849,Z623,Z623⟩,⟨Z1638,(R Z7535 u108 108),Z1638,Z1638⟩,Z2735,(R Z4798 u26 26)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5436,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,Z7055,Z928,Z928⟩,⟨Z1920,(R (R Z7755 u28 28) u108 108),Z1920,Z1920⟩,Z3323⟩,⟨⟨(R Z295 u78 78),(R (R Z5858 u50 50) u60 60),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1158 71),Z7182,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2081,Z3595⟩,⟨⟨(R Z491 u78 78),Z6749,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1439,(R Z7373 u108 108),Z1439,Z1439⟩,Z2459,(R Z4190 u26 26)⟩,⟨⟨(R u7 Z719 7),(R Z6878 u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z7601 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2831,(R (R (R Z4942 u26 26) u42 42) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5519 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1004 84),Z7089,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7797,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3378⟩,⟨⟨(R u71 Z330 71),(R u58 Z6141 58),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),(R Z7244 u108 108),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3663⟩,⟨⟨Z547,(R Z6775 u108 108),Z547,Z547⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7438,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R u121 Z2542 121),(R Z4382 u42 42)⟩,⟨⟨Z759,(R Z6913 u108 108),Z759,Z759⟩,⟨Z1759,(R (R Z7648 u28 28) u108 108),Z1759,Z1759⟩,Z2872,(R (R Z5056 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5641 u50 50) u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,Z7122,Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z7847,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3443⟩,⟨⟨(R u71 Z365 71),(R u58 Z6509 58),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1320 94),(R Z7279 u108 108),(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2295,Z3826⟩,⟨⟨Z583,(R Z6819 u28 28),Z583,Z583⟩,⟨Z1597,(R Z7475 u108 108),Z1597,Z1597⟩,Z2651,(R Z4644 u60 60)⟩,⟨⟨Z804,(R Z6967 u108 108),Z804,Z804⟩,⟨(R u107 Z1805 107),(R Z7691 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 Z2961 121),(R (R Z5338 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5397 u26 26) u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z7019,Z859,Z859⟩,⟨Z1871,(R Z7735 u28 28),Z1871,Z1871⟩,Z3254⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5772 u42 42) u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 Z1116 94),Z7153,(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2067,Z3522⟩,⟨⟨(R Z462 u42 42),Z6733,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1422 84),(R Z7339 u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2430,Z4022⟩,⟨⟨(R Z650 u78 78),Z6858,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1649,Z7552,Z1649,Z1649⟩,Z2757,(R Z4824 u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5471 u42 42) u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z944 84),Z7061,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1924,(R (R Z7765 u28 28) u108 108),Z1924,Z1924⟩,Z3333⟩,⟨⟨(R u7 Z317 7),(R Z5869 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z7198 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2117 121),Z3613⟩,⟨⟨(R Z515 u43 43),Z6756,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1461,Z7383,Z1461,Z1461⟩,(R (R Z2477 u46 46) u64 64),(R Z4248 u60 60)⟩,⟨⟨(R u7 Z725 7),Z6888,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,Z7613,Z1740,Z1740⟩,Z2852,(R (R Z4964 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5550 u42 42),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),(R Z7097 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1986 7),Z7802,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3386⟩,⟨⟨Z334,(R u58 Z6269 58),Z334,Z334⟩,⟨(R u84 Z1227 84),(R (R Z7253 u28 28) u108 108),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u107 Z2232 107),Z3735⟩,⟨⟨Z553,Z6787,Z553,Z553⟩,⟨Z1554,(R Z7448 u28 28),Z1554,Z1554⟩,(R u121 Z2550 121),Z4440⟩,⟨⟨Z775,Z6925,Z775,Z775⟩,⟨Z1763,Z7659,Z1763,Z1763⟩,Z2876,(R (R Z5271 u42 42) u50 50)⟩⟩,⟨⟨⟨Z141,(R Z5650 u60 60),Z141,Z141⟩,⟨Z1067,(R Z7129 u28 28),Z1067,Z1067⟩,(R u71 Z2022 71),Z3451⟩,⟨⟨(R u71 Z370 71),(R u58 Z6577 58),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1331 94),(R Z7287 u108 108),(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R (R (R Z2320 u41 41) u46 46) u61 61),Z3866⟩,⟨⟨Z593,Z6830,Z593,Z593⟩,⟨Z1602,Z7494,Z1602,Z1602⟩,(R u116 (R u84 Z2696 84) 116),(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R Z808 u78 78),(R Z6982 u28 28),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1819,Z7699,Z1819,Z1819⟩,(R u121 Z3045 121),(R (R Z5350 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5410 u26 26) u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),(R Z7033 u108 108),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1894,(R Z7741 u28 28),Z1894,Z1894⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z247,(R (R Z5781 u42 42) u60 60),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z7159 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2071,Z3547⟩,⟨⟨Z480,(R Z6738 u28 28),Z480,Z480⟩,⟨(R u84 Z1428 84),(R Z7353 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2437,(R Z4044 u60 60)⟩,⟨⟨Z657,Z6864,Z657,Z657⟩,⟨(R u1 Z1666 1),Z7572,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4866 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5497 u50 50) u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z956,Z7070,Z956,Z956⟩,⟨Z1937,Z7776,Z1937,Z1937⟩,Z3351⟩,⟨⟨(R u71 Z321 71),(R u58 Z6029 58),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z7211 u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 (R u107 Z2125 107) 121),Z3618⟩,⟨⟨(R u107 Z526 107),(R Z6760 u108 108),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u94 Z1476 94),(R Z7392 u108 108),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z4286 u26 26)⟩,⟨⟨(R u71 Z740 71),Z6893,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1749,(R Z7619 u108 108),Z1749,Z1749⟩,Z2859,(R (R Z4989 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5586 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z7106,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1993 7),(R Z7823 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3413⟩,⟨⟨(R u7 Z339 7),(R u58 Z6325 58),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),Z7262,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R u107 Z2236 107) u108 108),Z3756⟩,⟨⟨Z561,Z6798,Z561,Z561⟩,⟨Z1560,(R Z7457 u108 108),Z1560,Z1560⟩,(R (R Z2611 u118 118) u122 122),Z4486⟩,⟨⟨Z781,Z6937,Z781,Z781⟩,⟨Z1771,Z7668,Z1771,Z1771⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5312 u60 60)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5691 u60 60),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1074,(R (R Z7133 u28 28) u108 108),Z1074,Z1074⟩,Z2035,Z3471⟩,⟨⟨(R u1 Z398 1),(R (R u58 Z6673 58) u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z7298,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R (R Z2342 u110 110) u125 125),Z3881⟩,⟨⟨(R Z597 u108 108),(R Z6835 u108 108),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1606,(R Z7508 u108 108),Z1606,Z1606⟩,(R u116 (R u84 Z2705 84) 116),(R Z4732 u60 60)⟩,⟨⟨(R u1 Z814 1),(R Z6992 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R Z7708 u108 108),Z1825,Z1825⟩,(R u121 (R u107 Z3056 107) 121),(R Z5360 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5421 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),Z7046,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1903,(R Z7749 u28 28),Z1903,Z1903⟩,Z3318⟩,⟨⟨Z270,(R (R Z5826 u50 50) u60 60),Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z7169 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2076,Z3589⟩,⟨⟨(R Z487 u78 78),Z6742,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u84 Z1434 84),Z7364,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u107 Z2444 107),(R Z4094 u78 78)⟩,⟨⟨(R u7 Z707 7),Z6871,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z7582,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2825,(R Z4896 u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5508 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z7076,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1963,(R Z7783 u108 108),Z1963,Z1963⟩,Z3357⟩,⟨⟨(R u71 Z326 71),(R u58 Z6077 58),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),Z7232,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3645⟩,⟨⟨(R u107 Z535 107),Z6770,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7417,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z4311 u26 26)⟩,⟨⟨(R u71 Z748 71),Z6900,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,Z7636,Z1755,Z1755⟩,Z2864,(R (R Z5036 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5616 u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z7112,Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R Z7837 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3427⟩,⟨⟨(R u7 Z344 7),(R u58 Z6457 58),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),Z7272,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R u107 Z2240 107) u108 108),Z3763⟩,⟨⟨Z575,Z6810,Z575,Z575⟩,⟨Z1584,(R Z7464 u108 108),Z1584,Z1584⟩,(R u116 Z2645 116),(R Z4560 u42 42)⟩,⟨⟨Z794,Z6953,Z794,Z794⟩,⟨(R Z1791 u43 43),Z7675,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R Z2928 u118 118) u128 128),(R (R Z5325 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5715 u42 42) u60 60),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1079,Z7140,Z1079,Z1079⟩,Z2042,Z3498⟩,⟨⟨(R u65 Z422 65),Z6715,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z7313,Z1373,Z1373⟩,(R Z2347 u125 125),Z3885⟩,⟨⟨Z605,(R Z6842 u28 28),Z605,Z605⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7522 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u116 (R u84 Z2711 84) 116),(R Z4785 u26 26)⟩,⟨⟨(R u65 Z843 65),(R (R Z6997 u28 28) u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z7718,Z1833,Z1833⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z5374 u26 26) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5391 u26 26) u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z7016,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,(R Z7727 u108 108),Z1851,Z1851⟩,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5752 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1107 94),(R Z7148 u108 108),(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2058,Z3517⟩,⟨⟨Z440,Z6725,Z440,Z440⟩,⟨Z1391,(R Z7328 u108 108),Z1391,Z1391⟩,(R Z2423 u43 43),Z3982⟩,⟨⟨(R Z646 u78 78),Z6850,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1640,Z7540,Z1640,Z1640⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),Z4800⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5437 u50 50),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),Z7056,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1921,(R (R Z7759 u28 28) u108 108),Z1921,Z1921⟩,Z3325⟩,⟨⟨Z296,(R Z5864 u60 60),Z296,Z296⟩,⟨(R u71 Z1161 71),(R Z7184 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2082,Z3596⟩,⟨⟨(R Z492 u78 78),Z6750,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u84 Z1440 84),Z7377,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2461,Z4194⟩,⟨⟨(R u7 Z720 7),(R Z6880 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z7605,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2833,(R (R (R Z4950 u26 26) u60 60) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5540 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z7091 u108 108),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1977,Z7798,Z1977,Z1977⟩,Z3382⟩,⟨⟨(R u71 Z331 71),(R u58 Z6233 58),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),(R Z7248 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u107 Z2226 107),Z3668⟩,⟨⟨Z548,(R Z6783 u28 28),Z548,Z548⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z7440 u108 108),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u121 Z2544 121),Z4408⟩,⟨⟨Z770,Z6919,Z770,Z770⟩,⟨Z1760,Z7654,Z1760,Z1760⟩,Z2873,(R (R Z5206 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5642 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z7124 u108 108),Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R Z7850 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3445⟩,⟨⟨(R u71 Z367 71),(R u58 (R Z6533 u28 28) 58),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1322,Z7280,Z1322,Z1322⟩,Z2310,Z3829⟩,⟨⟨Z584,Z6823,Z584,Z584⟩,⟨Z1598,Z7476,Z1598,Z1598⟩,Z2656,Z4654⟩,⟨⟨(R Z805 u78 78),Z6975,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u107 Z1808 107),(R Z7692 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z2962 121),(R Z5339 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5401 u26 26) u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z7022,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1879,(R Z7736 u28 28),Z1879,Z1879⟩,Z3257⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5775 u42 42) u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1119 94),(R Z7154 u108 108),(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2068,Z3524⟩,⟨⟨Z469,Z6734,Z469,Z469⟩,⟨Z1423,Z7346,Z1423,Z1423⟩,(R u107 Z2432 107),Z4030⟩,⟨⟨Z651,(R Z6859 u108 108),Z651,Z651⟩,⟨(R Z1657 u128 128),(R Z7553 u108 108),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2758,(R Z4832 u50 50)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5472 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),Z7062,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,Z7769,Z1925,Z1925⟩,Z3335⟩,⟨⟨(R u71 Z318 71),(R Z5871 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z7201,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2119 121),Z3614⟩,⟨⟨(R Z518 u43 43),Z6757,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z7384 u108 108),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R (R Z2478 u46 46) u64 64),Z4250⟩,⟨⟨(R u71 Z733 71),Z6889,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,(R Z7614 u108 108),Z1743,Z1743⟩,Z2853,(R Z4965 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5575 u50 50) u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z7098,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1987 7),(R Z7808 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3388⟩,⟨⟨(R u7 Z335 7),(R (R u58 Z6277 58) u108 108),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1232,Z7258,Z1232,Z1232⟩,(R u107 Z2233 107),Z3738⟩,⟨⟨Z555,(R Z6789 u108 108),Z555,Z555⟩,⟨Z1556,(R (R Z7449 u28 28) u108 108),Z1556,Z1556⟩,(R u121 Z2551 121),(R Z4462 u60 60)⟩,⟨⟨Z777,Z6926,Z777,Z777⟩,⟨Z1764,Z7660,Z1764,Z1764⟩,Z2878,(R (R Z5275 u42 42) u60 60)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5652 u60 60),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1070,(R Z7130 u28 28),Z1070,Z1070⟩,(R u71 Z2023 71),Z3456⟩,⟨⟨Z387,(R u58 Z6581 58),Z387,Z387⟩,⟨(R Z1338 u122 122),(R Z7289 u108 108),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2332,Z3868⟩,⟨⟨(R Z594 u108 108),Z6831,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1603,Z7495,Z1603,Z1603⟩,(R u116 (R u84 Z2699 84) 116),(R Z4716 u60 60)⟩,⟨⟨Z809,Z6985,Z809,Z809⟩,⟨Z1820,(R Z7701 u108 108),Z1820,Z1820⟩,(R u121 (R u107 Z3047 107) 121),(R Z5351 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5413 u26 26) u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),Z7037,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1899,(R Z7742 u28 28),Z1899,Z1899⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z267,(R (R Z5784 u42 42) u60 60),Z267,Z267⟩,⟨(R u7 Z1135 7),Z7162,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2072,Z3548⟩,⟨⟨Z481,Z6739,Z481,Z481⟩,⟨(R u84 Z1429 84),(R Z7356 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u107 Z2438 107),(R Z4064 u78 78)⟩,⟨⟨Z663,(R Z6865 u108 108),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z7574 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2769 u118 118) u125 125),(R Z4883 u50 50)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5498 u50 50),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,Z7071,Z961,Z961⟩,⟨Z1951,Z7777,Z1951,Z1951⟩,Z3352⟩,⟨⟨(R u71 Z322 71),(R u58 Z6041 58),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z7220,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2126 121),Z3619⟩,⟨⟨(R u107 Z529 107),Z6763,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u94 Z1481 94),(R Z7394 u108 108),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z4306 u26 26) u60 60)⟩,⟨⟨(R u71 Z742 71),Z6894,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,Z7620,Z1750,Z1750⟩,Z2860,(R Z4990 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5596 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z7107,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1995 7),Z7826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3422⟩,⟨⟨(R u7 Z340 7),(R (R u58 Z6333 58) u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z7265,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R u107 Z2237 107) u108 108),Z3757⟩,⟨⟨Z564,Z6799,Z564,Z564⟩,⟨Z1566,Z7458,Z1566,Z1566⟩,Z2613,(R Z4506 u60 60)⟩,⟨⟨Z783,Z6939,Z783,Z783⟩,⟨Z1777,(R Z7669 u108 108),Z1777,Z1777⟩,(R u116 Z2910 116),(R Z5313 u26 26)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5696 u50 50) u60 60),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1075,(R Z7136 u28 28),Z1075,Z1075⟩,Z2036,Z3472⟩,⟨⟨(R u65 Z415 65),(R u58 Z6685 58),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,Z7300,Z1368,Z1368⟩,(R (R Z2344 u110 110) u125 125),Z3882⟩,⟨⟨(R Z598 u108 108),(R Z6839 u28 28),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1614,Z7515,Z1614,Z1614⟩,(R u116 (R u84 Z2707 84) 116),(R (R Z4745 u50 50) u78 78)⟩,⟨⟨(R u1 Z817 1),(R Z6993 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,Z7712,Z1827,Z1827⟩,(R u121 Z3057 121),(R (R Z5361 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5425 u50 50),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),Z7047,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1905,(R (R Z7750 u28 28) u108 108),Z1905,Z1905⟩,Z3319⟩,⟨⟨Z286,(R Z5837 u60 60),Z286,Z286⟩,⟨(R u7 Z1143 7),Z7173,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2077,Z3591⟩,⟨⟨(R Z488 u78 78),Z6743,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u84 Z1435 84),(R Z7366 u108 108),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u107 Z2446 107),(R Z4108 u78 78)⟩,⟨⟨(R u7 Z710 7),Z6873,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z7591 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2826,(R Z4901 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5511 u42 42),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1001 84),(R Z7078 u108 108),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7787 u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3372⟩,⟨⟨(R u71 Z327 71),(R u58 Z6081 58),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),(R Z7234 u108 108),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3647⟩,⟨⟨(R u107 Z538 107),Z6771,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z7419 u108 108),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u121 Z2535 121),(R Z4312 u26 26)⟩,⟨⟨(R u71 Z749 71),Z6901,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,Z7637,Z1756,Z1756⟩,Z2865,(R (R Z5040 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5631,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z7114 u108 108),Z1032,Z1032⟩,⟨(R u71 Z2010 71),(R Z7839 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3428⟩,⟨⟨(R u71 Z361 71),(R u58 Z6469 58),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1282,Z7273,Z1282,Z1282⟩,(R u107 Z2241 107),Z3806⟩,⟨⟨Z577,Z6811,Z577,Z577⟩,⟨Z1585,Z7468,Z1585,Z1585⟩,(R u116 Z2646 116),(R Z4562 u42 42)⟩,⟨⟨Z801,(R Z6955 u108 108),Z801,Z801⟩,⟨(R u107 Z1793 107),(R Z7682 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u121 Z2955 121),(R Z5326 u26 26)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5730 u60 60),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1082,(R Z7141 u108 108),Z1082,Z1082⟩,Z2044,Z3500⟩,⟨⟨(R u65 Z424 65),Z6716,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z7314,Z1379,Z1379⟩,Z2401,Z3886⟩,⟨⟨Z609,(R Z6843 u28 28),Z609,Z609⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7525 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u116 (R u84 Z2712 84) 116),(R (R Z4789 u26 26) u42 42)⟩,⟨⟨(R u65 Z845 65),Z7002,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,(R Z7719 u108 108),Z1836,Z1836⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z5375 u26 26) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5395 u26 26) u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z7017,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,(R Z7733 u28 28),Z1857,Z1857⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5766 u42 42) u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1110 94),Z7151,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2059,Z3519⟩,⟨⟨Z441,(R Z6727 u108 108),Z441,Z441⟩,⟨Z1392,Z7336,Z1392,Z1392⟩,(R Z2426 u43 43),Z4002⟩,⟨⟨(R Z647 u78 78),(R Z6852 u108 108),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u94 Z1644 94),Z7547,(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z4811 u60 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5441 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z7057,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1922,(R Z7760 u28 28),Z1922,Z1922⟩,Z3326⟩,⟨⟨(R Z297 u78 78),(R Z5866 u60 60),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1163 71),Z7185,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 (R u107 Z2112 107) 121),Z3608⟩,⟨⟨Z493,Z6753,Z493,Z493⟩,⟨Z1443,Z7378,Z1443,Z1443⟩,Z2463,Z4202⟩,⟨⟨(R u7 Z722 7),Z6884,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z7608 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2836,(R (R Z4951 u26 26) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5545 u42 42) u50 50),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z7095,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1981 7),(R Z7799 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384⟩,⟨⟨(R u71 Z332 71),(R u58 Z6245 58),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),(R Z7251 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u107 Z2228 107),Z3732⟩,⟨⟨Z550,Z6785,Z550,Z550⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z7444 u28 28),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,(R u121 Z2547 121),(R Z4416 u60 60)⟩,⟨⟨Z771,Z6920,Z771,Z771⟩,⟨Z1761,Z7655,Z1761,Z1761⟩,Z2874,(R Z5220 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5645 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,Z7127,Z1053,Z1053⟩,(R u71 Z2019 71),Z3446⟩,⟨⟨(R u71 Z368 71),(R u58 (R Z6545 u28 28) 58),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1326 94),Z7282,(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),Z3830⟩,⟨⟨Z586,(R Z6825 u108 108),Z586,Z586⟩,⟨Z1600,(R Z7479 u108 108),Z1600,Z1600⟩,Z2665,(R Z4666 u60 60)⟩,⟨⟨(R Z806 u78 78),Z6976,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1814,(R (R Z7693 u28 28) u108 108),Z1814,Z1814⟩,(R u121 Z2963 121),(R (R Z5342 u26 26) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5404 u26 26) u50 50),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z7023 u108 108),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1885,(R (R Z7737 u28 28) u108 108),Z1885,Z1885⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5776 u42 42) u50 50),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u118 118),Z7155,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2069,Z3545⟩,⟨⟨Z470,Z6735,Z470,Z470⟩,⟨(R u84 Z1425 84),Z7347,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u107 Z2433 107),Z4038⟩,⟨⟨Z653,Z6862,Z653,Z653⟩,⟨Z1659,(R Z7557 u108 108),Z1659,Z1659⟩,Z2761,(R Z4836 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5486 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),(R Z7064 u108 108),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1928,Z7770,Z1928,Z1928⟩,Z3337⟩,⟨⟨(R u71 Z319 71),(R Z5872 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z7208,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 (R u107 Z2121 107) 121),Z3615⟩,⟨⟨(R Z519 u43 43),Z6758,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z7388 u108 108),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4274 u26 26) u42 42)⟩,⟨⟨(R u71 Z736 71),Z6890,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,Z7617,Z1744,Z1744⟩,Z2854,(R Z4971 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5576 u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z7099,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1990 7),(R Z7812 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390⟩,⟨⟨(R u7 Z336 7),(R u58 Z6313 58),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z7259,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u107 Z2234 107),Z3753⟩,⟨⟨Z557,Z6792,Z557,Z557⟩,⟨Z1557,Z7455,Z1557,Z1557⟩,Z2556,(R Z4464 u60 60)⟩,⟨⟨Z779,(R Z6928 u108 108),Z779,Z779⟩,⟨Z1766,Z7661,Z1766,Z1766⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5301 u50 50) u60 60)⟩⟩,⟨⟨⟨Z163,(R Z5661 u60 60),Z163,Z163⟩,⟨Z1072,(R Z7131 u28 28),Z1072,Z1072⟩,Z2030,Z3469⟩,⟨⟨(R u1 Z389 1),(R u58 Z6597 58),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z7294,Z1341,Z1341⟩,Z2334,Z3875⟩,⟨⟨(R Z595 u108 108),Z6832,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1604,Z7505,Z1604,Z1604⟩,(R u116 (R u84 Z2701 84) 116),(R Z4722 u60 60)⟩,⟨⟨(R Z810 u78 78),Z6986,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1822,Z7705,Z1822,Z1822⟩,(R u121 Z3048 121),(R Z5352 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5415 u26 26) u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,Z7040,Z899,Z899⟩,⟨Z1900,(R Z7743 u28 28),Z1900,Z1900⟩,(R Z3263 u125 125)⟩,⟨⟨Z268,(R (R Z5786 u42 42) u60 60),Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z7163 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2073,Z3550⟩,⟨⟨Z482,Z6740,Z482,Z482⟩,⟨Z1430,(R Z7357 u28 28),Z1430,Z1430⟩,(R u107 Z2439 107),(R Z4072 u78 78)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6869,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z7579,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2770 u118 118) u125 125),(R Z4887 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5501 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z7073,Z969,Z969⟩,⟨Z1954,(R Z7778 u108 108),Z1954,Z1954⟩,Z3353⟩,⟨⟨(R u71 Z324 71),(R u58 (R Z6061 u28 28) 58),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z7221,Z1182,Z1182⟩,(R u121 Z2128 121),Z3620⟩,⟨⟨Z531,Z6764,Z531,Z531⟩,⟨Z1487,Z7405,Z1487,Z1487⟩,(R (R Z2504 u110 110) u128 128),(R (R Z4308 u26 26) u60 60)⟩,⟨⟨(R u71 Z745 71),Z6895,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R Z7623 u108 108),Z1752,Z1752⟩,Z2862,(R (R Z5010 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5606 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z7108 u28 28),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1996 7),(R Z7827 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3424⟩,⟨⟨(R u7 Z341 7),(R u58 Z6377 58),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z7266,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R u107 Z2238 107) u108 108),Z3759⟩,⟨⟨Z573,(R Z6802 u108 108),Z573,Z573⟩,⟨Z1574,Z7461,Z1574,Z1574⟩,Z2632,(R Z4548 u60 60)⟩,⟨⟨Z790,Z6940,Z790,Z790⟩,⟨(R Z1787 u43 43),Z7673,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u116 Z2911 116),(R Z5314 u26 26)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5705 u60 60),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1076,Z7138,Z1076,Z1076⟩,Z2038,Z3489⟩,⟨⟨(R u65 Z418 65),Z6713,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,Z7301,Z1369,Z1369⟩,(R (R Z2345 u110 110) u125 125),Z3883⟩,⟨⟨Z599,(R Z6840 u28 28),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7516,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u116 (R u84 Z2708 84) 116),(R (R Z4749 u60 60) u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z6995 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z7713,Z1829,Z1829⟩,(R u121 (R u107 Z3058 107) 121),(R Z5370 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5429 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,(R Z7049 u108 108),Z910,Z910⟩,⟨Z1914,(R Z7751 u28 28),Z1914,Z1914⟩,Z3321⟩,⟨⟨Z289,(R (R Z5841 u50 50) u60 60),Z289,Z289⟩,⟨(R u7 Z1146 7),Z7179,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2078,Z3593⟩,⟨⟨(R Z489 u78 78),(R Z6744 u108 108),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u84 Z1437 84),Z7367,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2451,(R (R Z4114 u60 60) u78 78)⟩,⟨⟨(R u7 Z713 7),(R Z6874 u108 108),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R Z7593 u28 28) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2827,(R Z4903 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5515 u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1002 84),Z7081,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7788,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3373⟩,⟨⟨(R u71 Z328 71),(R (R u58 Z6085 58) u108 108),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),Z7241,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2186 u108 108) u122 122),Z3649⟩,⟨⟨Z540,Z6772,Z540,Z540⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7428,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u121 Z2538 121),Z4340⟩,⟨⟨(R u71 Z751 71),Z6910,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R Z7639 u108 108),Z1757,Z1757⟩,Z2866,(R (R (R Z5045 u50 50) u60 60) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5632 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z7119,Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R Z7843 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3430⟩,⟨⟨(R u71 Z362 71),(R u58 Z6489 58),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1315 94),(R Z7274 u108 108),(R u94 Z1315 94),(R u94 Z1315 94)⟩,Z2260,Z3823⟩,⟨⟨Z578,Z6812,Z578,Z578⟩,⟨Z1586,(R Z7470 u108 108),Z1586,Z1586⟩,(R u116 Z2647 116),(R (R Z4582 u42 42) u60 60)⟩,⟨⟨Z802,Z6964,Z802,Z802⟩,⟨(R u107 Z1799 107),(R Z7688 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u121 Z2956 121),(R Z5327 u26 26)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5736 u60 60),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1088,Z7144,Z1088,Z1088⟩,Z2047,Z3501⟩,⟨⟨(R u65 Z427 65),(R Z6721 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R Z7316 u108 108),Z1388,Z1388⟩,Z2403,Z3895⟩,⟨⟨Z620,(R (R Z6844 u28 28) u108 108),Z620,Z620⟩,⟨(R u94 Z1633 94),Z7532,(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R u116 Z2713 116),(R (R Z4793 u26 26) u50 50)⟩,⟨⟨(R u65 Z847 65),Z7003,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1845,Z7720,Z1845,Z1845⟩,Z3211,(R (R (R Z5376 u26 26) u42 42) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5396 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z7018 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1860 116),(R Z7734 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5768 u42 42) u50 50),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1113 94),Z7152,(R u94 Z1113 94),(R u94 Z1113 94)⟩,Z2061,Z3521⟩,⟨⟨(R Z461 u26 26),Z6732,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1393,Z7337,Z1393,Z1393⟩,(R u107 Z2428 107),(R Z4010 u42 42)⟩,⟨⟨(R Z649 u78 78),Z6856,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u94 Z1646 94),(R Z7548 u108 108),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R (R (R Z2744 u49 49) u54 54) u61 61),Z4822⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5462 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z7059,Z943,Z943⟩,⟨Z1923,(R (R Z7763 u28 28) u108 108),Z1923,Z1923⟩,Z3328⟩,⟨⟨(R Z298 u78 78),(R Z5868 u60 60),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1165 71),Z7196,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2115 121),Z3610⟩,⟨⟨Z514,(R Z6754 u28 28),Z514,Z514⟩,⟨Z1447,(R Z7379 u108 108),Z1447,Z1447⟩,Z2472,Z4238⟩,⟨⟨(R u7 Z723 7),Z6886,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1713,Z7612,Z1713,Z1713⟩,Z2848,(R Z4953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5549 u42 42) u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z7096,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1984 7),Z7800,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3385⟩,⟨⟨(R u71 Z333 71),(R u58 Z6257 58),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1225 84),(R Z7252 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u107 Z2230 107),Z3733⟩,⟨⟨Z551,Z6786,Z551,Z551⟩,⟨Z1553,(R Z7447 u28 28),Z1553,Z1553⟩,(R u121 Z2548 121),Z4422⟩,⟨⟨Z774,Z6923,Z774,Z774⟩,⟨Z1762,(R Z7656 u108 108),Z1762,Z1762⟩,Z2875,(R Z5245 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5648 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1062,(R Z7128 u28 28),Z1062,Z1062⟩,(R u71 Z2021 71),Z3447⟩,⟨⟨(R u71 Z369 71),(R u58 (R Z6565 u28 28) 58),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1328,(R Z7283 u108 108),Z1328,Z1328⟩,(R (R Z2319 u46 46) u61 61),Z3854⟩,⟨⟨Z589,(R Z6829 u28 28),Z589,Z589⟩,⟨Z1601,(R Z7485 u108 108),Z1601,Z1601⟩,(R u116 Z2694 116),(R (R Z4686 u50 50) u60 60)⟩,⟨⟨(R Z807 u78 78),(R Z6978 u108 108),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1818,Z7698,Z1818,Z1818⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5346 u26 26) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R Z7031 u108 108),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1893,(R Z7740 u28 28),Z1893,Z1893⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z7158,Z1129,Z1129⟩,Z2070,Z3546⟩,⟨⟨Z476,Z6737,Z476,Z476⟩,⟨Z1426,(R Z7349 u108 108),Z1426,Z1426⟩,(R u107 Z2434 107),(R Z4042 u60 60)⟩,⟨⟨Z654,Z6863,Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z7561 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2766 u118 118) u125 125),(R Z4857 u60 60)⟩⟩,⟨⟨⟨Z35,Z5487,Z35,Z35⟩,⟨(R u84 Z952 84),Z7069,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,(R Z7772 u108 108),Z1931,Z1931⟩,Z3341⟩,⟨⟨(R u71 Z320 71),(R u58 Z6005 58),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z7209,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 (R u107 Z2123 107) 121),Z3617⟩,⟨⟨(R u107 Z523 107),Z6759,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u94 Z1475 94),Z7391,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2489,(R (R Z4276 u26 26) u42 42)⟩,⟨⟨(R u71 Z739 71),Z6892,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z7618,Z1746,Z1746⟩,Z2855,(R (R Z4985 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5584 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),Z7101,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1992 7),(R Z7814 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3412⟩,⟨⟨(R u7 Z337 7),(R u58 Z6321 58),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z7261 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u107 Z2235 107),Z3754⟩,⟨⟨Z559,(R Z6796 u28 28),Z559,Z559⟩,⟨Z1559,Z7456,Z1559,Z1559⟩,(R u116 Z2602 116),(R Z4474 u42 42)⟩,⟨⟨Z780,Z6934,Z780,Z780⟩,⟨Z1768,(R Z7663 u108 108),Z1768,Z1768⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5305 u60 60)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5670 u42 42) u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1073,(R Z7132 u28 28),Z1073,Z1073⟩,Z2031,Z3470⟩,⟨⟨(R u1 Z392 1),(R u58 Z6653 58),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z7295,Z1358,Z1358⟩,Z2336,Z3880⟩,⟨⟨(R Z596 u108 108),Z6833,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1605,Z7506,Z1605,Z1605⟩,(R u116 (R u84 Z2702 84) 116),(R Z4724 u60 60)⟩,⟨⟨Z811,(R Z6988 u108 108),Z811,Z811⟩,⟨Z1823,Z7706,Z1823,Z1823⟩,(R u121 Z3055 121),(R (R Z5357 u26 26) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5417 u26 26) u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z7041,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,(R (R Z7744 u28 28) u108 108),Z1902,Z1902⟩,Z3317⟩,⟨⟨Z269,(R Z5821 u60 60),Z269,Z269⟩,⟨(R u7 Z1139 7),(R Z7167 u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2074,Z3575⟩,⟨⟨Z486,Z6741,Z486,Z486⟩,⟨(R u84 Z1431 84),(R (R Z7358 u28 28) u108 108),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u107 Z2440 107),(R (R Z4082 u42 42) u78 78)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6870 u108 108),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z7581,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2771 u125 125),(R (R Z4892 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5506 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z998 84),Z7075,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1957,Z7782,Z1957,Z1957⟩,Z3355⟩,⟨⟨(R u71 Z325 71),(R u58 Z6065 58),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R Z7223 u108 108),Z1197,Z1197⟩,Z2171,Z3642⟩,⟨⟨(R u107 Z532 107),(R Z6769 u28 28),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1499 u125 125),(R Z7407 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2505 u108 108) u128 128),(R Z4310 u26 26)⟩,⟨⟨(R u71 Z746 71),(R Z6897 u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,(R Z7627 u108 108),Z1753,Z1753⟩,Z2863,(R (R (R Z5019 u42 42) u60 60) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z5615 u42 42) u60 60),Z88,Z88⟩,⟨(R u84 Z1017 84),Z7110,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1997 7),Z7836,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3425⟩,⟨⟨(R u7 Z342 7),(R u58 Z6425 58),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z7268 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R u107 Z2239 107) u108 108),Z3762⟩,⟨⟨Z574,(R Z6808 u28 28),Z574,Z574⟩,⟨Z1577,Z7462,Z1577,Z1577⟩,(R u116 Z2642 116),(R Z4558 u42 42)⟩,⟨⟨Z791,(R Z6942 u108 108),Z791,Z791⟩,⟨Z1788,(R Z7674 u108 108),Z1788,Z1788⟩,(R u116 Z2923 116),(R (R Z5317 u26 26) u42 42)⟩⟩,⟨⟨⟨Z182,(R (R Z5711 u42 42) u50 50),Z182,Z182⟩,⟨Z1077,Z7139,Z1077,Z1077⟩,Z2041,Z3491⟩,⟨⟨(R u65 Z421 65),Z6714,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,(R Z7303 u108 108),Z1370,Z1370⟩,(R (R Z2346 u110 110) u125 125),Z3884⟩,⟨⟨Z602,(R Z6841 u28 28),Z602,Z602⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7518 u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u116 (R u84 Z2710 84) 116),(R Z4782 u60 60)⟩,⟨⟨(R u65 Z840 65),(R Z6996 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R Z7714 u108 108),Z1831,Z1831⟩,(R u121 Z3059 121),(R (R Z5371 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5433 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,Z7052,Z915,Z915⟩,⟨Z1919,(R Z7754 u28 28),Z1919,Z1919⟩,Z3322⟩,⟨⟨(R Z294 u78 78),(R Z5850 u60 60),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1148 7),Z7181,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2079,Z3594⟩,⟨⟨Z490,Z6745,Z490,Z490⟩,⟨(R u84 Z1438 84),Z7370,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2454,(R (R Z4116 u60 60) u78 78)⟩,⟨⟨(R u7 Z716 7),Z6877,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z7599,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2830,(R (R Z4935 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5517,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z7087,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7791 u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3375⟩,⟨⟨(R u71 Z329 71),(R u58 Z6133 58),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),Z7242,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2187 u110 110) u122 122),Z3651⟩,⟨⟨Z546,Z6773,Z546,Z546⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z7430 u108 108),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R u121 Z2541 121),(R Z4364 u60 60)⟩,⟨⟨Z758,Z6911,Z758,Z758⟩,⟨Z1758,(R Z7646 u28 28),Z1758,Z1758⟩,Z2869,(R (R Z5054 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5636 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z7120,Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R Z7845 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3441⟩,⟨⟨(R u71 Z364 71),(R u58 Z6497 58),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1319 94),Z7278,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R (R (R Z2265 u42 42) u43 43) u60 60),Z3824⟩,⟨⟨Z580,(R Z6814 u108 108),Z580,Z580⟩,⟨Z1588,Z7474,Z1588,Z1588⟩,(R u116 Z2649 116),(R (R Z4584 u42 42) u60 60)⟩,⟨⟨Z803,Z6965,Z803,Z803⟩,⟨(R u107 Z1802 107),(R Z7689 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u121 Z2957 121),(R (R Z5330 u26 26) u42 42)⟩⟩,⟨⟨⟨Z189,(R (R Z5741 u50 50) u60 60),Z189,Z189⟩,⟨Z1103,Z7145,Z1103,Z1103⟩,Z2048,Z3503⟩,⟨⟨(R u65 Z431 65),Z6723,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z7325,Z1389,Z1389⟩,Z2404,Z3915⟩,⟨⟨Z621,Z6848,Z621,Z621⟩,⟨(R u94 Z1634 94),Z7533,(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2719,(R (R Z4797 u26 26) u60 60)⟩,⟨⟨(R u65 Z849 65),(R Z7005 u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1847 116),Z7722,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3231,(R (R (R Z5380 u26 26) u42 42) u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20654 ok20654)
