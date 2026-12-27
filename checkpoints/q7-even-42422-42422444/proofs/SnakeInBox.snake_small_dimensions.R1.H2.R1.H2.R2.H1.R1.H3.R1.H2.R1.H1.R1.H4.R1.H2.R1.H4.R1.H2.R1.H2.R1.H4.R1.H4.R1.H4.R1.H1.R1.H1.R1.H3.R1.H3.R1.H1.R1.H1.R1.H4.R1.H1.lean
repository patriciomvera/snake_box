import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s34802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 107759119564868) (lf 57349)) (node (lf 99517413499013) (lf 136348502523988) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602263833815416992) (lf 8412580088802280210486) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 14967070935) (lf 1117019159478976596) (lf 14967070935) (lf 14967070935))) (node (node (lf 385055) (lf 3473729) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 864774696976515096) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 8265042167208377647162) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071983720075411622) (lf 134703462678598) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 47830836387863) (lf 3408249) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 8855247897879028072492) (lf 12148170915) (lf 12148170915)) (node (lf 16040714439) (lf 1053947873035190336) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 101164465717260) (lf 16040911055) (lf 16040911055))) (node (node (lf 6375612447) (lf 981884780365135883) (lf 6375612447) (lf 6375612447)) (node (lf 34638576050203) (lf 837768492375031860) (lf 34638576050203) (lf 34638576050203)) (node (lf 999917328870719638) (lf 8634112164368642523208) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 206716307161176) (lf 90166933520420) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 1026943867054456839) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1026920777310109750) (lf 1613893) (lf 1613893)) (node (lf 140752589668560) (lf 8634103164865969160278) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 2214731785) (lf 3260747) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 9150485864056349065240) (lf 7449468967) (lf 7449468967)) (node (lf 114912455614661) (lf 1026922976333430842) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076604459) (lf 936831191234035720) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 18143619768341) (lf 963853892201398296) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447573) (lf 900814489111822380) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353737) (lf 8412724209487914467392) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 747678907909849108) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805780625) (lf 105558753935367) (lf 10805780625) (lf 10805780625)) (node (lf 12953559227) (lf 8043681235024925491252) (lf 12953559227) (lf 12953559227)) (node (lf 66526963769429) (lf 1035945568885194828) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577847519) (lf 891803992664358950) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 11074183301) (lf 3244331) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 7895981166252251250712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 109964384813188) (lf 8486466144289054965814) (lf 109964384813188) (lf 109964384813188)) (node (lf 15369789603) (lf 8855473103149164445786) (lf 15369789603) (lf 15369789603))) (node (node (lf 5570207763) (lf 3277151) (lf 5570207763) (lf 5570207763)) (node (lf 62125695672337) (lf 1080947480969510936) (lf 62125695672337) (lf 62125695672337)) (node (lf 128656686538946) (lf 8855446063959214129210) (lf 128656686538946) (lf 128656686538946)) (node (lf 1071985919098699946) (lf 891809487940616200) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 101715631349909) (lf 94563637493771) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091751) (lf 1008900880974118956) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586627) (lf 1008916274136842312) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 101165136936982) (lf 2007219) (lf 2007219))) (node (node (lf 11208532131) (lf 9060384844) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148511) (lf 1026919677798547508) (lf 34638576148511) (lf 34638576148511)) (node (lf 6107586587) (lf 1080989262411497548) (lf 6107586587) (lf 6107586587)) (node (lf 17248952545) (lf 1071957878195994672) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9740205143287027277830) (lf 3522869) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053944579064422562) (lf 8633895965198249279512) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 118211393167559) (lf 8855464076158700388406) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307497435301) (lf 9150666049822886068324) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 46732801122323) (lf 3539307) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607917) (lf 9150593950447406153752) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376005711) (lf 8855337980866691924032) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 999907975236206600) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805797005) (lf 963869285364187188) (lf 10805797005) (lf 10805797005)) (node (lf 136901614297269) (lf 8412724198492798189612) (lf 136901614297269) (lf 136901614297269)) (node (lf 12544182333624451366932) (lf 8486466154184659615816) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798647) (lf 747685504979615776) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528357404677) (lf 136347495530507) (lf 55528357404677) (lf 55528357404677)) (node (lf 175926223028256) (lf 8412724202890844700724) (lf 175926223028256) (lf 175926223028256)) (node (lf 794701) (lf 1026940568519524436) (lf 794701) (lf 794701)) (node (lf 3211529) (lf 111063023157322) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548869) (lf 3162391) (lf 936857580050448454) (lf 548869)) (node (lf 8412526040113556504708) (lf 1026938369496236043) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5570601027) (lf 900819986133090358) (lf 5570601027) (lf 5570601027)) (node (lf 1843297) (lf 8265123247394833252438) (lf 1843297) (lf 1843297))) (node (node (lf 1187975) (lf 3195205) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 8412580072309605793816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 102260219150394) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243941) (lf 76971719622664) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 84023517438318590189256710) (lf 3506553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 8264961094718503436332) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 8265105220901695832128) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 936825695286984716) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4228112407) (lf 1080963973643681803) (lf 4228112407) (lf 4228112407)) (node (lf 11584834533905444192282) (lf 7379562419573154644020) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076798001593970114710) (lf 9150666034429723279432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 855785095410728998) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 1053967664244621323) (lf 12416589991) (lf 12416589991)) (node (lf 46734412161093) (lf 1116992771199696950) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589553824) (lf 9150621006130030886998) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 5436088337) (lf 3260753) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 1008889885857775640) (lf 12819243183) (lf 12819243183)) (node (lf 13490503876) (lf 1116994970223018042) (lf 13490503876) (lf 13490503876)) (node (lf 1630361895557480490) (lf 792721498568917000) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 48930482233367) (lf 1080947482513244184) (lf 48930482233367) (lf 48930482233367)) (node (lf 9002839869819446395028) (lf 8855337969871575646252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898670280) (lf 9150593972437638709312) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9445818464107209818288) (lf 882786896731209748) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 15100813457) (lf 1008911876090232843) (lf 15100813457) (lf 15100813457)) (node (lf 12953559221) (lf 98961684267060) (lf 12953559221) (lf 12953559221)) (node (lf 66526426865689) (lf 1026940568519524428) (lf 66526426865689) (lf 66526426865689)) (node (lf 140753999085790) (lf 792726998811541546) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1105927) (lf 3440941) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 8486276976612030644248) (lf 102816082665643) (lf 102816082665643)) (node (lf 125357748953220) (lf 8412697182392592056374) (lf 125357748953220) (lf 125357748953220)) (node (lf 15772442819) (lf 8486529217773582450784) (lf 15772442819) (lf 15772442819))) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 8412679151501408124952) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535388921925) (lf 9150611983537613340730) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177957) (lf 108863999754248) (lf 16175177957) (lf 16175177957))) (node (node (lf 101165338640532) (lf 1008900880973791243) (lf 101165338640532) (lf 101165338640532)) (node (lf 100617327796375) (lf 1080958476085788716) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134467) (lf 1080973869248512072) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 891795195497594902) (lf 1859795) (lf 1859795))) (node (node (lf 11476983971) (lf 119855827861580) (lf 11476983971) (lf 11476983971)) (node (lf 12953575611) (lf 1116991671688134708) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066955) (lf 1117019159478976588) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 96764003287088) (lf 3195139) (lf 3195139)))) (node (node (node (lf 614411) (lf 3522871) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 837753098675372056) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023109831) (lf 9150666024534118629430) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 16443179016) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10182836929063844724740) (lf 3342703) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16174686353) (lf 9150611964845915668504) (lf 16174686353) (lf 16174686353)) (node (lf 7449731147) (lf 981890277923455040) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090831) (lf 122052099637256) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805747853) (lf 1080962875676033076) (lf 10805747853) (lf 10805747853)) (node (lf 12416639129) (lf 8486529189186280128556) (lf 12416639129) (lf 12416639129)) (node (lf 52232775720983) (lf 8265123239698251857992) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130775) (lf 101165807894560) (lf 16712130775) (lf 16712130775))) (node (node (lf 10773348923200854310916) (lf 123151745449991) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389089) (lf 8486529193584326639668) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690034775) (lf 1117012562409111636) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 12348883032) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3293463) (lf 1071965570348023878) (lf 1106053)) (node (lf 10846928735012479320070) (lf 1117010364392734806) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161584323) (lf 8412616117599299239990) (lf 14161584323) (lf 14161584323)) (node (lf 6510288977) (lf 8855419057754612645974) (lf 6510288977) (lf 6510288977))) (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 9150449835259330035736) (lf 3288719403) (lf 3288719403)) (node (lf 57730333745221) (lf 1026922976333365306) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243913) (lf 891794094777597960) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 118209782161559) (lf 3416479) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 8264979109117012951084) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 8855401031261475225664) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662138960) (lf 7674521155976508391444) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 35736342749209) (lf 963872583899070522) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015911276699) (lf 8043645206227906461748) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603545) (lf 125351037141068) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105581) (lf 936849888703545382) (lf 2105581) (lf 2105581)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 11812520100) (lf 1080992562489983082) (lf 11812520100) (lf 11812520100)) (node (lf 55531042086981) (lf 1026920777310175286) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806339) (lf 8486511200076538052698) (lf 6778806339) (lf 6778806339))) (node (node (lf 14026940557) (lf 3391829) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 1080947480969445400) (lf 16040452267) (lf 16040452267)) (node (lf 58829979623499) (lf 8855401027962940342330) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307900137643) (lf 87967909806088) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 48929945329673) (lf 819749693805658123) (lf 48929945329673) (lf 48929945329673)) (node (lf 30239992635415) (lf 1008900880974053420) (lf 30239992635415) (lf 30239992635415)) (node (lf 8855446076609906933904) (lf 8634112159970596012096) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974899) (lf 6493974572352735019030) (lf 974899) (lf 974899))) (node (node (lf 123708011454617) (lf 981894678989979720) (lf 123708011454617) (lf 123708011454617)) (node (lf 1548469) (lf 1026919677798481972) (lf 1548469) (lf 1548469)) (node (lf 66526426767385) (lf 1117012562409111628) (lf 66526426767385) (lf 66526426767385)) (node (lf 135255903944894) (lf 882798991359115306) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 581639) (lf 3211569) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 810731501447970840) (lf 129205167038635) (lf 129205167038635)) (node (lf 56630687948871) (lf 9150566945342316298294) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139264549) (lf 8855491120846208843872) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 9150548914451132366872) (lf 132503030849709) (lf 132503030849709)) (node (lf 42336231399437) (lf 9150666026733141884986) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 130854232637448) (lf 1957999) (lf 1957999))) (node (node (lf 10404224882845061103626) (lf 1080958476085461003) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653869361651925158) (lf 8634040091381441675308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 981902380672499858) (lf 1008916274136907848) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2040053) (lf 82470352125974) (lf 2040053) (lf 2040053))) (node (node (lf 15235113123) (lf 123151745384459) (lf 15235113123) (lf 15235113123)) (node (lf 105015911309487) (lf 8486466143189543338036) (lf 105015911309487) (lf 105015911309487)) (node (lf 122060489244874) (lf 981902372551442516) (lf 122060489244874) (lf 122060489244874)) (node (lf 3318163) (lf 936856486981271620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000834017446539126980612) (lf 3473723) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 8264979098121896673304) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8486466157489772093574) (lf 8043645209526441345082) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61029942616103) (lf 16442523656) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12147925139) (lf 3457393) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 8855491081263790243864) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 1053947873035124800) (lf 14027448523) (lf 14027448523)) (node (lf 132507192058031) (lf 738667310608580620) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87971266199692) (lf 900819990092513334) (lf 87971266199692) (lf 87971266199692)) (node (lf 136902151184565) (lf 8855473077860397006892) (lf 136902151184565) (lf 136902151184565)) (node (lf 103367511432038939215151174) (lf 8486511190180933402696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023607) (lf 891800693055733792) (lf 2023607) (lf 2023607))) (node (node (lf 125905692565667) (lf 125353386082388) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557105825) (lf 837769591886659638) (lf 106115557105825) (lf 106115557105825)) (node (lf 12913153249393488019486) (lf 1080987063388209236) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260685) (lf 891817185730150462) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1071967769371410506) (lf 1204359)) (node (lf 15503515811) (lf 1035947770123173978) (lf 15503515811) (lf 15503515811)) (node (lf 15235342531) (lf 100061195894838) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490641) (lf 8634085150467459645526) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1140957193) (lf 3457353) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 8265042148516679974936) (lf 3154468903) (lf 3154468903)) (node (lf 48933703852041) (lf 1116994970222952506) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500738633) (lf 792716001010696200) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7896026202252887867526) (lf 900803497418096664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 169328347742228) (lf 7896071249239915102252) (lf 169328347742228) (lf 169328347742228)) (node (lf 101553901350691461298454544) (lf 8486484164185122619456) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192107217) (lf 828750302298767380) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10625612834976808763408) (lf 1053944574500093963) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 855787295844221082) (lf 9150449850652492824628) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526426882121) (lf 136347495596108) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941693) (lf 1071957877524906022) (lf 1941693) (lf 1941693)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 7084324427007554584600) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 1116992771199762486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181459491) (lf 8486529214475047567450) (lf 7181459491) (lf 7181459491))) (node (node (lf 936845490254913676) (lf 3391835) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1450033) (lf 1008889885857841176) (lf 1450033) (lf 1450033)) (node (lf 129206509461699) (lf 9150566947541339553850) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071986469458690250) (lf 891803990382395400) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10330573015638421454856) (lf 94563100622855) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11437512784544503578646) (lf 1080958476085723180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107603027) (lf 9150666030031676768320) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 828753600967917590) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2617548835) (lf 1053952273028038728) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244527) (lf 1116991671688069172) (lf 35738356244527) (lf 35738356244527)) (node (lf 103972048137830297449857048) (lf 1080987063388209228) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2105537) (lf 909820589123387434) (lf 2105537) (lf 2105537)))) (node (node (node (lf 9739988966106397196292) (lf 3375413) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654370) (lf 819738700165857304) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 98531217821735768226848774) (lf 8855446061760190873654) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603336999258325028) (lf 8855473108646722584676) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14161240211) (lf 3359083) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 8412724187497681911832) (lf 12953460909) (lf 12953460909)) (node (lf 5167947789) (lf 8043681241621995257920) (lf 5167947789) (lf 5167947789)) (node (lf 62129856897103) (lf 107758045659144) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14698373275) (lf 98965106819124) (lf 14698373275) (lf 14698373275)) (node (lf 9076653868811560468630) (lf 8412697176895033917484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385285) (lf 1080973869248577608) (lf 5973385285) (lf 5973385285)) (node (lf 8121147495) (lf 1071957876719599642) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528357404707) (lf 126450682920971) (lf 55528357404707) (lf 55528357404707)) (node (lf 864796144299327662) (lf 8486484157588052852788) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 794715) (lf 1053959967663112276) (lf 794715) (lf 794715)) (node (lf 3514795) (lf 936857586492899398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11611021453) (lf 3350935) (lf 11611021453) (lf 11611021453)) (node (lf 95119232770189) (lf 8855274908481676066840) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964805) (lf 9150449853951027707962) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118798886) (lf 16443179112) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12147925125) (lf 3391859) (lf 12147925125) (lf 12147925125)) (node (lf 3691405347) (lf 810742496027377708) (lf 3691405347) (lf 3691405347)) (node (lf 13893198023) (lf 981890277923520576) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994831) (lf 765688908372852748) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 103364831641740) (lf 100064618512438) (lf 103364831641740) (lf 103364831641740)) (node (lf 16711688377) (lf 8043600170231632674868) (lf 16711688377) (lf 16711688377)) (node (lf 135804653068487) (lf 8486529204579442917448) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 828753601907441700) (lf 2039929) (lf 2039929))) (node (node (lf 15369347237) (lf 128649974677515) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595545776) (lf 864791189114060854) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025162959) (lf 1080989262411497556) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244303) (lf 891820484265033796) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 1071964470836396100) (lf 90117)) (node (lf 125906229502117) (lf 136347495596043) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 8486367065097252634678) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 1080992560946430036) (lf 14967070927) (lf 14967070927))) (node (node (lf 647199) (lf 3522881) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 7896071238244798824472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 8486403096093294919738) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108012517094375590) (lf 134703462809670) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 47832447000599) (lf 3424633) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 819749695282135084) (lf 12148170899) (lf 12148170899)) (node (lf 16040845519) (lf 1080969471202066496) (lf 16040845519) (lf 16040845519)) (node (lf 16040911023) (lf 1071957875780075532) (lf 16040911023) (lf 16040911023))) (node (node (lf 2080595991) (lf 1026920779659116598) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629418) (lf 8264979113515059462196) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108007568553951382) (lf 8855473093253559795784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 206716307046488) (lf 828755801064947750) (lf 206716307046488) (lf 206716307046488)))) (node (node (node (lf 1597603) (lf 3244321) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1026943867054456843) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734143692867) (lf 1035927976699068470) (lf 46734143692867) (lf 46734143692867)) (node (lf 123709957996704) (lf 8855464093750886432854) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 3288473609) (lf 3178833) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 83568521478168) (lf 7449600047) (lf 7449600047)) (node (lf 114362699792580) (lf 1035930175722389562) (lf 114362699792580) (lf 114362699792580)) (node (lf 1630363545429098570) (lf 82469277843464) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 13745439023113) (lf 1008889888475185176) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973625493) (lf 7896107278036934131756) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085524113) (lf 8486511185782886891584) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153054011731837136) (lf 101165002588180) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12953329817) (lf 105562176651328) (lf 12953329817) (lf 12953329817)) (node (lf 12685107381) (lf 8412616116499787612212) (lf 12685107381) (lf 12685107381)) (node (lf 53332287332377) (lf 1053959967663112268) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577847487) (lf 909818391173873702) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13221666949) (lf 3260715) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 8043555118842196099096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1026930679425286276) (lf 8855401025763917086774) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772475619) (lf 8855491117547673960538) (lf 15772475619) (lf 15772475619))) (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 1116976278525345816) (lf 62126769446929) (lf 62126769446929)) (node (lf 128657491869899) (lf 8486529196882861523002) (lf 128657491869899) (lf 128657491869899)) (node (lf 16175177963) (lf 96762929217544) (lf 16175177963) (lf 16175177963))) (node (node (lf 828750302635278484) (lf 963864887317676076) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015777091735) (lf 1026915279752036396) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586579) (lf 1026930672914759752) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 1071957876451164182) (lf 2023651) (lf 2023651))) (node (node (lf 11476967587) (lf 5637767179) (lf 11476967587) (lf 11476967587)) (node (lf 11732412989545260630046) (lf 1035926877187506228) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6107521051) (lf 1117018059967332428) (lf 6107521051) (lf 6107521051)) (node (lf 17248952513) (lf 882802289893998640) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 106507) (lf 3359031) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 8855256894083166552088) (lf 1417261) (lf 1417261)) (node (lf 127007486189767) (lf 8855473083357955145782) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008066820260036) (lf 8855491124144743727206) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 29138736029701) (lf 3162479) (lf 29138736029701) (lf 29138736029701)) (node (lf 132503030833297) (lf 8486529178191163850776) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449747535) (lf 9150485886046581620800) (lf 7449747535) (lf 7449747535)) (node (lf 13503521126143666798638) (lf 108858631045128) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12684894363) (lf 981883680853491723) (lf 12684894363) (lf 12684894363)) (node (lf 12953526455) (lf 8634085127377715462188) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 8634040106774604464200) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 747685506053357600) (lf 7986667575) (lf 7986667575))) (node (node (lf 55528894275589) (lf 117656804573268) (lf 55528894275589) (lf 55528894275589)) (node (lf 1441187619047604256) (lf 8486511179185817124916) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 696397) (lf 1035947767908483156) (lf 696397) (lf 696397)) (node (lf 3227913) (lf 114361558040656) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3211543) (lf 936857581124190278) (lf 286739)) (node (lf 1368103) (lf 1035945571099918422) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 900819986669961270) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 8412697199984778100822) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1433745) (lf 3227973) (lf 1433745) (lf 1433745)) (node (lf 8707709974640019669132) (lf 8486367048604578218008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852101) (lf 963872580610654266) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 792714901499052040) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84023517546404981246148614) (lf 3539321) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824099) (lf 837764093791649836) (lf 12550824099) (lf 12550824099)) (node (lf 53331750395977) (lf 8412679173491640680512) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 76972793987084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6375596055) (lf 900822189115768890) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559979) (lf 864790089602433076) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348821) (lf 117653516222540) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437688) (lf 882806693175001126) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 1080989262411497483) (lf 12416589989) (lf 12416589989)) (node (lf 55530505183301) (lf 963870381587464246) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 8855491115348650704982) (lf 1859683) (lf 1859683))) (node (node (lf 5436219409) (lf 3342673) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 1026904284635693080) (lf 16040468655) (lf 16040468655)) (node (lf 13960290502) (lf 8043744288718243676218) (lf 13960290502) (lf 13960290502)) (node (lf 13355938164155175485482) (lf 101165807435784) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 48929945346057) (lf 1116976279532273688) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857884217955877012) (lf 94563637755948) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229322158224) (lf 8486529200181396406336) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153054011731607728) (lf 891794095985967124) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 15101075617) (lf 109960223096904) (lf 15101075617) (lf 15101075617)) (node (lf 12953559213) (lf 963869282075770932) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769417) (lf 1035947767908483148) (lf 66526963769417) (lf 66526963769417)) (node (lf 140753999085758) (lf 101166478983210) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 73735) (lf 3457325) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 9150359763266782461976) (lf 129204361732267) (lf 129204361732267)) (node (lf 1630279) (lf 8486484158687564480566) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 8634103170363527299168) (lf 15772442787) (lf 15772442787))) (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 8486466127796380549144) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436448843) (lf 8855473085556978401338) (lf 5436448843) (lf 5436448843)) (node (lf 16175177901) (lf 114361557975048) (lf 16175177901) (lf 16175177901))) (node (node (lf 101165808427158) (lf 1026915279751708683) (lf 101165808427158) (lf 101165808427158)) (node (lf 105015642742935) (lf 1116987273641623596) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 1117002666804346952) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 891795196571336726) (lf 1859763) (lf 1859763))) (node (node (lf 12013854883) (lf 119852807847947) (lf 12013854883) (lf 12013854883)) (node (lf 106115691372719) (lf 8043744285419708792884) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245066907) (lf 1080992560946430028) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 891817192172601406) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 837753099212242968) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 864793388137316410) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1099008066820014244) (lf 134703328296968) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10182981044251920580612) (lf 3375473) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 132504104607889) (lf 8634112137980363456536) (lf 132504104607889) (lf 132504104607889)) (node (lf 6375989319) (lf 1008911876090331200) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090799) (lf 6980042760) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12684894357) (lf 1080962874132037643) (lf 12684894357) (lf 12684894357)) (node (lf 16711622839) (lf 8634103141776224976940) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254343) (lf 8486484168583169130568) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130743) (lf 855771896036704288) (lf 16712130743) (lf 16712130743))) (node (node (lf 11611185315) (lf 123154362794068) (lf 11611185315) (lf 11611185315)) (node (lf 106115691323553) (lf 8634112153373526245428) (lf 106115691323553) (lf 106115691323553)) (node (lf 52232909938767) (lf 1026943867054456916) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 1071978769453793374) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 999907975907491910) (lf 1204357)) (node (lf 10847144907794593103878) (lf 1026940568519524359) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235326147) (lf 8486403093894271664182) (lf 15235326147) (lf 15235326147)) (node (lf 6510288929) (lf 9150566962934502342742) (lf 6510288929) (lf 6510288929))) (node (node (lf 1695919) (lf 3227975) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 900803493458673688) (lf 3288719399) (lf 3288719399)) (node (lf 48933166948361) (lf 1035930175722324026) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 936830091722391560) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347856932) (lf 8633913990591875072044) (lf 169328347856932) (lf 169328347856932)) (node (lf 62127843385361) (lf 9150548936441364922432) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662138928) (lf 675621313871790100) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 35736342700049) (lf 981886982408585274) (lf 35736342700049) (lf 35736342700049)) (node (lf 105015911211163) (lf 8265006135112823734324) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348809) (lf 126450682986572) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105533) (lf 101166210547750) (lf 2105533) (lf 2105533)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 4630618117) (lf 4630618117)) (node (lf 12349391012) (lf 1080992560946429963) (lf 12349391012) (lf 12349391012)) (node (lf 55531042021381) (lf 1035927976699134006) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 8634085152666482901082) (lf 7181492323) (lf 7181492323))) (node (node (lf 11879587985) (lf 3490133) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 1116976278525280280) (lf 12819226791) (lf 12819226791)) (node (lf 99739700883462732043010058) (lf 8265123232001670463546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962059) (lf 891802890870751240) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 48930482233353) (lf 837764092583575563) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 1026915279751970860) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080987069898621072) (lf 8855473088855513284672) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811091) (lf 828750302432985110) (lf 811091) (lf 811091))) (node (node (lf 123708011454609) (lf 1008916276754251848) (lf 123708011454609) (lf 123708011454609)) (node (lf 1548461) (lf 1035926877187440692) (lf 1548461) (lf 1548461)) (node (lf 103971162662587912732344344) (lf 1026943867054456908) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2105593) (lf 882798992432857130) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1237127) (lf 3244337) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 7896017195049270280216) (lf 102816082649251) (lf 102816082649251)) (node (lf 98530627489893313900199942) (lf 8412724203990356328502) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 9150639026026098540640) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013723795) (lf 3408231) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 8412697165899917639704) (lf 12953460911) (lf 12953460911)) (node (lf 5436448837) (lf 900825483691229248) (lf 5436448837) (lf 5436448837)) (node (lf 62129856929895) (lf 891817184522125320) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10404368998033136959498) (lf 837768490630152203) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653869361651925142) (lf 8855401020266358947884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972369429) (lf 1026930672914825288) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007269) (lf 828753601236353050) (lf 2007269) (lf 2007269))) (node (node (lf 8338730055520019054755) (lf 125353386082380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325111) (lf 8855401024664405458996) (lf 12819325111) (lf 12819325111)) (node (lf 122060489244826) (lf 1008923970718318676) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326211) (lf 107764488273988) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9887797121270128132100) (lf 3162431) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318390292645) (lf 8412553050711841521688) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466157489704943750) (lf 8265006138411358617658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 134702523662358) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10268876933) (lf 3482023) (lf 10268876933) (lf 10268876933)) (node (lf 3959857203) (lf 9150638986443679940632) (lf 3959857203) (lf 3959857203)) (node (lf 14027448519) (lf 1080969471202000960) (lf 14027448519) (lf 14027448519)) (node (lf 16175194319) (lf 828753600296828940) (lf 16175194319) (lf 16175194319))) (node (node (lf 103364831690900) (lf 100064618446902) (lf 103364831690900) (lf 103364831690900)) (node (lf 12416622745) (lf 7379517383576880857140) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 8634085142770878251080) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 891800694129475616) (lf 16577781975) (lf 16577781975))) (node (node (lf 125906229436579) (lf 125351037141003) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115288670369) (lf 8043618185729653817398) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195735) (lf 1117015860944044116) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326221) (lf 891817186803892286) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 114356189331536) (lf 1335431)) (node (lf 12282355879) (lf 1053962168632688730) (lf 12282355879) (lf 12282355879)) (node (lf 14161633475) (lf 963870381587398710) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 8855446079352376918102) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 2214731789) (lf 3162443) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 8486403077401597247512) (lf 4228243499) (lf 4228243499)) (node (lf 57729796874249) (lf 963872580610719802) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 101165136265224) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 963870386017198214) (lf 83567984181255) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101716973740181) (lf 8043645201829859950636) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085573321) (lf 8634058116775067467840) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107185) (lf 720657310145576980) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10625756950164884619280) (lf 1080966172666970123) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 855787295844155546) (lf 900818886621462580) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 48934106505241) (lf 981902372551442508) (lf 48934106505241) (lf 48934106505241)) (node (lf 140753864851644) (lf 882796792335859750) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 7379472332187444281368) (lf 58827831877675) (lf 58827831877675)) (node (lf 125907571876035) (lf 8043744286519220420662) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 8634103167064992415834) (lf 15504023779) (lf 15504023779))) (node (node (lf 1204243) (lf 3277149) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 1026904284635758616) (lf 62126769446959) (lf 62126769446959)) (node (lf 129207314800843) (lf 8412724206189379584058) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458690218) (lf 91265370996744) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 88520954929301) (lf 94567060308012) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512780695877238806) (lf 1116987273641558060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107619411) (lf 109956800544840) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 747680007421476886) (lf 2023669) (lf 2023669))) (node (node (lf 2885984291) (lf 1080973870792310856) (lf 2885984291) (lf 2885984291)) (node (lf 35738356244511) (lf 963869282075836468) (lf 35738356244511) (lf 35738356244511)) (node (lf 1794139) (lf 1117015860944044108) (lf 1794139) (lf 1794139)) (node (lf 17249018097) (lf 909820590197129258) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 79791760533807327459983364) (lf 3391797) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053937981860438178) (lf 819738700702728216) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 113812943986883) (lf 9150593966940080570422) (lf 113812943986883) (lf 113812943986883)) (node (lf 1603338648727093284) (lf 9150621013826612281444) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 7748434236364146507923) (lf 3391851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 8486511163792654336024) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 8265042170506912530496) (lf 1695823) (lf 1695823)) (node (lf 62129856897071) (lf 107759119400968) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 120409073868947) (lf 98961147199499) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288719541) (lf 8634058105779951190060) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385237) (lf 1117002666804412488) (lf 5973385237) (lf 5973385237)) (node (lf 8121147479) (lf 882790195266093082) (lf 8121147479) (lf 8121147479))) (node (node (lf 55528894275619) (lf 128649974611979) (lf 55528894275619) (lf 55528894275619)) (node (lf 1581121) (lf 8634058110177997701172) (lf 1581121) (lf 1581121)) (node (lf 745557) (lf 1080981565829988436) (lf 745557) (lf 745557)) (node (lf 3547567) (lf 108863999901766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11610988677) (lf 3375425) (lf 11610988677) (lf 11610988677)) (node (lf 130303739125925) (lf 9150422813661565763608) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 900822185156345914) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214755541699262988326) (lf 1103490773510832196) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 810731505810817156) (lf 3424627) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691405331) (lf 810742496564248620) (lf 3691405331) (lf 3691405331)) (node (lf 14966972619) (lf 1008911876090396736) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994799) (lf 765688909446594572) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214846491) (lf 100061195714571) (lf 2214846491) (lf 2214846491)) (node (lf 16711622809) (lf 8855256909476329340980) (lf 16711622809) (lf 16711622809)) (node (lf 122609976533143) (lf 8634103157169387765832) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440295513) (lf 765702102512386084) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12148056197) (lf 131948912214023) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545760) (lf 864791189650931766) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321431) (lf 1117018059967332436) (lf 15101321431) (lf 15101321431)) (node (lf 3260687) (lf 891820485338775620) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 909835983359918150) (lf 155653)) (node (lf 125905692565637) (lf 981902375571374166) (lf 125905692565637) (lf 125905692565637)) (node (lf 4765294659) (lf 8633941017687197483062) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 1117021358502264916) (lf 14967038159) (lf 14967038159))) (node (node (lf 647215) (lf 3547567) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 8043645190834743672856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745223) (lf 8855337977568157040698) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720617126) (lf 16442523736) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 47832446984211) (lf 3449251) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550856883) (lf 819749695819005996) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125297862) (lf 1116998268757901376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 7453376395475658784780) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4228112411) (lf 1026920777309929483) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629402) (lf 8486340042399976734772) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108003719927611542) (lf 9150620998433449492552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754200477940) (lf 8781415882289246978086) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 873787397950718084) (lf 3277089) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637157) (lf 1053965465221333003) (lf 11879637157) (lf 11879637157)) (node (lf 55530236715075) (lf 1053942375476985910) (lf 55530236715075) (lf 55530236715075)) (node (lf 140752589668512) (lf 8634112172065223917654) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 5435957257) (lf 3211601) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 963853888912982040) (lf 11879702699) (lf 11879702699)) (node (lf 114362699792580) (lf 1053944574500307002) (lf 114362699792580) (lf 114362699792580)) (node (lf 1630363545429098538) (lf 82470351585288) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 48929945346069) (lf 1026904286984699928) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424759972) (lf 8265042159511796252716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132505178546321) (lf 8634085138372831739968) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153054011731837104) (lf 855765298966937620) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 15100813465) (lf 105558753935371) (lf 15100813465) (lf 15100813465)) (node (lf 12685107373) (lf 8486403092794760036404) (lf 12685107373) (lf 12685107373)) (node (lf 66526426865737) (lf 1080981565829988428) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577716415) (lf 8781559997477323096102) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 8264916047727113371672) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1026930679425286276) (lf 9150548930943806783542) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007363) (lf 9150639022727563657306) (lf 15504007363) (lf 15504007363))) (node (node (lf 5570224147) (lf 3342687) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 8043744270026546003992) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 128657491845314) (lf 8634103149472806371386) (lf 128657491845314) (lf 128657491845314)) (node (lf 15906726117) (lf 96764002959368) (lf 15906726117) (lf 15906726117))) (node (node (lf 87971199107220) (lf 981879285827190828) (lf 87971199107220) (lf 87971199107220)) (node (lf 105015642841255) (lf 1035922479140995116) (lf 105015642841255) (lf 105015642841255)) (node (lf 102157552558725185994768402) (lf 1035937872303718472) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023635) (lf 855766398478565398) (lf 2023635) (lf 2023635))) (node (node (lf 12013838499) (lf 117656804573260) (lf 12013838499) (lf 12013838499)) (node (lf 106115691405495) (lf 1053941275965423668) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909840411) (lf 1053968763756265548) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 891809489148756016) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 221195) (lf 3408183) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 9150404799263056248856) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023060679) (lf 8855491097756464660534) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008066820260004) (lf 9150639029324633423974) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460881) (lf 8634103130781108699160) (lf 12953460881) (lf 12953460881)) (node (lf 5302214727) (lf 105558754033728) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090855) (lf 114355115524104) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403094669) (lf 1026919677798285323) (lf 10403094669) (lf 10403094669)) (node (lf 106115288719513) (lf 8855446056262632734764) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106587207) (lf 8855401035659521736776) (lf 48934106587207) (lf 48934106587207)) (node (lf 2040055) (lf 7674638256163890004000) (lf 2040055) (lf 2040055))) (node (node (lf 10773132750418740527108) (lf 119855827861588) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926222913568) (lf 8855446060660679245876) (lf 175926222913568) (lf 175926222913568)) (node (lf 1567305452923551820) (lf 1053962166686400596) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3260681) (lf 114361558171728) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548883) (lf 3227927) (lf 999907975236354118) (lf 548883)) (node (lf 56628540137507) (lf 1053959969609433174) (lf 56628540137507) (lf 56628540137507)) (node (lf 13356277955) (lf 8043681236124437119030) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 8486484176279750525014) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695889) (lf 3342661) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488437388) (lf 8633941001194523066392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 981886979388571706) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 101165002031112) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824083) (lf 837764094328520748) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 8486466149786613104704) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 6493929535256949604372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6375858207) (lf 102259682131979) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559963) (lf 864790090139303988) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106603593) (lf 119852807913548) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754200461496) (lf 891813892429758502) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275492) (lf 1080990363466727526) (lf 101166882275492) (lf 101166882275492)) (node (lf 55531042054213) (lf 981884780365381686) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 9150666042126304673878) (lf 6913040483) (lf 6913040483))) (node (node (lf 10805715085) (lf 3277139) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 1035911484024651800) (lf 11745452199) (lf 11745452199)) (node (lf 13960290500) (lf 8265105217603160948794) (lf 13960290500) (lf 13960290500)) (node (lf 131407546245323) (lf 891800691847462920) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 18143619751945) (lf 810742499986800684) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424645268) (lf 963864884029259820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1080978823360086160) (lf 8634103152771341254720) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1153054011597390000) (lf 891794097059708948) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 106113677861009) (lf 109960223162440) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581245) (lf 981883680853688372) (lf 1581245) (lf 1581245)) (node (lf 53332287234073) (lf 1053962166686400588) (lf 53332287234073) (lf 53332287234073)) (node (lf 140753998954686) (lf 101166479114282) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 188423) (lf 3522861) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 7084360455804573614104) (lf 102815948431523) (lf 102815948431523)) (node (lf 47834058006599) (lf 8634058111277509328950) (lf 47834058006599) (lf 47834058006599)) (node (lf 8634112179769926238370) (lf 8855464099248444571744) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 8634040080386325397528) (lf 11879702701) (lf 11879702701)) (node (lf 44535388921869) (lf 8855491099955487916090) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 12348751880) (lf 15906676909) (lf 15906676909))) (node (node (lf 101165808427156) (lf 1035922481355735084) (lf 101165808427156) (lf 101165808427156)) (node (lf 135802505322647) (lf 8043744281021662281772) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569923) (lf 963880277192114248) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 936831191771381782) (lf 1728691) (lf 1728691))) (node (node (lf 15235080355) (lf 123151745384455) (lf 15235080355) (lf 15235080355)) (node (lf 12953575607) (lf 8265105214304626065460) (lf 12953575607) (lf 12953575607)) (node (lf 122610245001371) (lf 1117021358502264908) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 104465953390654) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9887652990688889487364) (lf 3391803) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351106279510458404) (lf 7896044216647034552344) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8486430125394151096454) (lf 864793388674187322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 134703462531080) (lf 1892455) (lf 1892455))) (node (node (lf 10268876947) (lf 3408241) (lf 10268876947) (lf 10268876947)) (node (lf 8855301943827497320592) (lf 8855473066865280729112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7449731143) (lf 1026926274868248640) (lf 7449731143) (lf 7449731143)) (node (lf 16175194343) (lf 130849266401288) (lf 16175194343) (lf 16175194343))) (node (node (lf 12684894349) (lf 1116991672695062580) (lf 12684894349) (lf 12684894349)) (node (lf 12953526453) (lf 8855464070661142249516) (lf 12953526453) (lf 12953526453)) (node (lf 48934106488855) (lf 8855419050058031251528) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 855771897110446112) (lf 2023655) (lf 2023655))) (node (node (lf 12148056227) (lf 123151745449995) (lf 12148056227) (lf 12148056227)) (node (lf 141300197744801) (lf 8855473082258443518004) (lf 141300197744801) (lf 141300197744801)) (node (lf 105784551419033653416149022) (lf 1035951066443415636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195149) (lf 130854232637544) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 1071965570348154950) (lf 1335429)) (node (lf 10847144912192639614982) (lf 1026940570868416602) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13624729795) (lf 8855337975369133785142) (lf 13624729795) (lf 13624729795)) (node (lf 6510223393) (lf 8412724221582542372950) (lf 6510223393) (lf 6510223393))) (node (node (lf 113261375783046) (lf 3260743) (lf 113261375783046) (lf 113261375783046)) (node (lf 4228259887) (lf 900803493995544600) (lf 4228259887) (lf 4228259887)) (node (lf 57729259970569) (lf 1053944574500241466) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 81369766199304) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 819738705199775878) (lf 117656804573195) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 169328347856916) (lf 864785691555921964) (lf 169328347856916) (lf 169328347856916)) (node (lf 101553310987325458780586000) (lf 8265123235300205346880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657386792661942320) (lf 675621314945531924) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 53330676293657) (lf 981886979388424203) (lf 53330676293657) (lf 53330676293657)) (node (lf 102816351084699) (lf 8412580087702768582708) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769431) (lf 128649974677580) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007277) (lf 999900283486847014) (lf 2007277) (lf 2007277)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 2483200005) (lf 2483200005)) (node (lf 12349472934) (lf 1117024658043895920) (lf 12349472934) (lf 12349472934)) (node (lf 97926090784102505085681668) (lf 1053942375477051446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024035) (lf 8855446081551400173658) (lf 6913024035) (lf 6913024035))) (node (node (lf 14027071633) (lf 3359063) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 963853888913047576) (lf 16040452263) (lf 16040452263)) (node (lf 99740291179273090748661770) (lf 8412697184591615311930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 90165859352584) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10330573015638421454868) (lf 900814492534374444) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 65424633159703) (lf 1035922479140929580) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 8855491103254022799424) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 720658409657204758) (lf 811059) (lf 811059))) (node (node (lf 1008911880453030032) (lf 1026930675263766600) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1564735) (lf 1053941275965358132) (lf 1564735) (lf 1564735)) (node (lf 103972048106303450790821912) (lf 1035951066443415628) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2105585) (lf 891806190613872682) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1368199) (lf 3260721) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 8264952076524132401176) (lf 129205167055019) (lf 129205167055019)) (node (lf 98531217785703672605851654) (lf 8486511180285328752694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727339076) (lf 9150666047623862812768) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 14161207443) (lf 3457383) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 8634058094784834912280) (lf 16174686383) (lf 16174686383)) (node (lf 44535388872717) (lf 900825484228100160) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 891820483057057800) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12550627475) (lf 900818890580885556) (lf 12550627475) (lf 12550627475)) (node (lf 9076626847213796245654) (lf 9150548925446248644652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5704933445) (lf 1035937872303784008) (lf 5704933445) (lf 5704933445)) (node (lf 2007221) (lf 765696606027989018) (lf 2007221) (lf 2007221))) (node (node (lf 1351717) (lf 125351037075467) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 9150548929844295155764) (lf 12819325103) (lf 12819325103)) (node (lf 122060489179290) (lf 1026938369496236116) (lf 122060489179290) (lf 122060489179290)) (node (lf 3449251) (lf 107764488405060) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9731940485) (lf 3244351) (lf 9731940485) (lf 9731940485)) (node (lf 103915728511147) (lf 8486340027006813945880) (lf 103915728511147) (lf 103915728511147)) (node (lf 1646665) (lf 8412580091001303466042) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 134702523793446) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12147957909) (lf 3539313) (lf 12147957909) (lf 12147957909)) (node (lf 3557187619) (lf 9150666008041444212760) (lf 3557187619) (lf 3557187619)) (node (lf 14966989007) (lf 1116998268757835840) (lf 14966989007) (lf 14966989007)) (node (lf 16175194287) (lf 7453232280287582666764) (lf 16175194287) (lf 16175194287))) (node (node (lf 103364831690892) (lf 100060658843659) (lf 103364831690892) (lf 103364831690892)) (node (lf 16711622837) (lf 819754093328646196) (lf 16711622837) (lf 16711622837)) (node (lf 103367511405016791359471638) (lf 8855446071655795523656) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781943) (lf 8781587015776552484896) (lf 16577781943) (lf 16577781943))) (node (node (lf 12148121765) (lf 126452897726548) (lf 12148121765) (lf 12148121765)) (node (lf 141300197630113) (lf 8264979114614571089974) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025195727) (lf 1035953265466703956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162383) (lf 104460584681534) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3293467) (lf 122052770775128) (lf 1597575)) (node (lf 15503581351) (lf 1053962166686400523) (lf 15503581351) (lf 15503581351)) (node (lf 15235375299) (lf 981884780365316150) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 9150593984532266614870) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 3288473613) (lf 3195211) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 8633977029991542095896) (lf 7449468971) (lf 7449468971)) (node (lf 57730333745161) (lf 981886979388637242) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 882787994900283400) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 963870385950048390) (lf 83571944030232) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 99517816152213) (lf 8265006130714777223212) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595529) (lf 8855419045659984740416) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 720657311219318804) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10625756967207516225552) (lf 105562176585792) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 846779546229620890) (lf 900818887158333492) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526426882073) (lf 1008923970718318668) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248936127) (lf 7453376409769309945894) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 11074117765) (lf 3162411) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 774702703892070424) (lf 58827831894059) (lf 58827831894059)) (node (lf 125907571875973) (lf 8265105215404137693238) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772459235) (lf 8855464095949909688410) (lf 15772459235) (lf 15772459235))) (node (node (lf 1543675923) (lf 3162463) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 1035911484024717336) (lf 35737416605713) (lf 35737416605713)) (node (lf 129207314768067) (lf 8486511182484352008250) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458493610) (lf 891806189405683720) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 101715094462613) (lf 94563100622859) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091763) (lf 963864884029325356) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839151171) (lf 963880277192048712) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 792716003695263766) (lf 2007267) (lf 2007267))) (node (node (lf 2886000675) (lf 1117002667811340360) (lf 2886000675) (lf 2886000675)) (node (lf 35738356211759) (lf 981883680853753908) (lf 35738356211759) (lf 35738356211759)) (node (lf 6376087627) (lf 1035953265466703948) (lf 6376087627) (lf 6376087627)) (node (lf 17249018081) (lf 93465468403754) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740205138888510980100) (lf 3424565) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053944579064430763) (lf 7896026202248525037592) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 118210990497987) (lf 8486529194683838267446) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307497681093) (lf 8855491123045232099428) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1220629) (lf 3441003) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 8634085116382599184408) (lf 16174686381) (lf 16174686381)) (node (lf 5436465227) (lf 8412616123096857378880) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833871) (lf 936857579513495560) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 119859250946194) (lf 98965106884660) (lf 119859250946194) (lf 119859250946194)) (node (lf 12416639157) (lf 8855419034664868462636) (lf 12416639157) (lf 12416639157)) (node (lf 48933972254741) (lf 8043744296414825070664) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 84669375381530) (lf 8121147447) (lf 8121147447))) (node (node (lf 29140078338053) (lf 131950455947340) (lf 29140078338053) (lf 29140078338053)) (node (lf 35738356162593) (lf 8855419039062914973748) (lf 35738356162593) (lf 35738356162593)) (node (lf 745549) (lf 1117010363385823316) (lf 745549) (lf 745549)) (node (lf 3383707) (lf 108864000032838) (lf 3383707) (lf 3383707)))) (node (node (node (lf 94567664820356) (lf 3408193) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318390243469) (lf 7379562404179991855128) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 900822185693216826) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846534) (lf 134703328460868) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 8043591158634331406380) (lf 12282405043) (lf 12282405043)) (node (lf 16040714443) (lf 1026926274868314176) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 792710506137124876) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214846487) (lf 963870384875814966) (lf 2214846487) (lf 2214846487)) (node (lf 9150449853405433594008) (lf 7379535397975390371892) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 135804653068439) (lf 8855464086054305038408) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264484952) (lf 792723700276658212) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15369412773) (lf 131950455947348) (lf 15369412773) (lf 15369412773)) (node (lf 9445602264933595480224) (lf 7896071254737473241142) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101321423) (lf 1053968763756265556) (lf 15101321423) (lf 15101321423)) (node (lf 3293455) (lf 936856480538820676) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 8781560015069509140550) (lf 286725)) (node (lf 125906229436549) (lf 1026938371845161046) (lf 125906229436549) (lf 125906229436549)) (node (lf 5033730115) (lf 8855301946572114755638) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973774) (lf 1117024657037197396) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 81605370723245044590002182) (lf 3178821) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 8265006119719660945432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166964745) (lf 9150485882748046737466) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870067985174806694) (lf 891789696731021320) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84022336846697872777953286) (lf 3473785) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 8043600165833586163756) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 8043744292016778559552) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 909804097522712588) (lf 1974385) (lf 1974385))) (node (node (lf 6375596059) (lf 1080963975187660854) (lf 6375596059) (lf 6375596059)) (node (lf 1414162721943142426) (lf 8855274923874838855732) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108007568553853078) (lf 8855491107652069310536) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284664) (lf 828759099599880230) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 872488965) (lf 3326241) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 1117015861950873696) (lf 12416508069) (lf 12416508069)) (node (lf 55531042021443) (lf 1080963973643862070) (lf 55531042021443) (lf 55531042021443)) (node (lf 1153045214564843680) (lf 8855473100950141190230) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 3288604689) (lf 3244369) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 981868287690899480) (lf 11879702695) (lf 11879702695)) (node (lf 114362699792580) (lf 1080966172667183162) (lf 114362699792580) (lf 114362699792580)) (node (lf 1630363545428901930) (lf 891797393312530440) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 18143619768329) (lf 1053925884748972056) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424759956) (lf 8486403088396713525292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353681) (lf 8855446067257749012544) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919390896) (lf 7305793440084505690132) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12953329809) (lf 963875882433953856) (lf 12953329809) (lf 12953329809)) (node (lf 1548475) (lf 8855337974269622157364) (lf 1548475) (lf 1548475)) (node (lf 48933972287513) (lf 1008926169741606988) (lf 48933972287513) (lf 48933972287513)) (node (lf 16040845503) (lf 91266445148198) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 882795696851353733) (lf 3391789) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 90068884532267569981440010) (lf 8412490000317058220056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125357547602052) (lf 8265123229802647207990) (lf 125357547602052) (lf 125357547602052)) (node (lf 15504007331) (lf 9150666044325327929434) (lf 15504007331) (lf 15504007331))) (node (node (lf 5570256915) (lf 3375461) (lf 5570256915) (lf 5570256915)) (node (lf 11216124835161333678124) (lf 8265105198911463276568) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1053962173398212802) (lf 8855464078357723643962) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726061) (lf 107764488110088) (lf 15906726061) (lf 15906726061))) (node (node (lf 828750302635278484) (lf 981879282806915083) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015642841239) (lf 1053936877918912556) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698602707) (lf 1053952271081635912) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 882787996242837526) (lf 2023603) (lf 2023603))) (node (node (lf 15235063971) (lf 119852807847943) (lf 15235063971) (lf 15235063971)) (node (lf 106115691405487) (lf 1080962874132299828) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765570287405265141786) (lf 1080990361923141708) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162371) (lf 891809490222497840) (lf 3162371) (lf 3162371)))) (node (node (node (lf 352267) (lf 3424567) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 7084387477402337886232) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023044291) (lf 9150639002936354357302) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099004218327990436) (lf 9150666050922397696102) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 46732801122309) (lf 3309935) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174817457) (lf 8855464059666025971736) (lf 16174817457) (lf 16174817457)) (node (lf 6375989323) (lf 963875879145537600) (lf 6375989323) (lf 6375989323)) (node (lf 16175194347) (lf 114356189265928) (lf 16175194347) (lf 16175194347))) (node (node (lf 12684845205) (lf 1035926879402246196) (lf 12684845205) (lf 12684845205)) (node (lf 136902151184567) (lf 9150593961442522431532) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232775721031) (lf 9150548940839411433544) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 8781442900588476366880) (lf 16712130791) (lf 16712130791))) (node (node (lf 10773348927599370608674) (lf 119852807913483) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115691421881) (lf 9150593965840568942644) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826911) (lf 1080983764853276756) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 122058139484248) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 108858631192646) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1080981567373705302) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 8265042165009354391606) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 8634058128869695373398) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1433735) (lf 3162439) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 8855301930079440338968) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 1008908577555447866) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642343) (lf 882786895388639240) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (node (lf 6863008549520194945170) (lf 8043618180232095678508) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192781) (lf 8634040102376557953088) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 828744804740546580) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1318945) (lf 102260219002891) (lf 1318945) (lf 1318945)) (node (lf 105015911276715) (lf 7896071253637961613364) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882133) (lf 123151745450060) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105589) (lf 909828290939273254) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275492) (lf 1117019160485757030) (lf 101166882275492) (lf 101166882275492)) (node (lf 55530236715013) (lf 1008906378532257846) (lf 55530236715013) (lf 55530236715013)) (node (lf 7181475939) (lf 8412724223781565628506) (lf 7181475939) (lf 7181475939))) (node (node (lf 11879456909) (lf 3342675) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 1053925882802569240) (lf 12819226795) (lf 12819226795)) (node (lf 1663051) (lf 8634040099078023069754) (lf 1663051) (lf 1663051)) (node (lf 131407546245291) (lf 87966836064264) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 48930482233365) (lf 810742494416699403) (lf 48930482233365) (lf 48930482233365)) (node (lf 1499191) (lf 981879282807177260) (lf 1499191) (lf 1499191)) (node (lf 1080987069898670224) (lf 8855464081656258527296) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974947) (lf 81370840498196) (lf 974947) (lf 974947))) (node (node (lf 123705863905425) (lf 963880280480464968) (lf 123705863905425) (lf 123705863905425)) (node (lf 12685058221) (lf 1008905279020564532) (lf 12685058221) (lf 12685058221)) (node (lf 66526963769369) (lf 1080983764853276748) (lf 66526963769369) (lf 66526963769369)) (node (lf 140753462083774) (lf 1071957877793341482) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 319495) (lf 3178801) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 810731500911099928) (lf 129204227498147) (lf 129204227498147)) (node (lf 56630687899719) (lf 8855419040162426601526) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 8855473106447699329120) (lf 1876069) (lf 1876069))) (node (node (lf 14161191059) (lf 3539301) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 8855401009271242670104) (lf 106114751783085) (lf 106114751783085)) (node (lf 5167996997) (lf 9150639005135377612858) (lf 5167996997) (lf 5167996997)) (node (lf 1080994218402152620) (lf 12348882952) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1269787) (lf 1053936877918584843) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 8265105209906579554348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569875) (lf 981894675970031688) (lf 14698569875) (lf 14698569875)) (node (lf 1108019663920054450) (lf 936831192845123606) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013887651) (lf 123154362794060) (lf 12013887651) (lf 12013887651)) (node (lf 12953575599) (lf 8412679166894570913844) (lf 12953575599) (lf 12953575599)) (node (lf 120410684874907) (lf 1117024657037197388) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 104465953521726) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9887797105876965343236) (lf 3440955) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1351106279510458380) (lf 8043618169236979400728) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8486466154191170060422) (lf 7896071256936496496698) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029942616135) (lf 16442392584) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 99516071190675) (lf 3441009) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 9150620972045170425880) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 1035933474257207360) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058063) (lf 122052770775048) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12684796045) (lf 837769590141796363) (lf 12684796045) (lf 12684796045)) (node (lf 106115288703129) (lf 9150611975841031946284) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232641372183) (lf 9150566955237920948296) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 882793493800976416) (lf 2023639) (lf 2023639))) (node (node (lf 15369281699) (lf 125351037140999) (lf 15369281699) (lf 15369281699)) (node (lf 106115557171377) (lf 837769591349788726) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913153249393756454942) (lf 1053965465221333076) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244301) (lf 882809986475393086) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 111057654448202) (lf 1597573)) (node (lf 12282290339) (lf 1026940568519524363) (lf 12282290339) (lf 12282290339)) (node (lf 14161600707) (lf 9150485880549023481910) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 8486511197877514797142) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1187857) (lf 3293511) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 7896107267041817853976) (lf 7449485359) (lf 7449485359)) (node (lf 57730333810761) (lf 1080966172667117626) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454227529) (lf 81370839941128) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 963853893275631750) (lf 774702707851493400) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1387137825643986964) (lf 864785692092792876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 101553901283135817486237712) (lf 8412697187890150195264) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792259289136) (lf 6493974571253223391252) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 53330676293649) (lf 1026922976333217803) (lf 53330676293649) (lf 53330676293649)) (node (lf 855787295844221098) (lf 8486367063997741006900) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287348761) (lf 131948912214092) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007229) (lf 101166210678822) (lf 2007229) (lf 2007229)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 4630683653) (lf 4630683653)) (node (lf 12349472932) (lf 6862963498122637312024) (lf 12349472932) (lf 12349472932)) (node (lf 97926681079912863791333380) (lf 1080963973643927606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181459523) (lf 9150593986731289870426) (lf 7181459523) (lf 7181459523))) (node (node (lf 14027202705) (lf 3277145) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 981868287690965016) (lf 16040583343) (lf 16040583343)) (node (lf 99740291233317385788735498) (lf 8855419042361449857082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 101166210138120) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10330573011789929414664) (lf 900814488306286603) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578662) (lf 1053936877918847020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839167571) (lf 9150639008433912496192) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 720658410730946582) (lf 679987) (lf 679987))) (node (node (lf 1335331) (lf 1035937874518523976) (lf 1335331) (lf 1335331)) (node (lf 35738356244535) (lf 1080962874132234292) (lf 35738356244535) (lf 35738356244535)) (node (lf 103972048137830297584074776) (lf 1053965465221333068) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2105569) (lf 891806191687614506) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1630343) (lf 3309873) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 8855247886883911794712) (lf 129205167022243) (lf 129205167022243)) (node (lf 98531217821732469624815622) (lf 8634085132875273601078) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603338648727339044) (lf 8634112179761805312100) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 12013756563) (lf 3178857) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 9150566928849641881624) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436448781) (lf 7896107289032050409536) (lf 5436448781) (lf 5436448781)) (node (lf 62129856929839) (lf 936856480001851400) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14698111123) (lf 900818886352863243) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651826838) (lf 8265123224305089069100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5704933397) (lf 1053952271081701448) (lf 5704933397) (lf 5704933397)) (node (lf 2023543) (lf 101165405241370) (lf 2023543) (lf 2023543))) (node (node (lf 29140078338083) (lf 126452897726540) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819292335) (lf 8265123228703135580212) (lf 12819292335) (lf 12819292335)) (node (lf 120410617757850) (lf 1035945568885194836) (lf 120410617757850) (lf 120410617757850)) (node (lf 3482023) (lf 1071964475802632260) (lf 3482023) (lf 3482023)))) (node (node (node (lf 95117487743109) (lf 3309887) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 8633913979596758794264) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 8633941019886220738618) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798918) (lf 16443179096) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 99516071190661) (lf 3359091) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959873587) (lf 7379508371979579588652) (lf 3959873587) (lf 3959873587)) (node (lf 16040730831) (lf 963875879145603136) (lf 16040730831) (lf 16040730831)) (node (lf 16040943847) (lf 747674509863337996) (lf 16040943847) (lf 16040943847))) (node (node (lf 103364428988556) (lf 100061195714567) (lf 103364428988556) (lf 103364428988556)) (node (lf 12953526425) (lf 819754093865517108) (lf 12953526425) (lf 12953526425)) (node (lf 122609976631447) (lf 9150593976835685220424) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 87967910264864) (lf 16577650871) (lf 16577650871))) (node (node (lf 11611185285) (lf 126450682986507) (lf 11611185285) (lf 11611185285)) (node (lf 7121298999747529801888) (lf 7379562420672666271798) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101321435) (lf 1053967664244621396) (lf 15101321435) (lf 15101321435)) (node (lf 3211535) (lf 7674737355146901635140) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335443) (lf 3178785) (lf 130849266532440) (lf 1335443)) (node (lf 15503646887) (lf 1080983766396960858) (lf 15503646887) (lf 15503646887)) (node (lf 8338874188302428700867) (lf 1008906378532192310) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345375905) (lf 8486529212276024311894) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 5435957261) (lf 3244363) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 8855337958876459368472) (lf 4228243495) (lf 4228243495)) (node (lf 99135754527527676485877828) (lf 1008908577555513402) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925227) (lf 891795194289242120) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 83571944095768) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 900814488574951468) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353743) (lf 9150566950839874437184) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057660081) (lf 828753600833699860) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87046201075363972919787536) (lf 105558217064459) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 855786745484361882) (lf 7896107282434980642868) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287332425) (lf 1026938369496236108) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248805055) (lf 891803991590617126) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (node (lf 58827831861283) (lf 774702704428941336) (lf 58827831861283) (lf 58827831861283)) (node (lf 125357748953282) (lf 8412679167994082541622) (lf 125357748953282) (lf 125357748953282)) (node (lf 15369789635) (lf 9150612001129799385178) (lf 15369789635) (lf 15369789635))) (node (node (lf 1812111379) (lf 3244383) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 1053925882802634776) (lf 62126769446957) (lf 62126769446957)) (node (lf 119860593516738) (lf 8634085135074296856634) (lf 119860593516738) (lf 119860593516738)) (node (lf 1062978719843958954) (lf 93464394285064) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 101715631349911) (lf 94567060373548) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957927) (lf 981879282807242796) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151123) (lf 981894675969966152) (lf 5839151123) (lf 5839151123)) (node (lf 2007251) (lf 101165136805910) (lf 2007251) (lf 2007251))) (node (node (lf 3422904355) (lf 5637767175) (lf 3422904355) (lf 3422904355)) (node (lf 35738356211743) (lf 1008905279020630068) (lf 35738356211743) (lf 35738356211743)) (node (lf 6107586635) (lf 1053967664244621388) (lf 6107586635) (lf 6107586635)) (node (lf 17249018049) (lf 101166881636400) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740205143286557491204) (lf 3473717) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053944578930204834) (lf 8264961083723387158552) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 127007083520195) (lf 8634103147273783115830) (lf 127007083520195) (lf 127007083520195)) (node (lf 125909316706469) (lf 9150639028225121796196) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 29138736029715) (lf 3457387) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766673) (lf 8855446045267516456984) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465223) (lf 8486403099391829803072) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 108857557303304) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805797013) (lf 98961684070411) (lf 10805797013) (lf 10805797013)) (node (lf 101717107974297) (lf 9150566939844758159404) (lf 101717107974297) (lf 101717107974297)) (node (lf 5704818709) (lf 8265105225299742343240) (lf 5704818709) (lf 5704818709)) (node (lf 7986798679) (lf 828753601639006240) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894341157) (lf 136348502523980) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028272) (lf 9150566944242804670516) (lf 175926223028272) (lf 175926223028272)) (node (lf 794709) (lf 1008926169741606996) (lf 794709) (lf 794709)) (node (lf 3178761) (lf 1071965575314260038) (lf 3178761) (lf 3178761)))) (node (node (node (lf 253969) (lf 3440961) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 864774696439644184) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852103) (lf 8043681238323460374586) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720846502) (lf 134703328591940) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 47830433718291) (lf 3375481) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550840499) (lf 8486313016404165951532) (lf 12550840499) (lf 12550840499)) (node (lf 14966972615) (lf 1035933474257272896) (lf 14966972615) (lf 14966972615)) (node (lf 16040943791) (lf 936849886958714892) (lf 16040943791) (lf 16040943791))) (node (node (lf 4228128799) (lf 981884783385329718) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 837768491838160948) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 9150611991234194735176) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 206716307161192) (lf 891802892078989348) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 15369281669) (lf 131948912214027) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933327044768) (lf 8043645207327418089526) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 122610245099727) (lf 1080990361923141716) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326223) (lf 936856481612562500) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p34802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x198e3a986628cd71d4c33546678ea6199a334c7530cd10c9e3aa8326865b1d5419643258eaa0c923c5c7510f151e263a8878888df015c237447180ae11c2235c05708d5459e3b38784a0c71d54831505d882a4172812c055204945963db879aa2c70adc88651618266066a86cc053027643628afc065017e0542030c617093201828aec6490049456e064811580a60452875c27110be212e479884aa18b0a5405383dd058920fe875883ea0b3186c82c447380ae11ca459c6e710871ed43d7481b9086206a43ac0b50a5920de14f8185070243141ffc3c3106e23f443a43f787fe1e4c1fb4815921a205241cc00f116620e28acc023088d1fee08680da8427013c10940878ff6021a8abc0b709e602528aac0b722a713d404a51518042111a8a7c2d30129453616a8094900f2394403419987ba06628a5c5210e5945260588178a28f223c3ef514591ea221444183e4a2870da41a848d38cee23e4469489d921e22728a0c2a5012944fe059809485c70b8c04a50e7810e439c084419f891e1452030c061220a067a89ec4fb098544ee1998006a273009c03847ff8ffe021a3fac0870fea24343ef805ca26f1a8425b51358fc6229a899c7f5010d44c617383fca193432410948f9922223e439c5129809644a2897c7e310a544b6050912b80960182894c02b00b143b609380a10526001a872c04b21c9435e025802d092a016a408c60f0a31001e0258811118620e4108800b000e435a408c04b0fce204487650dd901a2062445c00f010e43743e448459186211243bc8fd1115207643b88c310391fde3fb8086a24f0aac39151258052012c050805b100603a2891d11d07c94486025809900da016c88fc7e30fdd0906033824090db2444436484391ca210a88ec90310fd446e422800f1167230c3e747d98fb222ca45cc9111171240e48289028ffb1ff404348b1922222c2435c2f306291f761ef87dd10d544661128350a22f42dc189511583560ff2889c2f3062544462d48c34a21f1a2c81d48039006243c3f0510d89ee0252885c2b90469442602983430229440e1799102907b243441e510791fa20da882c8230fc723f43f15103862607341c25101922621aa87fd0b70efd43f685c877e8fdb243c3f6484f909e0b22866c739219a231a877c067009e06f48778243106a43ee487883ea1f306ac20050f7807a43d6058807ca1e7013c87750f189e2130a3fcc7f9010d224e47e8892a1df06f410950ed80b2001408350eb921e2142874c4f10129215e42b8086901b23f440650e7901a23f43fc48578ff6203c08347d18fa2215a404c90d1011439602c88f1810e23c43ef50e391ca206a869c4a1088520ce8698832a1c3060c08350df921a20ca40bc90f102d223e486888ea1bb243c3fb50db903e066a86cc0c90229435e083805921ab2024869c90d0fbd434641090cf921e200a866c91311ed432e0d5862691b7244446d50c99072021c3e887fca18f0abc12e50c5837a0842861c0d102b94306162884f810e213c478c90d0fe91f5e3eb88f0a17f179c31350ab83fa41ea434c7b50dda1eaa3edc7db10d10736855886a8397072c0e6874e8fb31f64484509fa13e21aa85ec2f321771e0485cc315216f240442dc91110b542ce3aa90b2a16b149404a47d592061f5443f83de8ae31d7c2278570a1670bf419350b181ba0c521b3c76b0ea21efc1b387888f0f1d443dd87868f0b1d443dd878490f7417c01247dd8fba21ea857c3e1067242b643d88639226218a42ec85d07c21f5443f50ab92262162854c2f10629429e0818338a14b2d842ef8b4291f723ec39c50a38eca1eaa850c5fd2125204e3ec8812a13f244c47f509d8a4e18a284dc7510f0942660d58628916b244c45a509787320e6c185825aa12b241442e509385d60b5c04a5091803e0084326508f83a20ac412d508d8e7a4102845c2af04b14226161819307c9421e156825a8a8714e42a18533886a003c443890d0f8d14a6294808d0a65421600980210881420e1cc839d03864206157825aa0ff0eac1d08b0a8b0f10542c3507d89f21054263507b8eaa0db41d48324a0ef41dc83cd0790d121a546e450799b9e1a2c6e350779b8637043478dbca0eb324464c8695192d41ce8398ee509023b7a3c6c7bd0f1941ce8348ee7090a3b72000c00700020a4c10982c9106624344275071874a0e72837c4ff0af6181a439c90d10e541b63dc906b87561e6a834c49708fe3b8a833c05708da1dcc23550658012001400084df08fe15b42298109112a203e472880ea0c70e8c17f8324a0c30244012505f838a071c3a7505d80ae13e4235505b8a06025282cc4f50c0d415e3df878ca0ab1d9c3c548bd921a22f2829c7510eca1e22828c0b305d9413e28a888f121a228a2c3c4f9097d16062c387450b01187e30f879aa09b18643cd504b8eaa07f43355049881e4112823c4f300ae1284206846ca08b13c425f50438a92152c3a6873f064a07ce10381f3004941061d6879aa07f0ac412e503d8392096281dc77f0cae40e648088c99222232281bc74d0e8a0da410f8354a06b033c06c8172a067146c2918094a0631d6c2ce8780a05f40bc6f8858f1c3540be2ca85a11bb540b63ae8780a0571e043988312a0530afc38b502785ee0edc1c1502583920ab41115023857e09b2810c50d0a2236ea24fc44f093d) (ReplayFast.packedGroup 6 0x200e40180eaa543035c0ae529f8f921f82486c059121a1f82873c04d21cd4a760228024a5371edc3d452998ed24a5e3de909aa52b1914949c7750e9d20fe14882c5107e0902948c29103760994121528f89da19bc22a528d81a20472945c4ff08e149c627c9270a5130bf41d88326a50f0e4c15783d8a50b0e4c845427f84fe4a0e057807ca50310048db8628a4ff18b432b527d86f2415a93dc0f5064d49e60fa8324a4ef1efc3cd52758a8e174a939c6c30f3549c620a846c88931b24396443f887e005c224526f881e1102936c861062549ae3a58668a4d3080c195526786de0cb2932c5ab0f01498e3bb8588a4c31f0c1738724a4bf0ea40fe832ca4bb1f043cd525b8f82148431452598e92199433180450822110292bc3a90f3549561d48326a4a7094483852518c7a1ae2927c1ab07f549363bb81110b05492e0ac85d2a4931e643c98722a48f1f0c1738400a48b2224452524392021e02920c7c30f3548fe320863f00491a9e3a285d085c701a403386a685a30b44171523d874a1e6a91dd22f0c4d48e637a86f3246f025491785270c4d48d637a8094a4671e04918d11d07c148be0d4809493ef063c313426f857e09ba4ecc9f713b148b615b870493ef178c4fb522b83fa0c92914c3b507c1489e12886baa44b09441cb522385e60e1a910c1c304b5487e03480672429487648188dca4370b641fc52198f4a0e6290bc4f50a4e025290ac62f0d51484e27e8704a42302b404a520f87020f0a906c7ed1121454e05a9152a417190c35c5209805a11f422a914700b5481e23e84871f854816155871d240713dc38252018bfe47fe2a385d0a35f01b48d7819a820f06241998106a3fb151c2f985d0a3f7053408a51ab881a15ec8d551f9813e00cc26a8070a35b1b148d651f7807e01f28fac3eb036947ce8dc8232a2bb192c8ae51f1819215ec08b51ef8ee21ea220cc5fb0c41105e20c84170e9d47b61d88324a3d720c43e743f5a24a11021f8c3f507e21e6a8f4c4f308d9479e13f807ca3cb1bcc3d451e380ae02528f0c7430f11477e17e8324a3bb13fc23951db89c223528ecc03b00f9475e30d81b4a3ab1dbc3db85fb0f59474e013848f09aa474602d91cfa23e01ba8e6d0ad07bd472e37e87a8a1b7202486d51c98c7a198a8e3c6c30dce1af28bfc299037a019c02787f90ffa441c422917ea38b014c04a51c38e421c7c3cd51c1853a1fe28dfc0b30a5614b438f861ea37b1ee43d551bb87020a6c40a883d02a2002c12351b9815e00f413e807c82a30e040c28150a36f0aa48aa50698376090c83481e8a36b101422951b38dd202528d8c0c90239458e0299162a35f1fb4410505b856e416a8d6c63d0d7d46ae27f846aa35320540a951338fc62014406913300b5469e1798382a34b444c0e68382a34713540374f059e0a19cc78351a189e611aa8cfc31310b621f41ef519d8c2e066a8cdc109101e1f328ccc4f30a55465e2068440a32b1f948c9c8250335464688180e8a31f04244048800a31b235486d518b81e207b401251898aba03aa8c3c79f0f35437608490dd02a545d68ba83d8a30b03ac8c1c8070f994606206847291fb028c13388fca2ff0844123832f06fe0f628bec5bb02a545ee1bf8150a2f31f8c02e50ef8146126487751778e7221628bac2b70f5145ce2028454a2e313cc239516f8ede1ea28b6c6c7050945ae316903a850f140404a4283850e1e641415169914614528abc0ad00f944e600f80d3064e082289bc2b7012944ce075858d0211449620984110e9d44860c388d4a1df1c342718516a1db1ecc82950e187b20adc864c7b70ede17ec3d45069905a2102489c0b50a5524461ab8116921f010407d490d8fda01b2482c12721c10d5e3bb8350869f0d3c3a3835691fb009c0364061809601822a1c04f219115062a08542906f013c41b419f814a067a408c4e1102123ee034913691ef02fc89248f380c64482474c05722ad239e0be90ec91cb018c89c48e3853243ba46fc49920d10176025805c80b3012c02c405f8096017a02dc04b00b5054603281508423013c108407180c601c2039c06300e5090e033824282a701940a9445780a2115a22ac05108a901b6031806c896b01a425a445380a2114a22cc05108b10856027821482130134084410b809a042a083c04d020d12ce03484b280df018c037424780ce091a25bc069096d0916033824491b3241447d4867920a219a465c9051195211e48888468f9723f43e5482d91fa20b2402c8fd1009235648691328f8f24343e3489b921a238a442c90d1135220e442888290c32214430484d910a2132468c8f311bd233647988d4913323cc44c48c591e6233239cc9130e71230e48988d890f3244c468454590f21512460c87911d122ee43c88c4915721e4455488d90f2223245bc8c311cd20c646188308bcb23942f247d391ca1f4a457c8e5118122b647288b6904b239441247c9921e1f22444c90f111120ae487882a8e7323dc39c45e5917617922a2c8af0a891f4e4568544801f1f4c00747cf8f9e003a3e6c7cd001d1f2e3e5800e8f931f2400747c78f8e003a870c0c3009a43828afc17b22bd1e363a8878ca0ab1d4482a50578ea2415a332c7530cc90ca63aa832886571d54195422380aa088a236c05708d9046e029811a823b014c08e411980a6046208bc053022d)) (q (ReplayFast.packedGroup 6 0x19cc04d806300a63a8c0be808f00360a4c22682671d7e0e9c12c444d8e0e01244a6884f277e11329f0ce6f00ae3b7c23a879b1dd64ee423d8ed8a7bf004497790f51cdb1b2c3cd4e6b80ae39bc73684791cd53b1602b8ec51d82121476149a78eba43fc8544943941e269c15f8942888b0074008875308893bbe02b8ee11dd21214777444d889a250a9eec159060a0e629ecc9d3138210ac4f8538f8ee24e3a9ebd3d70902426c51389eb0b4a4f649e993db9db211ec77553d98902426c51389eb0b4a4f5c23a801d00221104244847d20014f5e240909b144e015c9e989eb0b4a3b7c7fc93d5892a403a805c90110b642a2793cf270932126c8074f27a01212748054e8f80ae3a3c74884751e56124c9e88f269e53163448f4e8f88ea3a3c23e8487003a00442208f289d1f3a5423c8e8f27a711d49e8c01d002211029e7c5cd26e14f3639c88fea78b04a42b68920a77b063c0a244818c124f1484d8481277a11d49cb8ee4a79718ec33253c98e921d0c2c253c7853e44ea9e2c48108ea015c9e293c7093a4e5c80453c788ea024404480570a56402a9a2c7c326894f1624384750912024404484810a56406a342c85b06311a0634287430d014f0e9e1849d090e3f729e1cfdb09123fa29ddc475272d12069dd849b0932120402b900ea783049c78953bf8ee64e229ddd09b27764ef62d5859f14014eee24080571dbd1206241848108fe3baa9dcc01d00221b2422153918eda4e42975c18325d54ede00c936902b90ee61dc8382a76b216c189465b83be196a9d9c6c309814ec63648662a75f00b402d843711121f829d6c5370ae14eae2ef89aca41b483403753a98d9a41b29d3c6cd0f354e9602b84aaa33f0bc48cf5209880a48229d1d17706254e8698e927ea25f44bc164539f8b3e247a79dc05500a63aec79d81271ec1426e3b2909aa73b3aac029939b9d9a04a474d4f1982423a6a750cea1024e04b47874ea19e32048c7994e939d4204847495399875a06d29cbc091011214aa9cac3a702b205ca9c9c85b06293db61998f6c9e23049c0968f10a723015c02a86ed0d094e3e02a805307a60c141ac526b8d9a080c9358324a71b015402982fd06a94e2e49185df123d4e2602b8055270f18ec34140098fca225424184530012016a857c183030a42ba856d0ad07c14e163a4874d03a54e0e06b80cd02e54e06130825b26ff0c149bec3a507314dee202847908a54de60dc82a1042545e628a9179114d4dde26e84c9096610d443b889ea6eb140423651e58f6a47929b9c6f90c8619f29b8c40f097d4dbe300811ca6db1dc43d5536b8b9605729b4c3a70f350f0e0c682a307854d9e026818b0ff94d962a488c1883a1d3a09dc13b022d1cae2e685868e4f1c9c3c8872a907719d403486a1037a150c10988e310760b0446086e0a6c706549b0d2310f054d7e65385e3192d4d7631092af20654d6e04a922f01624d661d9935582ea05e4065815ca69f4d4c9a790c923fa13f49aa535789fa1acc20e84c0a6ab475486482b70bf61edc97b92af245d4d4e9a985dd0bb6365a9a9cde726a3178c6d7534f8eb6376c9a6c5e31b494d2e1b183faa69324044648654a68f18bc3198dbca68b0e843cd53438dda4d063b687a8a67f1d643be533d8eee1d3a835c7c520d545c6254917109594cee3b5836b0f114ce621693378c5e195299ac7770b054cce1af9288a6031dc41e69300a66310ac34c8654862f1a5499888c50cae1cbc39a877f216e0c5a998c85f120e0c5c398877ea22b1e643c89114a3b31e640ba91d902e54cbe31d8662a65b1994331804524dd4cae3bb857ea6531b4c31986a2a64f10ec21e8024a64b0dcc0a4515180264542477cf831f1e1a847cc48cb919623ba991c7670f7d4c863b68788a63f18bc32b931da4da233a98dc1f505054c660fa832c90d31db44345317876a1eaa98ac3a906494c4e0d88400a6231b243cd530f83be444a986c46509514c2e2d480e521754c26462885ea60f425488953059202216c88953038c5e195a853c763214d4c063dc87aca5ff08ec1c386a510e3234443847db86721f6c3bf52fb8eba4bea97ec7b903624bda97dc3390f021f6e3ed890aa4af1d5492b52f9804e016c88f88e48ed31da43c452f78bf6189297ac7690f7f1efc3c452f3839e07443a752f180ce0a443fe52ef876643d2976c0b70a5d4bae06190e6a5d301a427388d4a5cf06e40f252e581ee0cb2971c03b25c302bc13b807ca5bf140423852dd854a09cc96dc1c304b14b6615483eb07b140ae1f0887d10fe216c481902aa3c706d48f190c89b071a6434a8d829afb1a3c349868b1af9391e2ed8e46a5af1a4c96ad01f1f4e19d480752d38c5e40ea968c5db1c7d4b3e34a865b259b40e43bf52cb8f6e188222ec45d00494abe02992aea3c706d487082b70f3a1e9c3b7862109ee025402991e2a593151c92552c78c5e19624e9d2c7135610b44e952c7886210a44da52c59bca4b0e2ee8d94a583176c68d52bf8bb6391295ec5e31b614aee90e86a4a5731c4c95bc7d7120d4ad6918902ca56730d42ed8c4ca56312fc36051e387aa17ec3d486210b0213dc8f152af80ae1602956c5010f514aae01384cd00dd4aa62e284b29f0b0a5c7c2509b8f66426a953d1350a2d462601b9188a54b0abc04a480389261574401805aa547035c1c8860102b9) (q (ReplayFast.packedGroup 6 0x248a222c1250ada037423a805700a605144908581124618642f9844d088a259c75a93b71239248e9cf8922923b03740b8444d890a11321c6c00501ba11d4029838d138a05149e8891f1db210a448e49c5820e2714772847727a63b624e2c47501220224083838d138a14aa516c7b50f35271630d92af1dd215bc0d28920871b041c00284750112047c0908eaf27a63b6423b8ee5138a06d430d92af1dd215bc1c649c583564e5a4b3ceb501220224008852b12c314b4977925c929b062c2b78108925744743c14107a7a6041c02b838a91cf178c48e483b857e0f923b4c22b0cc90fce0b6879a820f015c0028ec90ed23b7c23a8107003a004402b855d12cd041e02b80531d3e049406e892b020e3a1c41d8ea702c20fca41dc47500ae014c74f8125017a060c084880b219e03ac01b88e687e7051448f410780ae014c74f80bd020e3a9c0c1918f1075041e017805700a63a7c05e80551d7200640ae80eb1002201440487ef020e0424769807f072601b41f98ebc9257015c02989e30b0217cc84d891593d616ac500476980ae11d43b48edd1dbe122c473d3d11da920ee01780ea8ed3001402b80531d3e1da441d8ead0242037441d805700a63b7c0a28f289077015c0298e9f0c363b842b48ede8ed3015c76f85930b32426c51343f384ce09a4760822b1d650f9e23a93d8871b278c21489c4866b09ac03842a1920e1e0a13ac1b90421050611d902680931f643c140078eb61e02002c2a100a60e340038489090e3d4423a827502820e349dd800708fa122424380491cfa179c95790011e5e3f2475a83f3000a187c0938f76809301547d34007871a015c02a80071f3e12747d04007871a015c02980071e9212747a5400782820e3402b80071f8a12747e3400784ea0e349dd85e708ea015c003812b024e3cac7408f7107e6012430f400785260e34051827503160f9c9dd85e7255e001c19a83310ed212742b4892106f60dcc50890fd12c11da623a80571e563a041f987b70f36012675a838a800b13ac024818b0ade2454051829311aa439c3ef800500b10f9e1f3838da77609d402b87691dbe39bc2f3838d07e611d4775847b10763b623b4c2750bce0e341f984750ed2111441dceb522c91da602b844d090312142488ed487e71e4c0b58624871b015c1f9414180ae05041c683f39d223a542428e96871b05041c68489090e3cba1c6c0571e561274796414184ea050415087930bce11d4048808902d61894295414184ea179c95784750122022402b805302820e341f38ec91d363b34734847923863b1c2988eb50c3e052c9e28eaa87cf015c9e1438d80ae1da41c6848709063f8a1c6cfdb09323f620a0c2a104ea05043c78475012202248e1852c87170e2c7fc849d1ff50e2e24993d4828311d402b8141088a39ac1908e81092639ea190c47d0912121c80041418bce11d40a08625272e0a8602b82a111be0c844a68edc864312142438ee685430c84150894c8643015c8398eea82830244044814107e606d48df862084eb120474793d7064209d42418489090e0e2c80d847508fa121c73e84891256015c8008eb50f3605ac9e1805304563e047bb8f5100560284093817d232a01621c5c32104ea3a3c9eb892b145a0e2c0b5862887173a3c9eb832104ea28b4243847d1256023c02a805302d6189441d8f6f1fa63d1c7cd92070142049c0be88e7052644ec1978fef07ce0f643d3838d0716400c7ad8fb109da19d403281bd0a8520ee74793d7064224ac13a8487145a05ac3128489011e015c02a805327863ddc7d38f511f920284093817d11ce0a4c89d832f1fea0f9c1ec85f70f4e0e2c824901f1f7a405c276883a945b11d423e84871cfa24ac51683ee9cfb111473e4a2d890e122423e84750f363ad480043ef890e0a862448483203509d619080571e4e4f5c1908e89125611d402b805500a6186c1508fdb1e923e7c7b88e810142049c0be900f092a3fe475a879b04ea3f14149913b1fe21e9c3928681202219c43858a2c84eb015c1f7822b1efe00ac02b80551f3e023c04480590fbe1f8486f882b04ea0bb438e90110ce24de213ac1b904c609d40f48fb50d1a3aee14c90f285430c8402b93c30642127424993d71d12186c495847500ae014c7b98f4b1ff63a0c050817d05423ad43cd8ebf1fe63aec2fb904920093afe02980571e9605f409380a100aa4f1c7d04ebb80aa015c7d0808f07ce0f643d3838b202a3edc27486a122fd3ad60488089277214b2150c05300ae3d2c0be8127014201547d0809101120cbc4738fc70a5a015c0298f4b00aa3e8438e90150542001a744c0571d1124ae02b892b129a1864744d00d093a404a4a6c0571e4d24ae2418489090e407430c901a8643015c19090731dc6015c8398eeb00ae41cc23f8ee68ed3015c7648ecd08fe3b2a190d3d71dde015c02986190c360c847648e9b1d9a3aac0a5939d278a1da449585a5123d0c869eb8e8f1dde11d402b801d00220c844a684850922259e2208ed4929b0c849e9844c90a320ac428444d80ae110e77184791db50c8602b8edf27b618640448475012214b473793df1d12007400884431dd618649f083210766015475d80571dbe19cc30c93e10c363abc04d806300a63a8c0be844d1d8a1c743408eed045625344b382a109da3ad40eb8542889b015475d80571dbe) (ReplayFast.packedGroup 6 0x505ea0b8fd9285550c6182839ea59b4b3499b542f8bba3662a15d42b0bba17646c7542d9b2617846f6542b9b1a17846ef54299bc217646f55427977a17745d454258a6e384aa11c5db0bc636a2a10c5e3283522de45b8896a83f176c2f18daca83b176c2ef8e32a837176c59754179fb2505c9bcd0f126f150662ed9418a057063c815524385e223e492153eb843e4faaa0cc5e31759505e7ec8da6a82b177c2ed8e36a3cf176c2ef8bd69b4f176c2f185df1b4d3fce29087269fb3479c3658fc59f8a3fcc27e8fd8a827178c59954118bc62ec2a07c44f0d261664a07878090f321e447f540f920e233433b5229831e48a2887c62d0eb2443aa06c2f10ec21ce2a05c2e90e59502617383f8a6134c2418c5127a24e1cb2a03c63b0eea4f8aa02c1df27a74f4c816511785e2445c3c0540385d20252a00c7811202232442d92c70abe0c6239fc3a702b21cfa99dc7bb26754ffe0c783e4a7fb1694816514d85d245329fdc77308ca15fa9fcc6992671497e10f9142a3cf479c92f53f78eca1ea292fc3a71f6e497c7f953db8eb24f6a9fac1df27e70bc41894fb7874e3eda460c41b118138562c785a11c294fc62908722a7df20b40f253ed89b209c239fc5d30e7e1e6a9f5c7751e954fa63a285d2a7cf0ae414253e589e218829f1c21f0d05193620e864ca16f42dc3be53e1876a0f7a9efc4f109fa1ca20adc54f02b6174a9edc68b0efd4f661e987710f594f5e3b9867ca7ab105427c84c0a3cf0e940ac85d31f6a1cfc2a7841b049a479c91e84c10f820234830807b02ee05d407981b49eff3dfc3d653d385e2445a263c41b01b241842634f479e8e16029e3c76f0e9d1a163428780a78b1cd435453c386c60d3a9dfc15f0c494eee1db92b4a77300144de49b9800a26e29dbc14f24454e86010801701f54e7e00f815ca73b1d443de879aa72f15240125123a2461e029bcc7c10c410446088858091d70b7414648c3918623aa9bbc21f0d014dae3db9340a6cb0b4439453638a0e1c429a4c7b90f51041e3198759020d4d0e3b6863b0d0d4cfe3b68686a667107420786629ddb1d6477693289ae716842d28d72a5ef1a3c99f52f18b4216946ba52e78e921d0c2bf527ba22e1e0a93bc5950b563532495c92b07c91a163428900a4d7009418688df8a961d3a1f7c3ef11bd497e8f287b5249949462a5811324c5493639d879aa48b119475e4ec19d82052a907c6952075481e16f828ca3eb1d4493b41cda446073488951ef889e19da8f3c3ab2481402e805902c9d030b847404e498d2639228f1c00512a9474e0fc866aa37f07e433251bd85621c9a8d7c005135907260e482ad04c1468e3b287aca32b167c2d0858b1acd463e2ca8ab497ab16842c58bd4a3171a249d05179814a45e28bfc5af26c5458604d91aea29707ec8c54061814a018289cc0c9227124160508904923b1a2c48e4009814a002289dc40726ed44762a3924ca1e702848b04eef8536483a759c74b1ddd0e2e3ad8eb2866b02cc8fa403180620cd2190c3210715439e01592e69b071a2c6c150df813e468a86dc2a9227d428e3db92f6a11f1f048a55087813e474a408c0a9102123ee27488fa91ef04b447b48f3804e23ca73ec4dd1cf941ce1d8927aa07b1a2493f501d86da497a80ac0b123cd239604c88e49e571ee47954f2985fe3ca2809c6c524a1404607a9332a01f1ed49a146b58d6a423a806c7b32145400e156903c93a327442f189ec9fe33e7c7f8807c9ff73e844cb4ff389861304011841b2496097a7f8c015002e096c04984c09fb31e443d487af0e8a0e4c2e94fc782b217527e2c7991f6f05647dac5d30e9a0e727d0c06500ce488a7cfc08b011a096c01184c09f37140c15880949eff1d1c1cb4f7383be09c27adcf5b12961b144a74f5b8d9a1b1c5144f4b860a0d427a4c5070c513d1e99590d89e5b0f243d54f2b879a4db2794c3a3072d3c9e3b791bc9ddf0e641cf83a5211d3bb690e87809dd31d2c3414ee38c7a1b143324ee18e2e3b4e95b878287d30fa48f14ec985fe0e8c1cc4ec5880a115a760c11b2362053275fc4fd05621adc3824ebd8ede151c300857e9d73180493a4eb58f6e1eb2759c58f0a6e15d272dc6970d221a6c72d4ead815e09f41764ea78eea18ec33e4a9b95421a3c54d43ef87de41ca46fc3ef1dce237c77543ef87de3c9a74fc7770af60d526c2c6890d2e1a546c24d7d9afe35f46bc490d804e243274ec0d926d53a460dc829f04213a3e3a791251d13191c0124e87881a4682740c7c30e5139f620384c9096539ee0d2922f0bf2045a737c1c9210d243604c890c920b060c09390db120939b68f783d89cd703448844e69875e49aa513c3b30f8239b2508c01726ca0bf407d49c58382088a4b3c82b1069165e24584d50066027c26f84050b2e4dec44888931112229c21a85a30a29165e24584d50066027c2c88597086a491428a492380ca030c0c1888a924316442cb859d1be524763ac862d26921dfa30cc68b020f4f343bf4005800a041c0298619090e11f49e98f468c33014c23a8ea308f24f4474e444d848221149784445811e02241bb82ec871b15443a74005a7a600141908106800b041c1c6847908fe00149e98ed6800b00141c68125020e15b4222844d034a186248ac37b1421186684d89150b3e1694513444d80ae014c49085810c36)))) (q (q (ReplayFast.packedGroup 6 0x14ec3b182f122ed54b65a093f5185d54ae17880e5062954a60a78172a6470de499148cb91964cda3c5c3750f15536e15f94daaa4f177ca1e55258bb2177c59f54c983be5322467c62f0d492136981884d119d548e71e85db1bf152e62ef94b8a98b177ca62514583be4c7a440d1450e2d04fe15f902911020f7a09ec13d027e05caa90c4fb0c0d547e02b8286aa3b1184382551b8bbe144ca8cc5e11b21545e9fa8b2aa9430564a5054f786ea43b2a6ccc311576040c6ea54bd882e11caa45c6cf0f353fc60b98175007603ea289c5131b4e522c7f894bd177d3fc62898ff12959522e2ef8ff10a2651827f8d4bd1b4d357e3ad8d5e9f3f17547f88f9f291552f60ac8ec91d720e9c17f94d9073a39bc8408023210652f433294f72a26180c3d287a70cfe11cc11892ed095554562f38572aa2705647e285d4aa23516c6f745ad8b5a356a440c7d71101543e1e48f292a1e096aa6cc6c929b1543e04982b12a1b1ee479386070f5d542e3b687aaaa1302d40da55078a924f1aa82c37320e5540e1b79072a4570dd4915550183fa199aa7fc5490e9d53f60b2832aa9f703e4103832a8a270c4484d8512a9f3455c01f8176a9ef52f48409083002a008c2208666a9eb4c9c331436b86d61e2aa79c2bf0e2552ce21e86669b73178c6dc547f81ca2aa2024c4210091144ea3f8513295b177c2f08ba8a8ff144ca3ecbbf28c3178c5d753ffa7fe36ea289cda7074e05642899097879251f2289c513212e4ffe2ef90b18bc2366284bc5131b7737cc2f18dba93a313ec26045139b4e05641d38eb9145a519428985df139b27342ca85e11b1527360ac83a70bc22cac6728d9718320afc178875d1399144e1d38da7145a0564a328eb90a26178c61e8b3119d636e46ce8c1f057e163c17889cc8a270e9c6d3815928ca3ae461e8a2d0a2652f44f58b4119f637c46e98c2f057e0bc44e689211572274430193ff0f2242c41cd839928fe425a858c159074e0ed41ea83df012a21f40d0885b216205ca9ffc3a70ea61e6ca79879f01e6526421d94ac93a305641d385d30baa1d347e294d8939b1e0485d890b01ba220c9ff81728a27164c28985df28c1144e61e8781120e1f5ca59890b1106240442d89d10bc636dc59889cd1a8233ac6dc8d9d183e1a6c15f853705e24fcc814871307ca0f7c47c90bb03ba075c2848513054605fc31b80e1111552ce6a88b411b1e33ec6f8850d0d360afca5954f3a2ae05dc01e803f0cd15186a6b85e10b562cac67294611b2d53c62f08d94a9df241c4668678a9cb18eca7254ed8de6147439154eb88ca12aaa74c2190d05520e0e19482a9cf18ec33354e588ca4f5aa6fc77529bd538e36493caa9c31b2433554df88ca1a0aa6ec3770299536e0ca83e4a2af05cc8ab8176a857005401184409b4f369ca1554d9a97a420c33252938ea618ec94954d79a7617846a854d583fe19aaa69c9c10bc227aaa68c6012591533e15f87d4a987530c8ca54cd8b4216942d48a98a5774aec3bf54cb8b5637b2a64d0eb0625531e2ed85df188d4f363ac8633279a4bdaa62c5d91a9d530e2d185a71aed530662d859f182d01260248560a97f0bc43ae8336a97b1d2c3209080a97733ec2d58cd4a4ef30bc2d28c0ea32b2b84550859f1585357e31986d3281d246600289188b27357c8ca92770b2552e62ec8de6a96b0c2c1cb54af8036074c12980949abf52d46af94aea96f17646f454b59ba637cc2cc8d50a9671c5c6f84d5f8b1e16946af54b188d61a02a57cd770b1a3872a56c63f0cc5164e6ee85931ab52b5e56b85db158552ae08b834ea953055484149b3800a26ac2f089b2a94f13eca3754a58c661b4c35254a387f608ac1fe4bd7a9362f5aa50c3a7290d527e34d8ba4a93b01f40bc549b8bc217645d6549986160e62a4bc5030c0d52560aa9080a9270e9ca328155074e045ca3c430b86160c3401254918c82074aa47c781291b1d743ad8bfca91706d40ba547d87321d1ca3e548987920feaa43c17302ee02b40da5485857e0f7aa41c2a504b552060ff8666a8ff1d1ca3d547d8f720f2484b839b28f70ac43d54c3d8eb61d7461e5479860a0f4c3b8945706b151de3c887aaa8eb024c3035473872e1ad43a750d181d643440cd54718f720f243d64a2d8ea61b24516546f881e1302a1fd43f098151b62f08daea8d7069c1fe54698eea087c31d867ea4bf1dd492f54678d0619fc280846a96af2d5c2ee8b30a8cb0c141e98398a8c70c141e983968cb7077c32d855f062d518615f85110d363b82251c50709453a3e3b68e8e898b103c26253f78f664fda9dac2bf03be467a967d03b12021cd49da465b83be1a54967865b263b1cc498e545f908e2402a2ec1150b1138ce719945b8bc217646d64e339c6617746db54598da21c9291ec6cb247938de2f085d91b5136c66d885dd0bb236ea6d8ce370bc236c25ebcbaf0bba2f5aa2bce6f072d42061ce90810731515617890baa8a736cc2ee8e2ea8a31d2c1cb544fa0721df2a26c0dd2151512e32081ef0cc95126364932ea88f18cca0754458ee61d3aa21c36927d54c2698492c6a8830c141e88396a87f1b24999543d985a1764617543b967e17645a054399832177461654378a762cf2740c6cb1d011f563ea877ea82f33e49bcc5dd19c93f667ec9379282d50d66f185dd1b2550ce6f085dd1b21) (ReplayFast.packedGroup 6 0x1dc49c793d92a8e39ecaa5547b8f0a196c39f85410c5e27244f2c5dd1752077c9e98c1893932ef459f81df05424f4c3458c2d1bc60f4c43445418e7e144c8bb947b0a82507c2ed86090bc6272460e95690eba40b46cd811d120223fc4848537119222d440995051da64fe45538dab1a7e040c345891d0a420e2c7a785730866157c2759179026d1506289947b0e7e45dc96283a713ca55bc2ee89c118321d7481688ff121222d44099505022a2a8ca969513259a07540f081d9065603742a08d3b1da6364cab48d8b0a76040c22785749da7403c4348ed307aa485a2a0c9c3137e182423a95410a4215046c581031e9e04dc2b985eb22f154b64e0868b0d3250d4a968d3a93cb18bc4f28d8d185a40b448088c92a0a4cc455b81151a9e55042908dd102063b4ca1a868b123a134c7a74ed3a01e1bb47698868aad317ec3b79542aa5b403c37688690a423b4e2fe872707aa500a32dc73f2ace1e14289865b269e5584a968ed30bb6390aa96c5db16b93b4ea9685db17b9196e39f95670f0a55a4769956b0bb62f6c32d8b5aaad7176c2f18b2f0c5e1a5415f956d0bb61a5428987b72ad617ecaa093d917422de4216875d259955ae28987b717961d6c3be890712161f5c44187130da21b4cab58bd89da71a547698bc5168e077c93d873505413b4e7699571967e55be2ee8b2a9da718bc34a82bf1da655b60ef82a09da7144cab690c90da23b4aab6c5130f6e2eec3ad877d120e242c3eb88830e261b443698bc32ad71db49f087aaaad31e1434a873f2ace55ac2ed8b911a3655a458d556b8d2a2e346808b172ad3077c4e655678a260e9cab2c7552ac71b3c8b255619bce17746cb555f85f6222aaaec5390a6e341a769ced30e2551ee28983d323aa51eaaadc7810f061d6c3ae8695188555262189548a13b06ac3e08159213a476238dc3c907fa1c6c3d555598bf6403aaabc741074e1b3c3cd87b70a252f7e2ed8bdeaaab178c5e25553a832509aaa8c5dd1779553e2fb924aa3df1b4c8f7554d87924752aa0c3a70f6e17ecaa0935c88331edc20c52c98be64b221f4c1a507d1005628987c503560e9c8408175002a43d43144dad9b5a4b0e2ed92c29b5b36b42f18de4a85f17746c552978ece4a5a3c2c73f0f0a4e7695e85db285d4af695e8de88f0b144c3b283a7273a1e14367554ba42e18a2aa4c42d1a95551e1ea86f50f5555162fe87aeaa871edc91c87a8aa830f541cb82b10f5d50de29c9436a92714e429d8ddca8f74044a494fc587aa51ec1cb473f8a261edc2fb8fc71f8a1cfaa9fc421095154f62ca8dd4a7470e9c1e493a30f5554ee61785e3183d54e6626940516b554de3e19093080154d62ef85e118314c7698e8656aa671dcc3a78e898c8a3a22a74c64729d154b60ef926caa4f05641cc42a18542195aa8dc3632811543e59f8b07169a533e29b920ea8131f0ca0454c98b2a168459e54b7857e40a430a83e4a9370f4c3b89456a92b0bc4a6454618eb61d7461d545b83da07ec0124dbb8eea087c322845f0d051d8e3b1909b1b754c261bb92468ec7177c3b150b18a924a523b1d09b216237ca289c7632612144ca00d4951bd54e8e3799530a6131d8ca8d52438bbe5462426c695109a408a8f3c695299d461e3da86ed201e1c948db8722a12f22143f542a1918a0a8281cc6050f51394e3898265119d1d8e3b194d11b4d273681c8782889b0a442264763a4860e9c3b1909702b2273472985db1c11394e3b18365139a0e9c84b81592486461c2c785371ca6479c2ed8c46a3cf483c317941c9ca7490c3b183a7212e056472991e6a4870e9c3b1909702b227341b2909b1bde37cc5a08dd31bbe30bc3178c3d0a76394c9d18bbe939b177c4e6520f8eba490a7cfc2390da21a924e6c763074e425c0ac83c91ca627347cf949a86cb0f241d3877129260d94a2b4f9fa41e3e7ca2d520f8bb237427cfc75b0b2a3e7c0ef95130bb21a2c34a8de310d2379a7cfc5d9167d394e3b183a7212e05641e482ff1e52543c0e1907a96c7040c7a849cd874e425c84d94b68ec73e7c4e6909b074e483c3b18e532a4e4c245b18e1918ae077c2c793d2a61330f4317926d03be2d3c584858f0a6e490a936d4010ab2156c9844e53a1363e7c4e69461241d1d8e84d83a71ca62d9c70e8be703be1d8ca938c5aa41f37bc6f98cfb13d62d045df8dd30c5e077c3ad903b241e1a2c34c8df11bda354443486ed201e0ed41ea83d3185e54b48cf8603057249b404a552787a61dc4a49836928ad50ee174926d8a4a1c9a4e6c5df1f3e426c85889cd24da54cc2ec949b2876549c6e881df0eba165488b55338f6a0f4c3b893d90f561bcc303526d874e0564a3285e1295a30646c582f10eba16543c0890b1656077c93649cda1363e7c85889cd0bb2526ca2d94b9287637440ef862f0d2a1d6c81d49cda1363e7c85883a702b251944e694aca96f0564a5b55138efa40e681c9302958f16a42c78ac6a30f426ca0a4f9f9b4e0e9c0ac82ff2106420400d839d1cde3b243aa8f9f0f6a1e6ca898603254a0ba41184f9f874e0bfc0ac9083065603d41ce8ec90eaa144c36791871f3d54c637a90932a5f51ac04a476385e218bc29b8762a92b178c6d948af810e22bc2f65457860a515c7a553a383be0bc49d15177874e007ca4a47638ec645dc9f9552d9bbe2efc6e98c2f2a5a)) (q (ReplayFast.packedGroup 6 0x468a93cc3af24f157763b687030f55576e3db8624a40b48143d755d9a30e21a2aebc66328964c9a612cc350bc63092aeac6d10e21574e1d7879aaba3010c22055cf86060c9aae5c2b72b95573605a910cab9748bc27b8620ab9302d431055c78366570a918d2310efd48d63799234ab8b0aac89f55c3879e0252ae0c7b7079e1eac1559114ab7f06cc1fe55bd8bee189aa44c3a12911520618483070eea4e2431d8dbb264e52048ca4d739ae6355c2d58deeab773c8c76681231e7d481e03c920688f70c8476c847b1dd556e608993c8ab17044c2c2958b0b0556de0898354ab6b0d4c113835891bf465446f55b3821a0d5278cc2d50de21c9a674cf1919d2178c67c55b18cd6199431f8440ab5f04b40908e98ab5b1d2c3a18352ab57085c0e955a9902e1f82ad3c3ad035605e2ad2c6c9279618ec10f8cdb03fe465a5f1d4ad17c5480690080949a83535c2ef85e31a81336e3ba8682981f303c66d55a38c8207c433255a182f205d4065890eab3f010c07d559d86120572acdd493004953fe3208efca93300940aa9498840f1ddca7f41f3840e07caaccc5af1b1d565e11d826ca80b50142c785a519ad4de62f992749e33176c9bc4ea19d423aac78c8e8ca73f0e9c92e4fa99702178c5bf4f7d84ca0f7a5c5cb8d0bc62e2a7bdc6e50d753bf636486649df34e7c12c4ef19de23ea477e82691ef93bc6778826504d63be2778cef104ce3deaacad1952679552e2ef85e119c952c60ab954aa67b151c99e538fa71e52c2ac9c2a504b1564611d8382a1bf00cc86f55818386097a9e0c2ff064d3c6e06881149d47103c0124c819d4632042d28c9e9d471684ac04e959d463c6c9e08e94ab1f02f4084558d94e23abe2d08a6a9d473abc751812d1e693abe09081231d5d1a8635082428837106c25f5277822e0d52607d2770b56303a42ec85d062507ce1d881f29ddf05840b2814c903b49c44e8857e82a302fc0a8881d1ddd562e27f846cab1318f436490130d7e070cabd558585fa4cf2488c911069d11ee23d8edea3d347a49ba8726a927153c0ab942513a2175aa12c5d10ba613040ab90609bd3524ca128de8981f302c60785a1182d530e39694c30e4907ce0f995752b09561e3ba91950e9d56160788326ab071034aba55818b5631f2abfc3552afb03543a748df8eee237aabdc6bf0dd60962abcc6650e9618fc320832b2aef03c40124b25964a1684590557586020c0c0125195860e4652a61c4f70a55465618480249be713d42954a9995322a542d78d50953316a42d08a988b5b530c8ca85ad1be549b60ab85d69a2749b468955738eee152c184874ea98305740bb54bb81ea0cb2694d32b0eee338e3a6835099b7530461c459f99b6338c682859f1a51336ea5d85a50b42336aab6c043088203ec17e9124819b0334067874eaad70c241a85569834202528dfc63d0d8e46faaadc0d30b09551e2859546aaaf01e40ba5359a45e025403c9358aa97153c2e955478852167c7fe43c7878e0252689cd131a0955060d2925aa4db49b42c7926d0b522a0a2d3c5a70b1e16a45625539a4963f1ca96c54d098151ee008801d00ae111c2544acda8f6163c2d48accaa1f1674560526d99ee167454045a7956e16746e8459b8b3649b42d385911acd52be7038af50b2238b2689cd130b222a4255ac5a50b622ad2520d4af0b1e16a452054af967a167451f547b9bb2167455f5479a8f216942c78b22a8f32cf42cc8b20a84350842d2858f1ac550866ab85991bb1501666a859919ed4e8e9d185a50b1e35729d1cdd10b32353a9c7c7730cfd4d2e94681448b373774561859b1ab549b6550858d15a1491e5a58b550b22292a602c1150b092a366028a8d0206343a898c62f2661428623e813696b72cdc2ee8b5aa13b4a340b94935800a24d2733c1590bad2f6e0bc8bc5816247da5bcc1a50c511e163db86210e321ea238dc6210c5217f491745418c5e1a8a1b2c68d1ccd00562a0871b2262150438d9247002a0d945bc8784802b144c3e283a7002a1d0484e879a8e37150493683650a2615043e28785074e2f148509405002a2f6a1b2c5130a821f140d583a706ca1d043a3879b0e36144c2a087c5074e0d94850c74129150d962a090a106c944c628987c503560e9c1e29130a143144c3e281ab074e0f24850839707fa1cec16b93a30036096a936c5130f8a06ac1d383c526950d9628985410f8a06ac3c283a72a9a0f241b2839707fa08e473782a504b6556c0e881c31202236c46786d10f5e17f417294ae802b056400a52478a2615040d583a71cf62f12850c5130f8a06ac1d383c9072e0ff416b91c304b6432c00d90a09cf70db49234bc58a82144c4a2c7c50cb71b3c92b45418cb6150418282ff0f0a25145bccb79178a176c9c74bc58bb62f1232dc65b0a820c1417f8785128a506473d917783be508273dd3d313cb176c4e4c5e318392516289874d2a9d1cfe0818f3e8cb7150418282ff0e9a1e14289865b0e7e18bcaa789c88e7f2794ab7465baaae150632d87850e7e150473d9177128a2f6e2ed8b79aa722f6a4a2ce7b0a821cfc2ed862f0a262de457e89452ad2543a5bcc5e328f22de44bf81df2ad251849365479a05a240442d93f5175945de32d8e7b0f0a15048bb9405978a4e3e5a39405186945de39f865b1cf651ecab84e7b8a261f048bb83a728f2) (q (ReplayFast.packedGroup 6 0x1a2c59a821f27a62c0a815c2e706ee08dc11a94490d9249848298f4b856a271259bd09b167617e441c800115f23d2c58193d303aa2cdca708b32966f426c59d868b166a2cdc5954f4b9072000457c8287165a426c59d85f9000e242c441890110b61d6c49d836920562ccc3458b350eea087c119823503aa0ae488983df16160ed47a5502b86d21b249d895e3289619ac3a587430c7e00940ea810d0d0a0d4c06e83b52056050a829c3690d920b9c3e192610e5a08d415a851d216917e684d8b3b1656108441c8287165a000457c87d9147a0a1c49d85df0bf22cc23ecc53701ca15843ec8006966f414c5998287165a14dc41c909b1676000457c893b0dda21a4aec943b0d862cdc317920f1606087c1eb868108c6025282ac04522b20822829c93b0de13aee0d183ad261120e61438b2d213642cc59d45f98f82148492d96270c4212ac0d784ff012a3c648c04287a1362cec49d85f90ee62cd434586930d1e2ccc58f8b390d922cac41c85a116621f04290908f224e1c8c1748287095520e684d8b3b0bf21dcc59a868b16661d0c3478b390d9219940ea877716061d5c000911715f117e62fc909b16762c7c34d8b390d322ccc49d8693166a1bc636495d88bff538c0ea9449222e569458145f9a1362cec2fc8b390d1e2cd423284a921362cec2fc8b390d1e2cd42328695166618eca74875312764c9c2a5955b0e9d17e684d8b3b127617e459a868b166617fc23081970d921f04290908f224e500a377c4dd0a2d17fe59585df1662148425545f9927611942fc86ef0de2025429284aa8bf3119441c87490d0208742bf943b127602542fc85ff2c4a2cba41cc4650dda19f23c3c04504110d860728b2a832f1a5c598400180022cec1ba819716660d843dd8b390d12415459a46978bbe2caa1b0c00116760dd4829419786ea07f40cb83250f321e4c8f08664832f1d1c3a587890f221992000c93b00022cd434586930d1e2ccc58f8b3903fa1b24771904b289610f421d93271656176ca498b2e80030d84581893b0cda1a5c59986950d322ce458f878703aa48ac58a86ed2876403c4349187076a1b0ca0d8b2d00022cc42908ed3020b3c641ec400196662cdc317875d127a24e42ca902d120223fc48588c910da218c44192c7002a2c2c17b8337204e4ad41ef92fb11f206f475d8197000204142048838a83711943028681043a0252915c93b07520b9c1b694090dda50ec393851d012a0acc11a47878f0e2c54173836d046d1e1e3b68786a167163c595478796061d743c38b2b216640b447f8863116a1bb433e867f089611941058b2d066e0e2c585810320c60dcc51e478796061e1c595515187460caa3c3c6430c561e1c859902d120245449868b2ca2a32ccc3ae853711f20bdc00a8b0a8f0f2cac3ae90b3205a23fc485886311061e1c17f8b0b076e0cdc1ef820b22730ae411847878eaa1e1c02183b106551e1e8a8844708221e1a859c5a10b1e2cc4596852129d51e1e49d8e8e8d2f0d845818755127607f431d866729c619942108b390f321a6c58f843d087655d4595832506560dcc06e8a3d0b5240b448088b10ac214d429b874f0ee62cb21b0d41b16760d843b587890f26477c85980410f0e2ce417e893b24562ccc34b8689163e2cd46dd821f28b644e41aa541b85fa0d74b14941b166958a61ae82fd12761dd410f835106aa58bc59986950d322ce458f8dbb2c5607eca2d9629227158be0fe863b064a1e64332478786c21e1ab16c64508ce1a0ab15c3252c531e648c3541b92761a2c349868f16662c7c59c81fd1dc61b2419486650cd6512c99380cb16561074a0d56278a4212b2b12c5d9166110763a485d30bae10744e8562389f612fab10c74d0e8e160a522d621148a168451f4b6796962d9c2d18a4aac4316bc2d48b40a48f290492353df89921c42374d3df0dd21ae2b0dc3a92c35587e25e85d0ac3b0774889561b86b6477a4f5c62f118a23444f58656ac33011475156178c0247fa7eec6750ce23f72690cd210bbe33f2b0ad15309e615fa124c2550492144ab09c0b521d11fd602587f4ab5300a405f80a102a656a402d5611831615a4ac7560f89d64deab06c4df0ada4dea156c2ad0129582e272840b08a5582625091aaa3a3124c26891d083a3097412c81d10d71581e306818121e5200e01488029e1b04b40938f0cac0b18f435d56038dce1c92b00c6e70d7557fe02b80550d0157f63219226abf705643a68398a4331d1c3a2815924960e9c90c55f982063cd2107c20f0cf157de0ac83a7073157d635b84c0abe748f428955f185e60e12af7c86d070527064e785df0bc22702af6c5df139d57ae3b7805700a6151c3008588a56f4adc3bf55e98d2a54fc9664eb18246048475855e785e61ce29f4c15f27d157963da936c866f0bdc1db833693d7233c0ea82390509273e4e785e313d548961d29224a8a3489c1289450a44f1b1c9134e91837220e4748400989be0022a44c7b929113dee3618f7aa9770ec4a5d4e7b875239eaaf1c6c929a953ee1d894faa1971f1486551d38d9a474a018c09d0061468e3d991a2ab471b34ad153c187464f0209dc0c9027548e63da9238a26704948994857809a215a857c17b215d5786247802d00b54bae03292ea85bf4e7c28942cf85be0b3c04a55bd8f6e56f2aefc64508d5468e3b287a9056e) (ReplayFast.packedGroup 6 0x5a7613282c8a0fb173483e50c5874e05e242ad0c507ba05fc42a569b84fa2f12b4cc3b300f205e2b4bc7b5012a48d48f284f50e515a561748236a8af1dc43da83d307461eac3739456a99b533476c84831ff9533623b847d1dc916b62d68a99953253342d885ab15715a4e2d485af1bd524e636582dd2cdd21e69ed887912713cce93a8586938b271411b4eab9ed23aac0958f32927318b449c4b67948a2d9a417c5fd23c9201e403882ead23011422352f981324be2377c4c90ddd3db605284990a3244d402d4f639e6e3db47b1568f9a9a178c69e568d8bc63022b45cd550bb635aa996d32d087d5a2600289aba35e178c4d55687844608c2b42c2e7046d501e3a685d6a13f40b484f90268f171194a0347678ece1e2ab41c7470e9619f2b40c23b0fb959fe29d940cacfb1d2c333567b8c761db43414ee98e8e3ba2b3cc775043e1a0c3a58350acef0e841cd55c58eda190cae2567580460084187567383ea52eaa27d44f266d59c634c9402859f0ecc167566f875e07d4142516f8c0245ba9f1c73d0e7611949f1566d8ea61d54b368ba30d162e92b36c7530eaa1a643498be8821702f4085566b8372085287fc75d21fe4fcaa97c73506253a067408512859f0b3ca9746e18dc21162b34c05f228f451cb05566789e214b2b32c2b72b9915160d58624801f10243e3800f110e15142ee8434acc71024b30c545001d43368668654acbf451c02f565d8ab637aab2dc62d2819483604f960b099a4832b2cc1892b1d578605295e0acaf156c2d95655899a45e2b29d235219159463ae9230ac9f18148f2564d9aa61a546ac564b8d1e2b9ab24cded0b5e2af256dc5a10b522b6ab23c5a10b522b7ab22cdfb1c0e1a2470056438bc2364aa6ec1a329b90b5616a86f50e49590607e8148aa3354646f5563f8d1e1a546fa540b9bf21a2c6ff478f8f1e1e54292940a959316a4564563d8a4a1cb2b1dc0b1095558e60d78628ac6f1dd41ac563585e658ce11d8386ac631b1c32186baa57718cc369868f25754f7e36993df265158ae1db902707be4f9e11c93e6a4371ee41d583cd243558a61e483f8a7d70f4c9f55627876a0e0ab12c3df262f1b4498b560583be0d82aecc64308ca1bdc9eb55c58dee19f2894c0a3225156be37b8f2a958f2b1c55c55a59552178c55c555b83f21b3433248df91be0092a53c5032b8951ce3b686f70cfd47be2a3841a97d71a448f743f38ea60fcc36691f695ff2bfc5c2823b17d551260518291037600ac13282c510a207920cec60f0339021e02580a30522021aa0dc79902e9434605e817d21a1500e9fc85a5289d3dee3218f7aa7cb0d748ef53cf82e24bbc0b94fcb8b424f4a714cfcb0ce63e22577ce2915de16447004ce38e8a338a7aac06700ca3d529cdc09900b94e4e38285030f5940661588260a00f13cc23847dda04e0edc3ee5005885619527d2c7370ae93e8e31080b50c493e767ce8fa3200a19d480c4f9da00e3e743378fa4a00f19cc3389006a6974adc38b4f3d8056016a42ac19d104a2152761d39b0266049c79f4e999d3204cc0938f3c9d333a640948ec2a63b030c08453098186054a967c3ad02e94ad69798258a45713ec9e751e189f64dc28cec26705220b128acd2f321153a1e2508e8688ab102c2728454a25f009c02d512781aa047288bc4f128dd3c3617b83849d173c34ad78e8a8f0f197c3c3483f8376099441f50c1804600841879124a16b019c148826521811fce44687f286d71dac1b550b38152467283fc0d1022d414e27c841508e522de20e85d70ba6529c33346e1916e1b8281bc6c924c12cde362960496670134027833a92731a2c33d48398f321cb23e5c80d0f9614f4ac747d98bee174a2ffc0c9023117d60729392878f17d49f285d086c30d84397931c86c34b3c3bf42878eb245aa000c93b21362cec1e38b390d2a1a6c3478b33163e2cd43a9863b050e199c0ea81ef03fe0004581821f0eea36eca4080252afe0da41b04001a1362cec1e38b390d2a2ccc3478b35050e18ec33381d5107200049e98af8850f426c59d83c716721a54599868f166a18ec34d8b1f10720a1c596875b00022be4210843d165617fc58187d9147a177c59881a505e24f4c85d81d501ba19943cc934b22ad17fe1438b2d21362cec1e38b390d362c7c34a8b33165614dc210868f166a18ec3a9883900022be410f877529021a0c225874f000e240447f88b1116a15841c580e501fa40dc51e43c79072426c59d8287165a1d6c0008af9078e2c7c34c8693166617fc59a43c7a1362cec1438b2d166e28f41e38b152062242c4418697166224e415c83e5031e496a49cc6971662148484d8b3b211e1c9c3648b330d161bb459a45f9814644bc02e4361a1362cec1438b2d147a000457c88390eb60d8434243c780022be484d8b3b0bf220e41438b2d12760b9c3e1893916661d4c36493b124c219ac39687490e961d0c0ea851d0a4a001c480885b22262c2c83f83c728e524e6173909b16762cdc51e868b166a24e458183632057087c11a4939a1362cec345800115f240ac0f181db0ca20a1c596810300022be4178909b167620e43ad893d127240c497d88ff10c60cec14f8213106a483c29e853f0f9140ae0008af91072426c9e98b3a966f17e441c909b1676000457c893b166e2c541738377046a08dc0ea902b1666))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba32bc1df1192216ca978656addb5b4c33f56eb8b2a001ab74cdc10bc637e2b73c2e508015b960be819aadc704bc859567d825e4622ad4c12d2b5159263a58309060e4c9c9d855d78eda17f499ac7010f51117699a932b02261172addc7b907f60fe4a5387aaab07015cac1559d882e11aaa6ac2b307b152ce5d18b9b08622e72a42c0f901e23a22a30c76d0f5945d68ba87aca20b124cb0391052d7d4e5e05f8802a553139c954535d82ea00ec0b9535b808200f40bb533981160f62934c23b294921c606793968cd31a944388382840748fc10186689cc31f049394e5b8ede1ed43d54d7d89fa4dc21b2cd7d1cb60d9434c86931cb10d9672d8e610c9e396c1b2526787263a7291bc3732975477e91f8666a3671b1c12883a50515080607c820091d71b2c0fb88eaa23303e48a84f0f8dce1eaa16ac7b505a93876aeb944b247e4c9ca6a4d5d8f861b2c170872c98771bac8d94bcb875e55d41954b4dacfa42aa562c6670cd61d2c3cc832a940b0ea4933435f8c7652ca07bc2fd06be03dc19449219b4e0a263ad8289219224845e5875d18761d5c3ac8e0d043e0d7450290111589281617e8355023e045c064928892430a24864875b0eb238343ae8c3b28d2382c10f87570f6e1eac1e987a9140a17f41eb80951c3a3574a1d89210d2a58141b08b4d03aa0b6c1184e1d940a1a64b029359169938261d981729bbb11949bb4ae18f0604d4409890894371914233867c943319943cc91de942b11949c349c9875e49a24bfc3af03ea4f92144ca190dda24845708a150512369a1adc3a905fa586c1ad911907f10806100915085131c04381875d0eae0a2450d897f28c230342fd84650b0215fc8e2854b2066272408a4a1b8512286c2fd91d51bba56726f1c5e31a7d37763ab84650b024cac1a587490d05286e381870105121d6c6ae87b70eb62814819922f0c5127260d7862291db0f348ea42898f6e1c04381875b0512286c70785fb1f460252144c75d051223b46ee89c9185937762fd930119d123b6144875b0eba30ec68383cd11da493a4c9c23b1f5923b63ad875d06c630ea144c4750e021c0c368875b0eba1cbc6ee828923aa30ec655830511da4e8c3c148f5874e0e5a476c901120e236c3eb86a50e2608e415f8397074a2d32144c75b0eba0a2461d83d319550a263d387b70c420ed4368875d0e5e141c38888ed11ea236c44186a50472521436885070e2223b4464899307a625fc5838c2d012a44341d2933901620a243668c489327264cae690a29bbb1c0438186d10eb61cbc1bf8ddd0a0e1c4447688f511b6220c352823b1c12378c91490a29c1347546f1ca0526b62d326eec7b70e021c0c368875b259617ec50280951bba16c431481af158937763ad872f0f06240448388db0fae1a8c38884cb1b35286650a8ae10eb61d643ae8c4b1c6238343db85fb23aa4c046f183b5056e346450c870509ee311c6b585a50c4e063c9b04c478bf61edc9ae4a198eb21d6c70685fb0f6e28646239652942b1d6c3ac8a1512421bb437a87b50de638c450c8e0d0bf648da623c5271bb928563ad87590eba1d5c34a869b1c3a28546b48e09188e38bc232821f270d28563ab86951e1e4e2450a4f0f8e021c0c34d86950eb61d5cadd8f0f0bf61e9c7058d5d0ea618eca40821f0e9e450cb1b80d5022d56ee3ae9461181a119481984aa9e1f3c3c819959d9a7e463e2f18d4e9e1f1edc91d4e1d9c6238346b585fb0f6e475415b935c95c31d6437b8ae11bc537760d4862695c31d6456dc5e31b5524869a78e348b4724842d185a90b5e374a568cadb2c912b1e27d80948b47248470e89210b463772561cac715c22b0c2c58ad09d370c14ace4e8dab763a3478781311d353a3609581251d192b1e56385a1231d2ace5518aa90b422aca927c7c5075a493a76fd4cd091e3b7ab70c649040d213e031829104ce213a761c6cb0a59070602a81c09d573b0c75556df875e0c0c0789268aba71d54ae956dd8da61a4438846698d9a19a2b6dc6d1166d22de77188b6adb31b1412b93272391437606190dcadaf178c5df4b6396c62ae25fac23b17e9427684e8142adab18bc90745f585e217d448090309df33be40af93c0ada71d2c3a18350ada31b340fc93caad9b13840c688d4a4830eb492051db814e5b326c2c3ad07f91c76155871d05d9360e05491da9afb35f46c18d851b11454617f91508383070494e45f18c1e17c2b67c5950b4233dab4ec02d091e5a921ddc067009600ac13281bb00ba1f7c3f3883d0fa24a44120969d058a0eec36a88d4ad3b0a44b4e566b89065a92a8fc2ab2a3d20ceb35802b10655b3614b87f8a2e7137c23b9172ad9718f4334528f8d8e0a32244c489251d4ba60c092e8a21b02dc88656c989f6173425f50d5a1aa0422b63c333042151ce3219472a6fb09849be825aad8b4df4737839ead871ea43a186b8ad83138c15187f8a21b0aac88656bf81425af6099805a8d430a7435056bb88ee46d286ad0d522555ae69798260ad6f190c35b867ead6b15bc22c565f8cde1224b2f8458ad6702943fa45018a0211cab58c0b323895abe26e96ad880e12d2b55c5010e0955f6069957c906720cc02e56a980ce0a6c3fc529da24a4a72b53c02b2d4b029402e56a381561c3c28c56a1856213f435b8ebf09821ed40118261247a096ab4fc7b52479) (ReplayFast.packedGroup 6 0x242448582ff20c60e641ce881311060ed413d9221026a0f8c3618103128526463ae87811212204c09a810327762642919c089023e5a2402b923293c7022408f968900ae278c919d2af23ae12aa4f1c18f133a01540298973069e4e341da8757246625e62d4859d13c525ce4bc85e312e55d960298e8caec7014c75549d3834a57b24d6c56d1f250f9e4e983e713591e363c689c0aba71b2cae952d580ae015496a576180ae16842558521139d53be31694eeaebf18cc334575d8da61c4299fc05700aa190c37b933e934718b43448654933b268c2f1899caeb708e449c5557834e555abacc74d0a9e095c1ce52b58d8e0944929839b0e821d2c3cd879d244d0e563a7839525695bce1d096f2aeaf1d6c3ae897caeab570cadd56ef86ee5bbaba9c6b90d7e0ac495a56b9855e5ae242ec18f10b91b5606c91568a131b542848710988b1b4c6228710aea348d4ae18e5aae9f0f4c78754c9a9922d3c2c78b40ae9b008400c928922964f92472c4cd11c95d2e725823b19755d260e48284ae8f13e48f7905cae8b39549788df08b93172427d841aa2d3183c8b4574389da116246fc6cb211d081e10388de9587168c56157418a7633e221cd7410c0d00de2ae8037087138263db95dc99a31d3c2a7c54f19a134e60d28e0899a315340124c6998d234e41db8cd0ae831edc3d54fb980ce01a47dc573f89c61c3428c43eb81660fac17655cb8f6e3ad4ae586249f3f1e643c883d328c63e7c3d5573d8efe240446d92b904ca1a9241fc7590da64f6c95d82872572241c41f87d701561c42b9dc8c911b64cdc2679328a5771d6495d5739835e02e2b9bc5270e5138b68178e551c5a162c70341bd837a0a64121464b8d8e192c12786baa1ab04ac86a5319875e4c62afad003218e0d42a87c58f2a1d4c1627e95f4a5d3153c06d512180ca448290ec5691ff145a626e80a925d245a2622c4c90d4530e6982877c94cb0f241d0839694bb4bdc90e94a48b2330e42c88a650b1e29722c8c5910b52311261cca5b1856167461c4583a4e21dcc2c15735805202840968058ae67019c14887f88a6302dc29857318f222de2b97c7b907923612b01c7b52c053dd63668f752b464c9a944c35d25115cb63a3874b0cfd5cae0ea9112a00b1a343169004ab57093c32595aaae531dc42fb8eb4a55b0f5caee47fb86121fea85bd0b710d511b63b7840d255a11b2b93c6f724155c963b797238bf645d241cc79310713dd6331923f040a19aa2c2c587083616127b3c3651fd122be03285c509ce22ba0fbc1eb03ee009279bcca70d1e328a43cc75910f13c361db8f0c9e3b3c747588f369ecb3d9c7b2870b1ee93d9e38787091ecd4c7e179931eae4332242d08c8ea9eb1d2c18494f4ab3316a4acc571f853e0a6c7c1571d852241a2b8dd3570ba14efe9bc85f3277d5ae63a387410e9a5ae2956c60525595c0e069811cadc31d2c3a3874d25e6072480c867ea63b05ec98e56c78c865c0a5a6c1fd169956a60bd95a8a20b00b488256bb853e5b1ab5ac4eb2d69467604e919ca8d70eb4a35408780ce021a895c0a322551ba636186e8a927007ca495207875a481a00ac64f0029461e8c38868ad5f1324b5756a789365a9a2a2c7c50a8959ce26f96ba851318241444f0f8f6a3c3a50dc77314351c7605b871ca4370dccb39478786c6486a0e3c1c70f0d44be04c912ea737009c9cd562d8ee658b2b08c1252c21583e2b3960eac031b0cb0042ad80aa0ab2aebc7b72bad472636291c8ac9f1dbcb2755318f8654c2ab6d0852ad928463bb8a10aaf30ec4abc5133817a44caa4cc3a7293155fe184957eaaf71b0cabd55858eb6503a491c04d1245524e009949282a306140a843e983520fa28c3d391230d01860998060a9db1d54ac2459b952e166a2e7c7b529d9131e2e784c6938b271411a552189424662a66c5cd2a4121ee020887aa63b026c0cd4ff983064c727fbc04d03121ff276fc053038603240208025055e422c910838f22b65b8408b4edd85621adc9104ed59daa5334243847f08f23b5a76acedf1daa124c2458edc9dab3fdc24c8ed49dbf3b7c7fc50d3881a434ab8cd4d510d11c4e15d86db0e255c5e2838716ae2b0edcb85571386c656ea570c10315c15c460818f4caa3b1dbc3dc87ad27f615fc1e7951cae1f0eb4b86c2e5034e1002addc7b92b7558f6364963ca6231d4c98851e58c0647923dec4ad230212aa3c4c7bd0f115c2e17b90a6a5031f141d69281249d5c2610d821f0e094ae695c877eaa530374a944fc188ee3f029e1c21f27855c1e87b95a0911706943134101820203fc44553a78ea64e9a39fc59d0e7d55568ea913721912ed6aaa8bb4a0130f5c9b64fc18c5a1a3433b4edf9dbe40227d7cfa30a5a1882781cfaf1e06099c7e05705812a180c37e9348a403480425d8094ae071bdc90586c10d8e400a93bc77124ed35361d3815922ad2ad61468283074a406254bca970b322ad254bca970b3a16a46a64a97952a163c54b57018b0a032460256ff84ae074ab7ec6f720195bee1d3815921013d160818f44adf33d7c79c81271d6d0e067c183811f115bde11682b304450d6e1e6835aab7756ec3d656f581ea0532b79c3c92b7651c2b78c3b50f615bbe0d696e6ad971b14b6556298f720e84b14552f85ee23e288ec60122394ade3ac92b70e211fce01984350fe6)) (q (ReplayFast.packedGroup 6 0x25662fb929a84030804044495587aa1bfc3d549438c92588a49fc2392db524ee3619602923f51c439d87450f720f24a3087af07424e347bf49198dee4d0248bc37707ed239e2fb95da81231b1c3cd4089800a3edc925824d0a9d015600280f92aed00763e093f08037032408b4019aafa045a002c00524fa006a008c63317d5001600e8011000a111c00d8011123e006404480fb06da01540fe82328113006c1d6891705b20224008949d003606ac4e0400591ce001202bc7c52131001648b801b05ce024402b8005139e14c49e88ed52755001648f89192772001400d81ab2ec524d634a96049253101421a49278b3a2b8248fc01b06ee48ca48bc917003601541bb8234922f245c48f89c10036022400c801101f65d9403e95a6924b1f0c224491f803601541b68234922f4ee448b8005803600148d7837706c60db448c897112aa16a43ae80e50bea176c85e89af1362262c96489c0922f26cc00d88cb8f8a0eb487c471581ca42f2222c6c70d750f9e17f8a6487c71f04988439d829e3c321bdc6d329e50aee1d393dc84f7137c229408f8576014e347839c803709ec047837b000a015c02a805307c61a04368933f0eda4e2434193c9088a006c2558919137626bc4dc89b50b3a1d6c34a95131ea23e9c77592b90206028c419401b888a015c029805507c609ec3b68683279218ac3a4933f27121a0436880050a0e0f9c00d8715135e2834503976709521c4421088ca8e2b0dec02b875b0e2a246449395e912491c5628380052062241c3eb87110d2a51ec4da401b86f60074008801b1252283c51890311202236ca1286a313ba12c450f43e78a0e111402b805300aa0f8c13d876d0d064f2499f93890d021b44774837b000a02248eb87a72c6e0f9c49a8715137612a4210891e8e2b015c02980550d064f2477496372eae4e2434086d1000a1c5448b953f135d24d6bab8a310e2a28321f3c05500a6015c77496370d064f249c4837b126a24ec1f3897d2ece3d8a49dcf771ed61a5479a8982926b014c4948987141e1674afc491f87c609ec3b684451286245e02b805300aa1a0c9e48ee92c6e5d5c9c486810da21c54503976725991c564ce837b00a60f9c3c089070fae1c4438a869507ba24947a28982888b0f8c3b6938921360014a3d89bc87cf0dec2ce858f123d0f8e04789d70bc627d213dc08f000a4e4413d89b6811f023c84d83e284f7549c4e0408f86f609ec002875907ce11144a1868f0efe242c441808f123226d449d822b03f2245c49a493b8d1e0154771823112b226e248bc99d00a60afc74c883a811f1d644ce83e7088a250c347877f120e1f5c048808900ae12ac2839029122e023c29787110da24b54864859d140d023e1f38759088a250c4ce868f0efe241c3eb80570956141c814891700ae26743ac868f0efe241c3eb84ab0a0e40a4047893f0bc624ea047c0570cda02440478053237e556c38293c912f24b5248bc68f06f601544928917237e07e4493823112b30ae41ce44458eb20dec4ac89010f021114bb09527139e16bc48f44458eb22564480878106f6111448c495987ce0dec002885b12b2239c48c89b50d9219ac82581d523c60c6407291ae92b30dec4ac89192a4e4e2a4acc37b133a022402b8959235e549c4e781b50b5e065479d8f710ce63dda4acd5ed2a4e4f424a1c94313f924b62e09660922b0edc7be902687cf4f6c48088c90c5a1a2c327865508420f9c473c057095111162d491ae86f709ec1b4837a873b1d641ce437b800a0dec4d5439d8da64ae21bdc44503aa0e744b9827b06e60dec473891513e228044ae89fd0d2a43fa48ac01104f60dcc222801b12e60e7447382090456237c4e048e784f60dcc1bd81d511ce549ca6948e780ae01544fe8a0112ba43fc347967b13e9111622295411381111613d837b073a2804496839d12e61114b44875d12ba27f4473877f0d2a1a3c4f896d113e9239e4ce80531202242c42d888321520f9406e93bc888b09ec2228914873b015447382b9073a08c24a1c5e313b924b615c891580aa08c21cec39d2a8257b21cec9c103aa0e7447382b9133a014c0d2814501ea25a4bb2892c873b0e7447382b912e64f4c2d0858f139e0694bb290a312850e7613d837b0739239e4e988e724b657b2473c27b06e6239c4b995ed04f60dec02b8053034a051406e891512b228d44b68a2f215257fc42f84ab0da21f5c283871492b314dc02b858f000e2404458953f0ac12456029814501ba09ec1bd89150bc6256248ad0a910c2242c2f189dd13be163c97b48e794162454473805700a61604af585fb2829245648a827a941725cc3ae8eab141e4e949a18a0aa74b25cc3ae868f0efe241c3eb971727494d0e02b8055267e1db4506976726964ae428386d1094a4d0c21092cd140d5d9e34a9389140d3cd602a80531ec20ccc79a492d857e24b2bb2c055046207e4a3d550b8f6e542ab44c37304f5549e29093a491cf0dec13dc27b11ce247c919d2331381239e13d88e70bbe48cc4e7538dad421742957c181033548ce02989e29d574abc2ef85fb139d278e0d2814a84f709ec08f80530032004407d8e8c84f7014c13d8eaa932314ec2b9478d85fe549a13dc78d04f60f8e500839d8bc6277a13dc089023e5d940af80dd036a0ec40c78755133a023c4f1875d246645944bc87811322) (q (ReplayFast.packedGroup 6 0x178cb26544590e25112abbc549271555d60d996e6aad354dc15c934aaaab0ddc37d528186ee4a02aa4c2ff06da49e2aa2c3b50f19550e8548bb48243048486841478762051a93ac2e712261c9a8ffc6e524c1245e0d889168b0749d42a3858323fd2e6e2f18b9aaa7f12f435c45839e36160c2c047158b521c52a9bc7c503563612989c36d26314a063e293128df706ac9408544828f06940b990c3028d1be637c86fb01294dce37c937309f2482aa99d6c506b107463da86e70d8607447874669876e19a2a3ad00f28ea21a2a98c6e70e4554b611d88ceaa4f170c90a4943a1f21c6a0e8c1d1128554369c987aaa9eb5bbc9f854d7ac720252a69c019069d52d611d9214a8eb51d41ec54a7859a527616d8094a9330ad41184e6d9cda1ebaa42c76d0dee1ec27cfc7711f3d4cd63b78605266951861d68a64a79b057496750b781ba42da8a4c5fd079e46da2f5c0952296452438d4543a8c235d21dec2bf2062242c44183df11fe22d4431875b2246064c0c8853b05e24f4c08183bd279a075c2b9833b0bd6150a461c23b0da6529446194f2a8f70f5c70453d18eca4f449fb50ad876e0654856970aa8c317646b6545b84324e12a21c11d0291509678d9486a82b4f443d45365a476452c8a48094a29f1ee48a795bf2469453e17587b9229d3a061e487b928d63a0477cd64f26c93a061e487b928d63a0490c92350f553a061e487b928d648d477c950d0f5e1d0c27a86e91d01453e7d792352a893be61e487b928e2525c3d54de385ca453a4b4c7b903565cbc16985451f6a18a248fc5f7123d0f9e1e48ec907ce0bfc1b69629291249e41698ef88c33350430c8de312d234ec2ee8f351a9d001600297589f3700147cd53f1800a5d52668c00519a1153e002854ea7bb0014b7953d1800a572a103c005040d21ee002887a83ef00140fb4f75800a3dd29e4c00529e94ef60029554a403001490053b9800a5992940c00525014eae0029704a74b0014add514d800a45329c8c0052db1477e00291dea71b0014b244bcb800a2f2a101c00504052b1e0028ac690e30014438523b800a48ea744c0051d114e2e0029532a7130014a42445d800a117261dc00518754d960029750a1d30014874529d800a4a729acc0052c314436002910ca26f001489b5343800a5a5a167c005059d4cfe0029586a47f001491f526b800a49aa8a7c005229d1bc600286f0a64f0014a5a52f7800a594a96ac0052b854ad600295c6a54b0014ae6529f800a584a94dc0052c2948d60029234a4730014a534e1d800a3872919c0052b3548be0029498a42f0014ab45211800a55e2751c0051d45478e002959483e700140f94ed3800a3b4a8e5c0052a85471e0029574a32b00148ca51b7800a4d628d7c0052a61463e0029536a2bb0014a2d430b800a0c2a747c0051d1d45660029326a28300148a0513f800a44fa8aac0052549436e00290da85a300141685153800a48428a5c005245d44560029238a1f3001490b5093800a454a82dc0052295410e002905aa06700148db4fb5800a45527d7c00521253df60029042812b001404a4f71800a40ca012c00500493dae36591869ec70e9c5138e6100293cee1e991d49e6b00142fb92192a85378e4b48de329ad3aae2ee8d3a9bc725a43db8d3b0bba287c6a74d5b8c92541a4c1c5f7130528be86485fb0f6e106427b8fae92d325a46a0471b800a1edc38d49698c320e9c4dc85f724320564aa78fc712d23ed24dcc5db1bc526ce2fb87d92a5a175230cd09b145e26e44d986191aa63d8c6ad8cd51d56355c6a085f71e6a403c79d8a271aaa302c59082f7076e4f6c11d95ef120118664d98a2f0c323d8e6a08f45800a0eb42fb90cb1e6a459438f85270a3e570c88a48b38dce1ed445987a90e8a1d0c3b885d3250e580230cc6191a813cee00287712a853cd600285f70e76550a30cca07145e26cc2fb900f0f6a26e450697250bc6352c69e8d45181214dc30c4eab8d66350274cc755076249ca359c6e70bee256435988b30e8a1dc4b0092870fb1399e0a78eb89aff07549814669847619a26a1c3430235321e4ce8d5897d7177c6ba4ae18c5e54ba532c77113ad28d62aa952e94631b44b784a1f8bee287a517c9b31a8217dc3db8a1f92da3ebc507c745078d28363b8896c9417354c503c5e31a852806814883b13ef141c4fb49fd9902321a4fac7470e960c044f8cf0f21165802130c26120320abc3d549df8f6a574a4eec3b7233d275e00283cd2e25274e2fe90ca86b71dc41ad49cf843e51ca20dc0050f6a20bc90b936483a30abc0e8841b22b105d605781749287471c4a196008c331d6431682f70c31270600286c30dce1ed4391893b2d861ae48db87431e1d26f6002877126da46dc3d449bb800a1db43db936b2bae3ad436882b726c648ea4dccc7b0bc631f22e4d5c528e6161cb63441b8e8a106c2e491ca936f17846b449b58eda1bdca3b9726936726cc69f85db1a7526ce2ee918e93630e9495a49af874e57ec73349ab834a4e524c1c005074605644c1924b01f25d62357d00d0d5e0e6a4cec5e31a91262e6ad95491afd261e002854f2c3e00924c1d15105fe0e8c0ac935b24a6455a359c5f70e921d0c2e886b312b125f635787ae92f30f4ca214973836e4a7a4b8c00522b925b600285f72b9625624b4c54d260a25624aec6f72bf9) (ReplayFast.packedGroup 6 0x47a407e92f10ea64dd440e81ff03de197c1039195081a150a40ec0fd2bc6199431f881cabc71e4423685439d7a150a40ec0fd2db21dc492c881d2c2e150aa61c3692ba2050c1198237043641429bac0fd0d92496497891e90f6a11b4af1932aa3d34bc4af2802126ea4bc4af2854b23d203f43c881132db2530aaf2c77123021dc407e92f12db25794b6786670e922074b0b8da6abcb4bc407e96d923d2044c3c885492987530caf1c6011b4d530e3b887ad26561ea41eb96aaa6eb43242fd937524a147a607e86630cd618fcb6792f10e92530a089c7710d921ed4b2794e12762578c8a6874b0c7e48fc39291e9022649443d395b4a93f0f5c37a95e4a5e303f43a9863b2ae61bc43b896d9043e51a4b6893872c5a1c0cb6396cf0f221e64a73844113ae4f5448b96170e3a41446d385fb0c4d2fb63bc91812e8a4bc42d58d58974f2e9c347949e974f2e9c3498becaea3053cb1a52338ea64cf43209232a69b163c9a657178f323872b89c7c520815c160fe93e4ade72b04b78c5e31561585634795ffac2a57fab77cca70bb632daac3d5871b73177c6dc5647ac8e37c42d78ac0addb2edc5da84b117b95b6ea65879927c95b663bb87530c7a1b1477191c92cca556ca25968bad9e4d6494e8411060a5d4a2a1c5430d1e1a6cb4545438a861a4c66d56cf83fe07bc01256c7a796512c0ff8024a6a3176c9a840cf819e567ab61c74b0e8648fc064835899b7336c6ff56978116024c297525d87624972a99c0c9019654cab44c055251159eea498da6accb1d4c31e9572acc316842c78d9caca733446d351bd84b60a948de564da2b248fc33156499936165464f55e9ad9e34242c78cfaab1704340668148a9970d7417e81fd20961994194863f2ba1530e3bb958aa8031694a654ddd864657443354a0784b60a9404594c2924b0b9c49240fd81fa3774a008771105e57a450385210f79590e2ee8de09c1b375c2ed8e0cabd3500407e93e3a5ee17ec9f14ac9abd22b246ea4acb9596375c2ce8abcac73178c556562399fe178c6774acb8b52163c5654a07ac4658e43498d530d26281ab1ccddd2c4658a66fa8dbd8bc636f266ecd2b0d263372b11c6991bba1a2c6aa961f8bc63512a00d61f2802587c6ee868b2bfd392634c8e48ac3f490c6ee868b2c2958665d985e3178558562ef96429a931b44af242bb9a920aeab09cad90b422aeab01c5df194157fe6da85e31bd957f60218446abf716846eb55f99a46177c67f551b8d960b4439643c587420f14a8d55ef802601f2af6c6931a8157ae9ae807d259d577e1eb95d281e719140bc949301e63a22ae9c51d0a4a0252a9ed53d1bd556fe1eb8094ab73033419543d187a20252764d07f1d91548e17e8343022e032419354ab8d0219fc27f95de9967176c2ef8cb2a7c71f047d150798b4a26e26eec0fd1bba3aceaac87b50dda45bc6d34ddd9bba03f2529ca5314a216745dd4a538b1e16a452948df85ba237a727c4630d01377610f87750dda403c43483d70cfe1a0432284ff08d650ec04a4d75a0fe3aca5e9d56b295503f607e95eb2a462f4c34586951c9e1de42f0907899b7177c7274bd381fa548c34c8bd319b618625e9d5230d2a1a646ee8d7517a6548a6eec0fd29be1d2410f84651dd237749f195b926ee1c0c9c58095095612a405b8916ab0f37c42f08d9681fb1de407e95230d2a1a2c6ff95798bc641da9f0d5d728f6535a914cbc72273178c5db41f78a6e03943ad8007120222c40fb4d49a4524e520fbc1f70d0903f607e91392a461a646a45139a8f6572a07ed5230d161a5407e95871c9d416e98085031e5538b61e693011e560fdc9c08e1b8a062f96155809481fb548c34a869901fa35d45e9c6950d3255e2329cddb17a62b3c38a8cb083ef194c2b040fd81fa51840fb4adf843e08ca0fbc7792a461a54716905b043e1dd40fb8ac11be2376c5e38d03206256fc4808ca710b6444c0ea913883ef087c3ba95bf03ee177c5f241f78bbe386c6608adf0eb61c5207ed4612a461dd410f83692b6636ec11981f72056574c15c8ead05da414405b89cf12f21a5407e91439a06177c69340fd8ef21a5471680fd000e376c2ef8e1a81fb0da4ad9823303ee45740ea89011216216c441914305de465407e8313178d450e9f0914281fb23fc45a890110da03cc022814302e2129c07e814f08960e2c5a98bd31c5658d46584c47a3aa0f5c6235137835e44daaf5c777230317eca0a4cdb88ca47542fd92e70b020d2c66d4917808a08c21e5c1b107963dc425684ab0c46477422d918087970f2c1698916836706cc9c0c36305ca0fda1cfc30507a60d6483f8117073e007c9c054d78f6e3dc4a6b55e98b3a163c55d55d38eea574aaedc7930c51574e15482ab2dd956ce18495b2aa47570cae98a0d2a4550563db9414aba7574c34795c3141a38e43bc85dd20ed574eb74869b2b8651ecae58618ab9b178c55555cb9ee21c6a705ce0b0bba367aae3c5e319d9570e9219400ab7f0c141d3946507a656ee83f8358ab370f4c15d52e982ae4ba282dc77520220ec417e92892e9a0d749f2821f20b60d54b168116ab2b1c0c3808094ab0f1de42f09076a2731d6c10f81952272448a9bbc4630e024ddaa6fc21f29bd55f610b81ed046503de0fd80f6a8a30e94a284d6d8bb64b246b655798bbe35626a4c6951a92)))) (q (q (ReplayFast.packedGroup 6 0x3dc428087bd06a633a400389011216216c44183df07c2063c31385fd0f4e44f406c8227067a52f40e08f37286a444c2588f9c83834d442f182bf000103660c78753065e08d41a2834b297a129c32f81c1019a1d3c75080d910ae1c2c9a88ac090af3b447a189051eb11ef62fb89590a9e484c2e842258ee204440a581130f6e3ad42fb80fd073e033ca86821b109e0d040ff8225011617f41f581f900fa05c430d87bc909f41fc14dce9b06b105463b8875306c6416c1e68f2b02a25c2414d43eb81fa0d040ea8113073e052c06781110ee2244c4b6884f07a60faa427c1130ee204440a5896d019e03f41cf8913068207543db87ab2a1a0ac41f58305286241fcada43eb974e1de42cd86850f02240442d91131e6e5bbc072869b15350d4e1da82b907d656f41a9481d8e9217dcb8d89588ca7178c2ee8b3e8a031dec565868f2a1e194a224c3b3274d0d4e67483df10fe240c003c007103a1e021a0c0fd02260e7c067835307ae1dc438d94151f6a0d021a9c7b70ee21eaca8682ab2931044e08980cf24a10d3e54d8a9e85375b4c00c41518ee20d3c1a9821b27921e44a86411381fa033c0a5850103fe07e4088877915861dc43a987070d921ed4a4f811324421bcc0a887a7246a453404b963d089211c49dc90f505360cf41fa847b1a810a6e7f38fbf1fb63eac7b48f0109d60604028884e82a303f436481130de614040fc943f293e48843da80cf0296054411584492ba6033caf695fe844b1d4c48796c3019905463da877102221de45618fb901fa1b2408986f3293e1d4c19789d7044a11c47d58fcd1e463f847ed829b02a213947ab907f1e7e48d405e8189012e3a3442b4225a71a0d4411295d30891275e48780cd019256b2474d09307ed1406067850124a120763ac8e0c8a0303f436481130de614048a683408a0303f436481130de63bf43a5949f0f6a140440e88e9238a4534b1e48e98f6a1dc41ac82292c7a48d240ec0fd0d923bf428087b50ee21d2c089944b29c204443bc814b1586033c3a995b12ada421401f811706b220741148ab5140d207607e86c91dfa14043a58113293e1ed43b88359045211241418ef1254a3a54524869314751406089969524690f2e590869316890d26a928b568297033c08880fd06d20d243db839f02960f2c5eb83d707a63dc425684ab087614048ee8e6c829703f41a4814b03fe0da43b8875311d20fd440e834713c5207606780fd073e2072474c0fd029607fc1b489d711d248fc086814891d3275c07e814b03f20d241cf80cf03fe20741e981ef0ee21d4c331879914320d1c0868cd111d128661b4814893af03f40a581f906920e7c06781ff103a0f4c1eb877113ae03b491f49d792da1d4c33180cd034a1c6c0ae8979a1ea506a489c111269e1d6c3ac869b1ac120763db836917ad0e7e3db8771293e20bc0d7c81d0129052e1a48369029608cc10d95ca829703f40d783490f6e0da40678771073e18fc4bc821b2a1a0f341a5814b13ae244c04a85fd0f5213dc44549d7835e530a0a5c0fd0ee2033c0d789790f6e086ca86834b06d219ac366814a869303f406783690692275c0ff81ef143249425ebc7712a1a1eac10d82ab046928663b886c90f6a4e34b26810d2b660d4c11295df0891275e06780fd035e49421a4c0cf01fa0d24928414b846e0fac0a5497986d208ca489c2db046d0e7e1b487710ea6556c33286670f221e644eb82330ee2086ca86834b068a4494a61434986d21dc436487b5022606bc0ff8349247e0434ad995ad044a11249dc814a869306bc36481130de6512c3da83690ee21d4c9d8958b253a0d24379914d04690d2611283490892244c0a541af8d92044c379949f06d25a5404a40cf81fa18ec067835d03fa2862067c0fd28d21c0c3b8821f0c7604443a980cf0f6e06bc00c839f29023dc4b1b87a70c410e7e07e863b0ee2033c3a98111035e087ca348703073e1c049c396d12b3a11ac2368309002e4e84331896d0f3223a60ae9156835f03f4a3487030e02033c04a8771043e4e1c378863b0ea60da44bc81af046655fc8158e2d2d9e3ab4474840d2b7a198c4dec15d2835033e07e80cf03de07fc31d87710ea626f4a409652937b03f43788d410d36561a067c0fd28d21c0c3b8821f270e5b44378863b02221d4c9e594e70f3211b420689d715be0d7c99f823106d209fc17680b3019e05e248bcb37235a1bf425f4041807a01040bc478ba9ae17f4a0a446d8c764e1c206946682271ed439189bd0e490446089878b01fa044423681fd122e2e9a258cbb52dda1a3c5d984b117b111b6089878b08da245e623925088db044c3c580fd02225b6c5d341138f1603f408886c90f6a593ca4f914d25ee0254b1e811329964964236932b0c022f5a3c5c0fd0ee21d4c31d86f1043e51a4b68957329be58b438196c72d9e1e64a73844113ae574401f891705da02cc0bc41118222311c8f4878b24a35854ac34341846e0d0411851e9822203f43da964f293e0254174963c8f1704443c580fc8a871dc41ac821b2a190d0eb0b935722dd044607e96d925e20c443b8875323d2150c3db91d5219217ec23683d707a64944088959f25ee1c1427e91fd02ba0d0c0f796cf253a15241a3926286870d0c931874924b2556c3cc94f886870d0c1a58232a5ef1edcb2792f7103b453429384488a87) (ReplayFast.packedGroup 6 0x38e44d58ae281fb144c067c913079612c40678b9b1739033e3bd83410ef214e452480fd143216a41a795550d4a1a3c0678d87057a3382352cd81164e0af466f45398c3206be36482d50e36147c0d744b18796001c30c8913068212c45da8ba7174a2e7457b8b7316fa08ec31983530d921d8417b8b8924c21b4435292ff24b223740a788d90fb214e45d044b18796244c1a089d714320d04524875d01fa278c25894550aae1a3c90786331b0d278e1a08a490eba06ac1d689e30d1e033c3de8d8693c736043de8b2693af244c00383cb0c321d4c364971313ae2c8463e89e31815275e00389d72d1920763a1881c81fb03f43478c829493001c609868f182912c66c08b2719060d4c66f43cb8682001c34d869309621dec2d285b117860f2c6518c331bfe37f455e82bd1d7633fa258c4b10d260d04b0c44b18d261a6c489834114921d7425880fd16e2398c1a98d3303560eb43de44b1949212c454986c905aa4f4c0ea8efd0e8620bc0d74a938d261a641a08b691cae330c1a98cdc94931a4c1a0800710cf30cc2f18c22857b08ec1789027076e1f74437886d057a4254433887d10d6587419c83e10ab6184c86849139226350250ccd550d1e35624ebd3d303aa186477e87b50c56483c50c89d7164231f44f1cd5706a633524ebc5572015244e1a0869328021a4c1a089d717c61a4c34d834119b6001c1a087b50d26278c80593d303aa3bf43158a19044a244a50ccefd0d9242324f1cc330bbe31524ebc6930d3237d42ef8e4892270d046fe8cff07960d4c651490f9cba31845b68cc706a634ba3ded0bd0f020374480817310da5d42385c1fd246d06be3e081ae8de330842ee8c4889630b9c3ae878111fe218ca9b83b5297e082c9e981d504610fd6b018cba86830d04b6884b1068218ec3a980070de2243c6058d5716423564385950103fa1ef466a82bf07ea5a0463e47bd921e278c385c4b10de2243c6ac8b21000e302c5ce87bd03aa4fcc9e9885b10fa1c2c66a883b0c26354475589d68e17243c3788b9d000e302c3de81d527e6216488093d3075a1c2c3e281ab0df642641bb97068e172c843bc8d510b261c2c73394c48f7b1bc44878b21173a001c60584b11ab2355c1a094e727961e4469d87bd19aa350448985dd13ad244e15f82f10eba42ec1a991230bba037463e818f272a353a3ded0851a821bec3de83772b3d243e1a086f109621a6c31d890f2a0207f40038c371c062d243a99237158216c44898d0306a60fd4653491386da1becac3490f8de212c434d8007186e2f1cac3890f03aa4f4c2cc8ddb0ee64602487c34109621bc434d8007186e380c5e3890f1a06561ca7393cb0f32244c2cc8a2f1bb5244e6cb8b4905e21d741a990bb194e177406e8de702b253e2487c4b10de21a6c5e38007186e1d741a0890f03aa4fcc430890b1432244c9e94a19a4ca37c2487cbc7186e0bc43ae94e727961e44ac3890f122716c437d83771581243e85d80dd0f791bc61a086f103fa243c50c86f106821d4c00394e71a820fd448985e319a62c7c6a38c0906a631ea1fac2ff22321db41fa4a198de2243c4f1c9b91a81243e378834103fa243c1a084b10de21a6c2d2800729ce4f2c3cc942b13c5281e0ae89fd8bee45d24f1c5e30bb6372c59c8c2719e636bc1a98c9702b20bfc840490f8de2243c4dcc36d0df5243e378834103fa1bc4258834129ce14a41b683a9064a0cb407c958307dd24160d290a28de3243c25886f1120a001c2ed899d1372275e3b6918112da4e8a489c5e30b52163ca7393cb0f2241e469e8a93277e244a4dcc779181e35cc2cf8b250a260afcb4089fc92271e640d28bdb2e61243e4828b9b06821bc448285e3121e1d749e994550f02075406e89011216539c9e5886d11061e64a7c89b9163e334c0ac891518f5243e0038c08920b1bc448285a50d3612c41a080070bbe178c42b934f0f022404485886d1106309c9e9945503aa0374a7393cb0f3253e49a88cf31672056448a8c9690af144c7288d2718b22d941a98cc08de31db437885a51a8225b483c46f18de22e6c3788341000e350442b81d527a65a3242bc76d12d21d4c42b94e68de31bc4482c4b10d3644e242bd0c10882574401f95a68de31a6c258800710ae0754378487f8bbe316242bc3ad0d361ee43b684b10682001c9e585db10ae575c9a795c10bc6309c6d794550bee03749b248578962561a3ded099178a569a385c7791ae6144cb1a89fc8de34f4c280c5e3184d12c637883418c321a6434d83412dd10fae9d293f1256a5b9a1a0c3410c320fac3b68007230e1bb4434900f1ed61e54a55843f056612c4b8c8ed30a2512c61e4800705ce1c9c84984f51cf611ecace967523410fae34c85990b4a37521cfc5372da90d4e11d909e869705446184345a9a25c921a0c6190d361a643b98eb31bf2177c8c08e4c867b1d74178930a844b155c90741c1ab8e33f20a8c5e31841052e1b9875505fe418c9e081ed03f603bc7449444822706ac28940fd99961a4c64240078ee203f43a980070c7a1b1477191c92ab6512c0ff811300420c243a78cd101aa56d41e9908b122d044e362863d0ea65a2a003c0fd000e04460fe835d01b30bf48f640cf8d261a3c5944007819e04443b880fd0ea6052c08986090f6e0e7c1a081d503f207fc0f783eb02a208941da83d707a6)) (q (ReplayFast.packedGroup 6 0x37046d78da519e614dc08197150ae641d42f382010029235e07987792af1232e1b688cb05b2251209ac0f3026a561a34ec0f32b0d072e2ef8856826b03cc0678cdf019e11d432781cb0cda1a7446b96d1026a001c079934f190a336c61b8e03158227fc4fd8ddb178e2d249e9945503ae077406f87c70c6e14f49074cdb826a336a5b8c5dd1bcd072e06781cb01e6337a0e5c00701e64d3c642813503961e0447f886319b630dc7018ac11a06376c5e38dff1b2e5c54319940d0bba329c29a954f1bcd072e0798135000e033c3e281ca969b0cf489c452398aa42620e5c1ab075a1d4c8b293a7169a148c3a393832b82543407d83c9039607bc1874b4d875a1d4c8b281ab002607fc21e935d0cce1d0c40e95c12a1a0f240ae4523875a4e9c3a991650356148c0e580fb003e032c8ec808b05ca5a1a0e5c1ab075a569c8ab807d016202bc045862704625cbc1fe87a504463a740e54523875a4e9c3a9916503561984ad094a300fa02c40468627094e1e94a5e4135819e325ca7d8b7103fa0ec419580f1247e556c8ef842101ba2d340798cdf000e03cc9a780cf190a1e0448088ff121222c4431881319a630dc5608d971a06376c2ee97150206379c653813502b2063c8ec85232b79337e2c08418992f1d2c180830322b254025a6d01d21562d3407c8c9699bb09f49414cdb81e6001c89c850101e60cf4b794cd38ac2178c29b8da487d70db41f54ccb9c461a2c7134cc786da0ea43aa81f505b2552493c96e105090fae3b695d707d5330e081838a9983117c2544c978876471a126c24d03a5324e381867e992307fc1af4c85aa1e376c2d48ace990756f46f34c7d8eda25b263dc2f7070d297e52f85a10b5e296a549c6011525318e31d876d29ce128433e87031ee1160628d8581182131660038c610d16318a5e6c5a10b1e2f3262bd20507f9315628d852325aa38247b84c4787560b649404c11a3aa48b486445818a4611948ea85fb2192458c2c04c099bf2163c7114bf98eb61d746214bf5849a516a5ecc007186e1a546184525a0661ea2079c0f3019e2f6404685250f6a546a5f5c2dd0d965b440fc8be897b303cc16e86cb17b21ed43964bd981e6033c28e8bd897d308c4812828491d70ecc03d88ea97c712ac256845f088d2f6eba4823097b31ed436582d1246a1c925d3c37d13892e9628e86f30e4d2db631992fe96cb0eb4b278ef9034e463a079c0cf01e61b242e78b65229a423a5b2c0f30d922db2087c0ed242e043c0a242dfa46a396a079c0f3019e2d94290954127c62e9416f8f35174e2f5ea119432974f1a2c565801485bf001c1a782df15921e04480886d17462df42f18001184233b41a98dbe974732842f18c9085bf001c3458acb05be178c5d14ba5875a432c5b985fd1f5e1c9a5d1cca31bfa30cc67f835316892e866d38b9b8c0245d25c4ce152a792df66188df71686050467e4b738f4e453a1a7c759069d2dc60fe921094bf297c2d48c2e96db033c5b4ce1d004259ea5b2c0f32bfe1a2cae14b09861a0e8c0fe9081019645424ebd6932c2523669ea858090bb2fd458440f3819e1bb443480f30a421c9c154871a81e7403c43483b5230e1e64376876d000e1de42898da715ee479430088d915863aec8a689ab2bd25c6439383730cfe08c459c81d521ee0bc442e80f291b3369c3b691e5000e2bdc28986ed019e23648a6971913ae117ca49823103aa45749e98b3896af1b243a99240967352b4a3e4b3597de178c5f84b2597f6178c5fc4af7aa6a54ea55aca1903f607b44f14a9f98ae177c61a4a9b8a8e2a4ea58945c94930dccb7a4871876248dc50d832b01f221c4b804a1b8e9a0c0c6024a19876247b419680f9238d285650d968300aa0caa4f1c3b100aa471c19349d78d021c9c10e95d2935721a4b8c83d9055208d246cc6ed11b221a2489c377046d041643485211da6041246cc2e7079e1deeae9872689631dcc50a4341a24a111a067c341019e12c450c961f0d1e2672258c341019e1a6c3498dc70bc637fa067c4b1019e1a9430c44b1819e12c4352c6c90a7307f49088efd0e9653ea258c3410d261a64b1443cb927207d416e902504610d3e3ad875d18810b7e6e280fd184508962ee85e11c6103f659a8cef06a6324a067c341019e03f416f861914321d4c36683b3044a1a3c8b28bea844b0d0430c86cd07661d4c8b2822485bf03f406783b3145a1862112c5df1ae103f606783410d321a6c34980fd1cb21d4c3668cdb0766459207ec0cf06820ecc07e8a2d0d261a641a08dbc81fb0ecc36586930d3237d416e81f9051a01ecad840cf819e144c11280fd06821de416f8a190b1e16a41a781a507961a3c6b68d648797428c6b042df819e144c1d387c1262203f430c422581fa033c1a082252cda2e9c5d2868b05be2e8a112c0fd019e0d041e58a491432144c258868f044a361a258ca490ef2402c2ed80dd01ca35ac9ca81a5069d0f2e07e80cf0682001c28983a7002a1f049888d531af630446bc82258c66089480540fd819e0d0434c869b0d2603f42d28df51bfe1d4c16f40fd8d261a64067834101fa2fa4b368ba705bf1b2416f40fd8d261a6c0678341000e03f46318dff0eba0bc428985db2176390406e80e5272a069457640fd8d261a640678341000e03f43e083a7262237d462e875d05e242ec2ed80dd01ca) (q (ReplayFast.packedGroup 6 0x32cc0a08d1491af0004a88942911ae07544c886d11ca526461d88a14928b18143b689d710e2075446b85df0b52569246bc75d00024b4ca8848cb82063e9485348678eda11942a38a928dab37640818abe8c735d0467b46378f6e27f2302c7b72e491186012915d0432074c81f867e859f3c9c30292d4819706acad380cb259d09363a780cd0da904f610c824c81c71ee41e493352bba0b3a067c4650ee653a4a22400181c61a3c000800710ce001c067813d000211842ed85e3128a3072230c001019e04f40038c190bba251461642bd8eda1ee49a493a508021c0417292d4827b001c0008af681e738dca2940e181be232a000c00101c61a54ae1800101c61a3c34a80e11bea31f4a1940e181c20004071869501e6033c2c7813d19be31f470540e188c200040718695057a0384a8c4581875a0ddc0d1909c81c31d742ed85df17c228845118e4b27a6402c3c080350aae0384480920f10da18e431b87cd0f8e438c41481e904c6144c65d974b2c6a469c0c28152857b118400080e30d2a033c2c0813d057a2f049e981d50f6e572c10e95dd055208c215ed5550d2a0af22c0c46100021d74071868f0d2a03cc067878111fe16044f98bc1157627bc6fb82f127a6402c01a80df1196337c6ea48cb90c6040c853833b03720a7c10988350f9218dc29e87388b03038c34a80010bc62aac2f180e300021a5419e8bb088c3118400080e30d2a546434a84b18bc6177c6d9446188c2160400080e30d2a03cc0678cdf1591118609e858101c600043ae8695019e03cc465878111fe22d443183b108c233f455d87b72bae1db466f8dd502065c5465082ff1f8a3dc491d8cdb0bce26446f044618d2a03cc46582bd800e508c0a3c7b72bae1db42fb953922e904f600080e30d1e1a546fa800111ad043e3b68cd08003033c0a380f3027a1d7400387792da211842898da7167200044fd811f021e532452b964914c657a415e84b094c70ddc0d18ec094af178cb3049fba48a2b0a000c461019e051c09e8b392da2144c648875d0f02402c9e9890101ba075443693cb0f32455c0a780010bbe178c6db8b312c6a323a000c00111b353c46f7400191b217840009635191123665a09635193d1cfe2ef85e328fd12c66ec85951bdd043ea7584b108ca5394b4b84f70432043c2544461819e051cb68863b027a07f464b9501279610ec3cc832b0a26015410c81d30a4609720a3c0f324a204f606780f308c2337c31d8007028e04f40768e1d2e623dc410e85238eda324a0a3c0cf01e6118466f800713f6051c1de85dd128a169a1decaa30b3a362a0a3c0cf01c6051c23089fb11b2001c64896d127a6402c0ea80dd27961e648ab8f1b27961e44067800701e6337cb6887790a4625141be8ce90e7e17744e180011546362c1de8d948e7f2adc39f8dd093f7236400380cf08c2176c2f1833d128a2a9a46cc007019e051c23080f319be3244b68875d176a294c3c0890111fe21b445a88d9175217745de89458f6e575c3b685230bee4d0475a95390e060f6246cc5e328322be45278bab020614dc2b985e72962387407d87991a9a455c5bf814f0d3b0bdcb194461819e03cc34e846101c61a3c0a380cf2c32001c0d2813d01ba03b48058e1d0f22189446c85f7286923662f1858f1b411a760a380e30d1e001cb0c869d1bfa50d44a285f3a6f247f42f98f1b11b1251655e82f113b21d7456593d320161e0401a890111fe218c5998dd701be040c853833b03720a7c10988350f9218dc29e88f88d3b178c19e8aac8407575c4d94147819e07f464b83b1065603c4a7d91df22b2108406e82032156051c34e82190962477c21d875318c63a3c66d85508d3b038c34780f3019e1a7466f8aca8d3b038c07980cf19be1d743c0890b110623fc431890111620ec434785011bae33fc55e8b45286a5c5415f8f372a8a0f7a280c5e30ac214dc6d04203ab465b7c8ac8202821f043c8ac40e381c61a721cfc7b90ede53d2071c0f3000e038c61b800701e61404071c0e3034a428c1cf465182f20e9c8614581834a2922230cc110b021184255439f81e625144fd839f1b2e31f45b8439f81e64d3c4a2839f24524d34178878128aa4f4c48085570bc623e43288dc093f703cc46b940a928b038c067800701e60e7c0d29229027a0374076900b1c3a1e44312934d1b2e17742fb8de6827b06940a2814d251a04f43cc87931c3a18a400993ce873f038c003832981ea06941d881f782e64a34992414783fa325c1b98329064a03bcb8b413581ea051a071c69d026a03cc067800703ee37e43458dff01c61dcc232839f2ac1038e0fb80f3026a37e43458e030c5e2b045ec89fb13fe4d3c6428ddb020625145e382f12062402c90793d325f623fc07180df0a7a076c43187c9067620d414f8212928b03cc0fb8ddb026a37e43458dff15822f64067903111fe218c1d887b70eda575c1f58d032e2a329c17f8fc51b2e452c7b885dd19050fae3db83ea83ef07dc09a80f3019e001c3bc85db0bc641dc6d7877308ca0e7e2f98a9a83ef04d40798007190a25140fb8a6315e22b9c567839f14ad07de4a280f3026a2d34642800716f631840fb8c42969b25140798b4c99b717dcaeb87b726d61c0c91d494581e604d4642934f1196336c4a296f099b703cc0038500928b03cc3bc902d11fe218c45a85db0bc6) (ReplayFast.packedGroup 6 0x6ec1488265014600aca248f5103ca41a4416882b10621e0c42987e1120e242c164805d22521f5c4418509024e3fdc1f041358eda5c8c067c5831b4d03363b680f703fa4f2c3cc97050c7654043aa8c91087604d417f9151019e1d3c0668551028e144a09ac0f70eda18eca80843b192207f49e587990eaa325cadc846081ef04d407b82fd06ba1dd410f83550dda403ca4f86811d3e13fca55943b238904d607b813509460b9c73d837307520b02251c1350cb604d41b989ab01ed04d607b813507520db41738e7b05835024376900f079e424c393413581ee04d476982c087d753642f18c211b3e040c555434186825344a1143419b225344b2142c181ee04d4aac8104829710b42158c88820b1bb43b6900f2e320414a5541358a2603dc09a86ed0eda51d4b8c972d0cfe1d2437841358dda21a4b8c83d90d02022c78c8465233103de07b9011058103de09a83a907d603dcac34135858203dc000814b17f20d0409a877d1202232443684a30cb70bfca8244a38002243c1d880f5246e06940ea81732606053c6328ccd1e1a34d209ac34117f20dcc0008c090946380c317903b03aa418c09a44a397f200042c78559259a38aa09ac3730eda25b409a43418a2640bc42e414b858203dc0a58605029621743b9886717d90b0616082fd0eea0d7410f835106aa196c17e835d0eaa42c455a431f8c5e4b342aa873885830b0407b831f11421d542518c850f3a176c0a383409143321444fc51310bb215c2ef879d9a0630dc7018b4906a6329a251c3a32ac50d067218d1d189e32dc1a98b5c863f0c7c1d89564863f0c7c30c80f70946215c2c194b8863f0c7c1a0885d23d90d06232876d0eaa07ec9868a1b06810c7e18f84650eda53a4113885d07621e7242ec4650eda286a3cec755065601542c4c6452a0d0c7e232876d0d060c7c77483b10e921194b808326863f11943b686830e923ba418f83b12e020caa18fc4650eda1a0c34086b50c561d2477494e901ee075418f885d113e1e9c3ce85891cd642048ba489f80023ca4150890e90bb1d249fd85fb2c8d1c5e6bf92368de30ec43aa874f0c8a4e24195942525d2457236bc7552915179610f86d681ef179407b835d043e404417e876d0daf0d441aa865b8762548a2f2c75501ee0bf42cfd0b106ba2ad207bc2c101ed12ce0fd804306590b063dc865a81ef559c07b413f885e1dfa07bc0f7027e0dcca8280f50606510a07bc13f0eda03dc30c800105822a5c4b685e525661bc4259948d28062fea259c7b70966176c6158a5b0b3e2c122f2c0010eba1df4480890711fe1f5c43188b5142a176c42e8acf2ce22a4c5ac459f885e40c2259c7b705122c1c3be842f9216220c48387d7057e5894a7942c18c3219b400084a305822a7c3ae877d120e23fc3eb8863085e177c2888d01205227ea217ca212b490b06000859f0b760b0421784b30bbe14445fd8ee1057e2c12259cc3d280630ba217cc310bbe314a160c0010eba1df4480890711fe232446d87d710c6142447b921f0c5e544c99b93f9266210bc21289ef13f6485446781d909661b5c44f88a1220e179410985110e2e40a41608cf718da2a044d0810105ee0cea47bcd21214a1d743be89070fae0d4c81485111975167e00088d7128a0d243ae877d1202242c464886d11b6220c2cf8e3327f2298c6368a6b29b6327a2cfcd21213e23da09fca4906e6052c09f83a90f724cd41cf413f8eda460407b8a4906e6186409f83b12a0a03d491b830303aa2ad42338ebd0002235ca608945069201ac3ae827128be1df209fc0010ef2167c6078d730b4a16ac64083b70eba2d046f592cd091604fa524c76d14920ea41b687b9274a4cd4b8692d49493559c07b86050ef216b400089911f7a235c2c1c6010b0523de65d85d91969128e2d585b12b4903de251877506ba087c6dd88f701ee56ccabe802491ef292425182fd0eea0d7410f835126ee0f5c1aa8475062200043bc907f2a4649dc8e28793019240ac05b80b315aa3d747978f7711ee3baa56ac6291585292625194df0c8e36ecb4444a38762128c1b68ab50c8a117c15ec76d274a19f41e787a70e0202540d382bc89470ec43b69567094603d41b995050e96219c55a845f0cfa1c0438192172139219ea82874b0e9a1194a758a4927ae4fec381909289470ec43aa88672ac6128a567ce0f15aa5c5468d485d995629bc29b885c952721b40a0955d15c2345a50ac0010eba1df447f88b510c6241c3eb890111b621b44fd8a1516fa298c6808abf2e2a3762531c2f7028208ec1c3952719f1285664d8c9d14d614ec42ec1032a2a26ea251c99100021de45618fbd09462a7c3c1890b110628542ef885c942b30bc52d8bfb29b62c12251c77900022b0c4c88fbd0eba1df4480890711fe23243eb8863116a27bc2ef95a5142a2884251823b0896330c6564a219a4a3864b8a8cbe942b2c745889715169d128eba5823b266e31cc21084a3205127be000877915861d743be890b110623fc43189070fae27ec4f78def1a022afc6ec90ad194927ee58b8b0d167a5c5451f49ef847631b4a5b8c9e91af235c1a449919cde097c12e86470a45235e46b941d047632ca46bd511047632742ec8c9e90cf1194433860511ae2516a63943c91af1db4a7480010eba25143be8901120e21b446d87d70692235c2ef941d0bb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb163bc8001058a11a60238468858b5234000877d1202038448387d7119a23244288cd719ee34349fc8d0b10a60c440fe86a5058a34421e0c74b07812146a4680010efa038447f88b5120e233441f8a81151629f429b83318c66041c227867b06620e2a41fc001151d16f6850856081c30384592446183fa1b241e0d4fb242103862308475291a00043be89070fae233448088db01c2214430483c119ee343468886330da64ca4029975d0cee1374b0580ab1126229c2f185148783108c070948d00020f04b1181fd0c9e0c44a46877d120e1f5c4668a83058b0b147c043c1ac4600043be88ff116a240446d86331326040c54192bb265208e41e08cfd0a6e15cca9785e718ea3edc2de8d1687831df448388cd0c661b4c33c804f0fae5d7402980ab25761b7447f88632a2620fc85a83c12e152a0e68185e319e5214e541833d171d2146429842306220384a4680010efa241c3eb88cd152e193c0fe8f81228657e4162c633041e4aec36980532eba06ecb9e80ab058a21440f34a97a91a00043be89012bf2264c547c1031443046c7a849938c6600045408a8f151214dc510444b8ef211a2070c44b11be03844c986c9149b1d5492e49938896148423a8a392c46264c081948d00021df448388cd0dba0704000948d289e544c01c877d1212204c08d86091e9e134c67291790abe04da51cccf70bc6339a4c9ca810bc629fa070d48d00021df447f877906fa038473c863314721b24a258993152e2a04a678a4c94731de41be800114722a5c58c8d0b2c0a2e3a51cca4d1512581451c4a978206046c7a0444b80021de47f4837d08962a4e0fe86c9209610f49084a6dadbe3dd2225c001291a1df448088c92bf2112c21093371a41112e225885399ee177c684444b800252343be8907119a18cc254844b0cf6046c7a8810306622a0429b8106858f0c44383826303ea0b7449c8f811f92409401c82c71f4e214c10693ee93272c649cf8c6f04be264a265c6d32652132c38845098a122daa524c63328192886a97883e8327040c49381370322064c3fa46dd8c661b742288676841f18cc36f820e942b2d4c0a08cb081c327645cb8a8b1a1a4f4c070900a942318cc36980530cf227be15c820b045926ae6308c5d18be004461f49a18da63f04b6e499181264a6a3a4c0990e91259e3b79180928b1f04b9b490f8756555a47bc3b12e99233e055973e91431d04b7045f189c217c20cec0a903391e361d3878c86b71ee41ad4871816a475a433c021292521761c796b88f970d1cb814101809a0402062c0c50f9521560278e90905b0eb48d74803804228423afc4ed2cbd0eee14883ba8e9300cc8e846f1805244ca340c131272d18c60c08d828be306042f845ff95962bba1f9c0ad07e506760c0819c8b6304c440140118ebe00420f9c1f31431160e89896711751142648a8cc4894705045bf446986fa3fa2070c03510c60bc459980e0884b1094318865488c3011c211c77906fa107e0008fe886ab1edc21742c98f8248f2160c75d05e242e43be422f8bfe04641819254843b08742d485a514f9087654085b119a9084e0008def186a2afc0ca8926819b03342c785a914d90336535859d1935011e066921b008d051e7f78fc310aa3dba023c0cd03ea011c8a882ff2712051c09e805508be4e2417f87550eda1a0c89282c083a7107c3a28682839308640e94147819a25fc0fa804722a21d5417f911901e24e240a385ff2da200043bc859b1ea2000421f87790b36400430c83eb01ef10b421580f71831051ea228bf5271503de55181031b15033e3b680930e02575c1ec87b10c06369a023c0cd03ea0ebc3aa8047198e0db4989907b05b21e44b70931b02d21002023c0cf019a25fc023931924f21d343a380f708ca5c0207bc0cd03ea011c07b80010ef2051c63e95d7236d051e5618fe881ef0874166822e808f033c066897f03ea011c3b9846529d221c2023c0cd0426033c4bf81f5075e098c023832b03920c4433680010ef24e240a3852315860f6407b41c983920b22023c0cd0426033c0fa87552dc20c6c1648ee908be2f2c03d804685930874114931b095a12a427980b10129051e3b6875501e24e240a3874f0d06117c2a842c18432330402a4213819e03340fa83af2da21d543b6821306560af689295fc842707d43aa874b2dc2084cb9685230e0252741184213ada20874114931b007e560c5f196832c7613dc04a4135a29605ca07bcfa71fea3e0480081b9053e00e40f289670425033e066897f0002033c93c874701ee0b6c1668135143611a404a41358ef204d2067c0cd2da20ebc0fa82bd12fe098c1608a2f019d0b0621f87790c3200042cd90011f020b2419585ff1ea21e0c1f588ff085a10ac4318ce51b1632241608aa2859300e43aa831106065b8418d81191f7a3cbc7a88067037602f402681e510521f1c211842529b10b06b8a8c18857b1b2c16e8bda81ef07d411b40cd81ee1c2c07b81fd27961e6431d9501019a0db480e90ab0086560c15e40cd8eda03dc0fe93cb0f325c1431d950100021de4066962f065a0c0464b95d1081a21c409ac59b1fd103363b680f703fa18eca808755019a04d417f9151224a574209ac0cd0eda03dc0fe93cb0f325c143c8863b2a02193c18880010ef2264409a846d0452166c8428fbd1f023f24775811900ce) (ReplayFast.packedGroup 6 0x1df408080e082a3000436a8a2081ff013c211804700020d3c3be80e101fe05440c9c5e31b4505460278423008e00041a7877d01c203fc0a8808e832345942ef8adc82a3013c211804700020d3c3be80e101fe14dc080c8ff116a218cb8a81030ae6179ca0f85e30402325207fc47500020d3c3be8909102623fc43189070fae233448088c903ea37dc4fc8abf1bb237f4b8a862d194a454406e821311be380c38989a3207a00e40c984510db219da070c8ff116a24041a78d01151a34c46878d2d0c5a14dca97857318ee179c10092c0811f178c557404f81c2023c0278423008e03fc0a886a5020206420a8c0ff0002108c023834f0efa241c466890111b6013c04786cd079606e40c881bf1886054462041bf8bc6308c36683af0eaa00448b2887e8373304c60a815180a6529415c82392cdd03fe0008423008e0d3c3be8907119a2404464804f011e06e41e5861902a20d3c3be88ff116a241c46689011192296c4bb897b185630c46198b052a2618bc2129585089e07840ec86df0cf6084441a87c90a7e03fc2ba41b9869e18644d596710323302c6158c331abe30da0a8d3f902a1013e04780e1000240b448387d7032206fc2118047037207f40f3804f0bc60a4c4288da4852740b4484881311fe22d448388cd120222c4198875d01fa14dc8a880dd05262ab42de8574866314dc3ae8330809f40b448387d70002013c2f1899d06f63512027cb2714762c8c0278b2883cf108c0dc81fd008e06fc0c8902d120e233448088b10eba023c36681e70cca1d2c31f8ddd13910a4e2f1829283cb07f40f2429382062ac40088aac83cf0ebc0fe8001065a39a406e842119a6284428041e58d9a0f0433241bf88461a940dcc423008e064481688ff116a1d7404786192ce258a42f183eb1b3e113c1c5419181c240b448387d71202236c46480010846011c0c885cf151e08320c8c423076228b40dc8423008e038481688ff116a218c480886d0eba023c30c8191157637546fa8b7d19422f5c227878d076a232a0c8c75d00020644a2741b993be108a0c8d02d11fe218c480886d002a18644fd8141029504de2c18b9c811f06e42b080e10846011c0c8808f020300041a7877d120e1f5c2f18c2716060dec611408f884606e42b080e10002011c0c8847514da0d3c3be89070fae2334480831103ca14dc2ef85e312ea309c9a38c211846023c95d975d11f2513c21384330dba06fc8bc855f14b2242c441890910264224080813683cb0d3c3be89070fae23344808831187d06e60c8856108d200040c88423008e15840dc8a930a6e0ec4000834f0efa24042ef85e3268e308460f85db11f2544c00a8521183a0bbc0ea8637065656f42fb93e883730d3c188826303ea0b7449c90251f023e9c7e481b90526084441a882b03ce0794219944e8ac303842118047032230cc3198001069e1df448387d71202236c2b08c3706f62c145368c3118323114a274561869e0ec4000877d1202236c60c8561160a2bdc3e093111862513c00a84cf296a2fc22b0c8df0bc230ba234c5e318350a9e153822285f7178c55241918002038481689011192236c48387d70322108c02382fb0b9e21b423a846903fa29b42b08a150bc621466d0837b165915868168901116244648a8851301ba03c42ed91df0842158429a85e32a9e366a234c311205a241c3eb88cd12021d7400084691063236ca89862f289e178c2198da51b420dec95d86d3265206ec33b960b0e6f079441888968b9f376c6eb863306f64aec0298b3d04720ae4b378d8b0d9a311499b8dd488c32c2470e42fb884603840c882fb1526064423084698bc6367a230c0010eba544c0ea902d0bc623fc2308c8b05ee0c7a230c3b1002a1b2c16e85cf05aa1136146807901290bee2268c9b05fe0bec2308dd485f7113464d82fb1b1511361a9909f2eb62cf217dc7551ec60be62f08dd2858b178c5d542c397762cf40a0960519363754364939e8323038481689070fae240446d88c90002108c023883f0322083429b902d120222c416181fd192e0ec429b832b29f6037407885610842477a161d63907620c4481689070fae24043ae80010c66041ca9782ef05f60be41618ae714e60dec95d8053148e08e415c81f5263653f483842c3a05a241c3eb890111b61d740009513289e487c2f1842708660b0c00a8a7906f628da161c26303ca246c8f5420d957a2b04319837b2576014c51f8239057259bc55186cd188a4cdc55d4191832240b4480875d058608345498ae2841b14dc317820d2a5e29d2161c5370002041c17784610a6e1d7481689010c6654bc16185e314d10b0eae6820d8eaa178c7b185df1551064655e8a9300021d748168907119a1b74107863312022aec0c8952f14d6005436582dd0f6a0b54ae9872c832300043ae944f2a2600e4816890b110623fc431890110da14d439b853d0a762adc0c88a6b076e3c349dd909f047e0f7c19c80a7124506463aa8f6324961e343cf95f28273178c527404f820640b447f88632e2a242440989070fae23343ae8633041e1b741bd92bb0da6014cbae86790586013c106844d04820644420892702721f8c01496a481c3523400087790efa240446480e1058a2fec5fb93f9180211a45fb8bfd291a1df448388cd180618cc2278011281e19ec60386d1041628b4924900725ad)) (q (ReplayFast.packedGroup 6 0x218c599829305421d4c109831f87660b1e36691648543156c55d4293806a1dfc48088db0c5e487c96681db11f2030420491832311084e109824194a2168452a42138eba1dfc480885b0ef242a4559855b0423178455c4125824a1d4c36683b3001e0844000812922ca16bc2d487790b46327cacc85dd29a2377a092c001001e08443bc837d024a084a094c75d0efe23fc43182f7076e0ce40949650824b049411fc96714a504963ae877f1216220c47f88631202216c17893f321520754092812f067627bc1f242138b5e16a42ce875d00021dfc480885b13ae2efc4f689e90c5e4b3481d82f1215200e40ed88f901be56642ee96628423079c107c00f0ef22a0468985a112ce2a1a0f3c00f0b5e16a43bc8d1312ce33ea0f2c4671809072e2fb89ba809332242878c9e801f01244b38af70092003c4b3819391b2178c0c8c5df1b6d03fe0fe8efd0c7e1b24a25904b08c257448a840fd99e2178c680400f8002012400780ff0322108c02381e50eba1df448387d7120221b44b38513113e064c2f185df01fa0d4c7868e67069103f610780fc837f1c449a941938a2606fc3ce8eed14ba12bcb0b88d6832300043ae80ff0efa240400780490846011c0f2896711b6144c09b81cb0bbe2c74691926918e504de58b8d0319fe49a463641018a225d7207fc00f0d9214e4211400f826e0644007804903260404000875d0efa242c44185df0bb6079c2898ad901fe32ea0f3d1d50f6e0ed41a283df1c7a0afc5ac41019a5e04040238d2b1dda12bc2ed96171a2d064e09b8191001e01240c9902d120e1f5c48080010eba513c00a862f03ce011c4b385df10ae1554a978cbd041f0dec58841e7a05a2404000875d289e013c00a862f0bbe1554302952f1705064e09b8191001e1d740248193008e177c3178001139a259c42b8d23163a1b4cb9e4193802a1d74000877d0bbe240442d86050325064609b800f00921ed410781e70a260642107c0150c0a0642100c5df19d5079e1a2942283272e4c9fa8b1c826f01244b381370962003a09bc049001e00042258047205a1d74027944f2a2618bc48383b304c6054409b89672bfd04de81689070fae23343ae8563026e259c6dc413780721b4c95d975d0cee06ec39b9672809f40b447f875d009d0406000875d0efa240442d8a892a562e52027c2f1063d003e0248137205a2404436800f16fa064a007c049001e011c09b8101009d06e675e92712c2d0406000875d2a26513c01c902d1202236c90f862f120e1f5c43688c90ac600540df81b90c321094080814a837311d400a80012a26513c01c8605032206e43ce41bf968a050465141b986f63bb4bae8b410bb244ea0c8c76f0f6a2e82027ccfd00021d743be8901002a236c4368b1718da08ec90a804f14c504de00780470092000409b81910c3206fc55d81b91bd61edc1a28bd6837f40b44858883120e1f5c466890110da23240fa83af0eaa1d74a2791311b2626846cb86cb2c565a7c0a541918002003c02381370092064455d81b91bd6237c66f41b9a2fe0edc0c9c3411941064623a902d120e1f5c023875d00920004a89944f00720f2c4b38da7285a561c2dd8eed22765d720a8c2dd0d961ed4a2c89ea826f1d7467e8cff0c5e1df448089071192236c46687d7266e083c67282c7188a340a080d02d11fe218c480886d0eba0bdc786909f047e54bc59980c7125903fe1a983b722fe2d82007c75d009200043be890110b621b400780ff02022d0c5be8ca10a261dbc86487b70bf610bc88a8df8820300043ae877d11fe218c48088db10da216c4648563266e4c0c0478afb028200545c0408fa7ea023a07fccfd162e4fd45c640e189462be2027c4af2c2d003e0008049009e003c0708d910bc22f5c2f98dea81c3158c3ae877d12022324981933704c623fc43188db10da216c09b808f8072487c317875d05e242a40ed920f1666102406087cf0f9a21143e985bf0b82150490a8f0d053a0902007c00f2486259c6f5400f88ea1d743be88ff10c6240446d885b1192158c317921f266e4c0c00789671671003e01c875d05e242a40ed920f16660304007404f99ca259c2f08cfa809301240278c248093013c02481931bb1012602784230002011c1a7877d11fe038448387d710c603fc0808151011e00041a7877d11fe14dc431971503fa01242f18c948093454488c80dd01e201248ef41518bc633c2080c1fd00022afc6808b472e2a32948a880dd0426249c0c780f1223248fc77e8e032052141cade92c481ff108c07081fd0002011c1a7804f0efa242c44188ff10c6240443683af0d9a03fc0808d0f2c5632bc2ed8e0f05fe1d5410095f70f3e4da2080c04f0846011c000834f0efa23fc43180e103fa1b3407f83af0eaa20fc0c840ff875e1d5455f8d011bb25c54652915101ba459410940e18002108c023834f009e1df4485888311fe218c48080e101fe04040a8886d000238945a88e210c5a0a8448a8015195d05460278423008e0d3c07080010efa240447f886301fe14dc41f8aeb15ca18b4a97801514ed0406000877d120234c46878d2d0c5a14dca97801518ed03fe6fb8abf1a023764b8a8015194903862118047009e03fc0a880e11c4a358c0808e2081c3013c211804701fe05440708a9d15d62b94080c42d123903860278423008e054429b8001069e) (q (ReplayFast.packedGroup 6 0x4a43bf890111fe216c06780e1024a178c5d796d1215236d42a98a48824b1b343ae80010efe242c441890110da0ecc5df8d8f21fe17740ea8ddf2c5653440fb8c8081c30004007811f009e033c2d585a10bc234ec0fb8da6819f1d743bf890110b6033c59c82112cba42a2067cb390422490a027c2930252003c027870b0249013e007808f0526144c094902d120221b408f8001009e193c3a981e901c2369c2a382a12b0e0e2caff9617019e18ec2609675278d0a8651687930ede2e6a0f4c5e3167217840f48c9e8527003c90d8b3907660a4c150800121fe0754366834885430ecc5f54293801e04a408f804f80020a4c2f185df1672013c6d942939672013ca8c41f790ce3dd20b8d61727aa3af2097c2d10899023e007808f06520b14097875d02e200043bf890110da0a82097c08f076204bc00781a501ea07da087c63b021d04be149812f011d0a4e0478171001e0b14092c0010a26049414942c5801e486c04741e783ce16942cc8bba83cf2e7c2c78b9c811f023c0f3800f05f6163c16241459b1e16546c5408f8eba05c4000877f1202216c85480dd03ce023c007814505910cc66ed85991ab10b263ae80010efe240443682c90543144c15042c98ef21b345b48592854353240a08a572c91083e2178afa83cf0cc404781710002003c15082c903ce48a40d2875d0efe241c3eb890110da0d4c2f19419041e03821a9cafb20521edc7a441e7811e079c19842c98ea61d74000877f120221b43648a2d273e0ecc16442a18662003c3ae80010efe240442d82a121510d26b6895872bfe0d4c9f38a5c86630cc4047864f0eba05c4000877f001e047c1af85131672561c87f81d5071657fc9e5876d0f2210bc1a485df073b178c598438b8eba1dfc480885b2152241c3eb88ff0c660deca06855706910d7e1d9808f0d9a0cc4b6881f917d20ae41a9d5ff00a6561a1a4c1e916190cc61988b3886831b2447595b08663023c0b8800121fe0754a71875d0efe240442d90a90c9e23fc007811f145a0e9caff8633281a155c0f48c9f0587178464441e9a1fe1d743bf890110b642a401a82f111fe218c4368353076e3c3484f8339018606ec0f4880701d5023e0078001011e0b0c1988bcf0b1e2f02198c75d259a156417dc2c7034a1edc31285f7284d0b1e5e68bbb0b2a2efa161c75d0efe240442d811f042242a45c482a181ba0512047c2a1011e50445e0408f8542023c0078001058e0b0a164cfa901c20d4c2f18afa858f55043ae81a50efe241c3eb890124520b1c4739418858f2ea4b9d85dd1786072c5de42c38eba00043bf89011192513c2c194b28543003c047875d02e200043bf890110b642a406e811f009e003c0d2875d02e200043bf890110da2f5c15093951a720e745d142a18eba05c4000877f120221b45eb939517460d4ca098b7c811f570c0b88001001e047c59c804f8eba544ca2780390efe240446d921f0c5e23fc431886d10b60bc485481db241e013c599808f0a7a14fc8c2429387ea0d4c852420daaba18e20f3c753063d05c60078129028a037407a875d00021dfc480885b21522e2a0a2c1a5028a4a340b981710f2618a49778013023904be385800e8253552c67d85e319d504963ae877d1202232438b400f801e0494094911114c104a60928129001e2afc2d08add12ce0494566800e825304bc00785af0b5204940008d011bde04a465292c9258904be00785a90b3a3764092c00f024a1de42c8896714bd04960978125001e079c10689670eba00043bf890110da1de45b385130282563210ec5a114e10836097800f041a163c17d420d801e0004092812f03ce1de42cd92470eba1dfc480886d0282033410e8ac90526294c17f94fb074e241c3eb88db11922a8c2ee8ab710ce056491f90831dfa011c10642938eba1dfc480885b21fe42a40ea80dd1546177455b8d4d002e0d7c21e9170843b003c0f3875d00021dfc480886d024a1de49238141019a2b0c09792cd0ab22a8c2ee8ab7041f48644b641e7841e04be00081e7001e04942d485af025208fc4b3821d0ea6049400785a90b5e00040f38129047e1d743bf890b11061674066812f05fe53ec1d38b3d1b1617742d388670f1a056491f83b521063bf41ef82bf190904be2d4859d167a1d743bf890b11062404436885b14a60b0c854812f19090876007875d024a16742d485af03ce0004094821d12ce08fe2898c9e843b00043bf89070fae240446d88c90ef2166c59e8dd315920334b0292cd26060e9c5dd81d51b16011c17f832b09a613642e7852124b605a4784412f825e20ea109ca810b422a1a108c75d0efe240442d90a921fe23fc43182f116660a4a092c3b3024a1d5410882c70422084c3ae812512ce00043bf89070fae240446d800f159218bc96689df043a163c2188aa4843b1de40078c8500022a8c62280470bfd0846109875d00021de40078125153229b44eb92cd156610c410842138eba04941098001001e04a410e85a90b3a259c000877f120e1f5c48088db1192003c3aa80cd0592011c2e7421d801e2a64536800f0b5e16a4000877f120e1f5c48088db13ae18bc96680472b3237b462289df1be1084e00781250002079c10e8a810eba084c5368a8884274b342188a7e824b003c0008125042608fc000800f024a1d743bf890110b642a417893f311fe) (ReplayFast.packedGroup 6 0x14c61d7928e89470864b7f4127824e128c74b444b88960db47fe450b999208ec5b7447b88f63262282c41720c252f2280d6fb273912ce6d5910f1b5111860bc8cdd08c201f2258c69526a512566d3848b82b2153425e85d6890312e4282447b99ea30a459d81411b990b2670282c91951118604589c48753105455a41e58c9207920e9c64503a50bb615582ec86db0db41d48dfa889b1b9400e4429a816381a1fdc1fb25c90a9e11b82a704650f9e3a181e4875310a42168dc286db10ac2168d988653408423042d38d122bd20f9d1a106410796361957b0d71050e1d4814306da0794194924f079e4b547b889d283cb0ea41b687b902865c340f282e728122e9496a41e587521ee40f281f503e607f436b41f383ca07f40fa81ed02860ea41b6875509022ad40f9921907cd07ce3dc970d089a07cc3d1908b08f64b520f9d70d07f60fe416992dd03e512060f281f503da1ee41d4836d27ba4e948458ab52e1a4fc437e847b89720dc220fc76f0dfa40e21f7c5a907790e2e00393fe86e31924360435f95a224744eb435b8bb631421a9c45f224a12a20f9c3f1012a116c25484ab03e61b3c209910d0d810cb6231864325610c767238e068447180c2e841e586da5a141b6823702860db498a961b05a628640f2822283e7103c87484a483cb117cb4184ab09ee4bb20a1c35b06da1bec1b6831d03e6008c1d481431efa0cb40d181e506be07f43dc835286bf050c1b6831d0752068c1c581a705a642ac04a87472c4213fc50d432d86da0ea41af836d063a07cc00b83a902863df419680f507de52ea196c36d0286079416981fd04450796010877303c90c761b6814316ca0c741b683a9065a068c1af432d86da050c97a85ad05a10c76173831d07520db419380f901e2540c0a18755156a55dc97a85ad1ecd0c76196831d06061d1c1b68143075207ec3df837103460fbe66e8178865b0b9c19643e5885610b4595432d86da47b43a383a9028652ec19680f10f7e0dc63a3874d0c3216b4602837107de0f92111d31504660c0411143ef8966560a165d39b0fce1f44165919d1f090e2e86c95cf0229049e78e812d024e3c521a4c3ef232e089611283e5093a124424b8ed6864311ec190848106910b46294843f092908be361872c844b0f94112849309163b9a112cedb09323ffa0a1c2d1028610fc0fe8143087e4214258859b044a0ea4b0d8ee302320db437d84b30716107c294850082870ea40a1970502864724258859b044a0db437d822f0a520f9420f85018a022a82284c667158a190431f80548a03359c60b84612e21050e0a187c50b2612540a187c5044a14a2258c0f529b9050e4dc81430b36089429484958c320f961f28495091a123c77544959dca125480d44619b12352c2878d76844b0ea4516843f08c21f0c1b6925707521d5437d8a2d0c3208943e191c309e61c6493a840088c31f0c0a182d10b360ea451684608287068c07a814289473ac47524483a5aa315a221c4431d6d11a611d92ba82573e4c0958f3888cf5acc3fa80991dfd118623d861888a3114433886731fbd11467c6866f1f3111363e19272889740846e78e072a8e3952221cf8d09063e42219cd431d9110964b886ba88473b5430c43f59eee3bac0938f5087cb40047fe849b1db10f2e1f7861882870dbc1d4814307f50f067bc8ef304d23e0a1dcd0011dd611ec247900720350e2e2208529081a0fba139c27329050dc6279853086bf1ee42004143864e1f2c0a14353adee0fe21a4c3210885089611283490936123476343499d9e123c7ea43298f8a55d217dc56f1fbd08f611e8fd285a30dc482b42c984762d2a162c50b1b9d0a862948fe2816b02d4297429385561c1211fcfdf1f3219cc7f6423d9d9a11f47ed42259fca3b2c24a8fd0820308946d585d91b69004608080111b39084e52185dd14790846a0c955083ef2c3c2ed8b0c83d31dc44ac4191a52a3a2499f41258eb6511a07ec23d0771038610985af0b5233ea047c1d504e1013e4f29438801f023c027800f034a03842f185db11ce3072070c1a5183217744738c2c819f444c5f940c583aa0d82047caf7009f03140278bb505e200043ae90fd01ba033c047864f001e03f407081a51b5a4e5464a85e3194903863ae877f1202216c9f9890b110621b448a8124811f023c062c00f019e2414194408f811e0384027800f176a064408f80c505e200043ae90fd01ba06949ca81e91c7617746df41e9800258145ad4191801e047c02780e1011e2ed428980c5800243fc3ae877f1216220c480886d0a121d74000877f120221b447f886305e243f487f8035166658140ed894f16260edc7869027066e1f5419c90af0522090c47188410c5a0314af341258eba1dfc4858883120221b487f82f121fa00d41db90272e3a0f7a070c04f024a003c067808f0eba00043bf890110b6038469c886d029e3c3464a8159283e3652092c08f0eba00043bf8901001e033c027885b01c234e43ae80010efe2404436814f1e1a013c2ee85e3194a05646f240e181ba03d4aa140cf819e013c0c885e3019f013c46c408f81fa013e027808f120a003a027c0cf009e1d74000851302521dfc480886d024a07a42f180e1166107a65a08141047d04963ae877f120221b42d085e1165603860a09720819f003c90d800f011e013c3ae811f0002)))) (q (q (ReplayFast.packedGroup 6 0xcac3a681d9059a0b6c6d380950976088a0ecc03912fe07d41d7832b0e96050c00786c7051a14e403c807b04962f2c091c09509721bf435c41119d163c5c75481231e6103be01c81f5028625fc024403981de044401c402b805659aa077c03903fa050c024cee3001d011e892838c8073012401c804701b31b0c8c3403981b207b401c80ef05fa01243aa8771066207646d38a4d0bf61e121b8c52108310cc6077877101b207ec0f682fd0eaa4a2407882bd0a0a087211ec75b0eb20a242ed8dd6843b12a4190861883cb30ec35d41d1a5ba1c92079c9712a7e009201cc0490d8603bc17e80390eaa515c3b880d903da07ec47b83ea81b300e406c80ef809200e43bc8143001e1b9c3da86c301de1c8c0e880f32192007428f859b0c3211c411e41d18092050c007833103ca07b43aa81c103a208720f2c14303c90cc60248143001e00e483189f523d9087636187b50dce0dc40e087290e86564cb0041e59166180c8a6893a81df0cc40248143001e1b0c3da86e700721d540fd8723043a0e8c9e080f301de413428f8527084a455442141d18e8607940e89600843b07b410e907286e3070482283e6866300e4a5d421d8e8e1d2c4f84049809208744e78046850f0cc42c785a51ac908761438049007208741d1949a843b00e410e8017156908761fd8287043a012417e8039028647b40ea83710ef2012410e82fd007247b40f6845d0ee21d5455a8207082e4b9c2fd8da686e31de40668acd1592344c923837119090d463b883d704360d42213c48b15690a1e02482fd00721d541438d5b15690a1e3bc8049043a0fec21381d5000e2b2414385fe88bb1dc44b68ac30b5a18042a3845c884f012417e803923d90fee808804887d725c401288c10d721afc37f825886e308ec426434fa86a176c56d421d809200e40038fe883b34cf4326961682b718b433c4137826e3402024c0390ef2050c3aa800f00920bfc83181d5156a54146ad8573069e050c007875500920bfc01c8ab520c615cca8281ed043a07ec0ad83a3001e07645eb434f959217fc29f834f22d5012610e87b70286003c01c834506960122011c5f729622ad40118017130d0d2e1d880f5297606941fd8460868b1db437b8643068a19fa10ec0390286003c079834b043a050c00787791b4e570caff910f156a075425e94bb2c2e2b0a1a5c1430eda1bdc3218345156a1a1c011841506e2422c4da421d8286003c0798039001e1a7c6d3958715ee570c92895ff0b761e0c887890111fe242c09481d510da218c441821d2976109a1a2c6430dee1db480186bb29aa51da100cc610d1e31720f0c20119c9074636187b50dce24ec39195930046411201cc14306ba00e400787b51d3107063da86e703a21ea201cc35d0286003c0f0837300721edc024c04909662e8c3db8bd7068a0fac1a581c105ee0edc97d44b3ae4a2b22024c0490f6e1de4b928d13148214f42c880cd0eba0edc8f3404980922cd43ae935f0f02241c48587d7110612cc63585e318d912ce34a87b70966322458685dd205220ec2698c9c89671edc2ed85e3161612cc64644d38bee27da024c7b7001e15546748b250bee0d1448c948f1202241c47f87d710c62a0c3ae8695147201246728a8119fe5c2c48e83b509a657543d740498bc614dc0248cee8aab1edc007869f0aaa4d3c9a98781068a23fc431856f0bc630dc6ed9715158115be6138ab12e2a36922aac6950f06240448388ff121621b43eb8863110615542ba804f160a30640e590290ade30ca2bac75d076e08748f3956e8aab21b434a87b70bb6178c10e89e5160612ce2fb8a00843b1d749dd82f7213e0edc786833725f6479c070c17b0186054c40d81bc809318b4a97403982860d7400781e106e600e407089d72c8e297c52286950eba0afc8f3934b076e01242d4821c8073050c1ae800f03c2561cae1835d15ee1d743c0890b110623fc4318143001e1a7c1b981290072109c84f83b7066e479c4714427884e1784063c5e3193d00e63ae87811216220c47f8863120221b40a1835d001e1a7c316891d221e00e42598915213e3c3417b952f066e06f403381bb018e2ccc204911a89670dcc21385e10aa9109e5858c8f29b629a20f0c755074603cc730837301e6260c0f089670b4e17742ed83bc83c303cc1d1837305fe050c5eb81e122a215840ec41e197ae0e8c079837305fe050c08081d999d2013c9a9875d205a1a5448388ff12161f5c44185950aea176c2f18aa7165e272c2598d9b1b56271c84481e103b2479ca7985370c5a247438983bf0db21ce4213955e8aeb40b4485888311fe22d448387d70d2a1d74a1a891d221e00e42ce85dd16562a8c6c589c3137e479ca7990292112040c29d83bf2d8215d443b844f1251167659f8d8d09a640a22cac7b70ede17ec864841f1f8a1b449b1923a820303e4078897106460bfc3aa876d0dee0404251415b8bee056c4c3458392fa0e5a11ec43f04791256115893a81e703cc24a8ab48ae719243b686f70203105c33e40f38ae645442b081d502860bfca8294a101e6443c08045738eaa0e8c17f80f901e225c46d38005a4320564002874e8adf134c48e4561844e51ca2abc5e3169515562188c9e8aa729c42d48c9e8a9b38042f18dc8827b191c09e44a380aa190c251453f95921a54642453d990a52ba29cc6c72cdd) (ReplayFast.packedGroup 6 0x585c30080fe81eb0ec407a81a306de281420091b902f104f62d78eae825f1b2c09741058356032c4de41019bde143c6ca40f99dd6243478540f1a5e60982066c7b9079e577203bc75d05ee1f6a02ac45f0659011e923853d0bfe03342348acc807317dc9654023a3920002002c02300ee00141ae93ea800b53dc01c807705fe008c3aa80050b12011c0fa813d00aa4542023c755004601dc17f8039000a162455a83a3008e454488c84a32712015428981c904a647542fd95d70f6e45941f4839312f248ea023c077156a0bfc1d1802322ba1584a5440398cb601da002c0230eda01dc17f83a30eaa04149c480f9007205640028cd103da04f4101851280731d5403b80230eda0bfc08293890e9e03c41d180390286011c2a88417020207d4b68814709523dac1664147ada2098c3b686092bae1edc8b294a71f8a02548a5809700f2506c14192872b96166c19081468203074c03b81010a25074e03b82ff00461d542b941018eaa01dc17f802307463b4c8b2810103fa15cc367410180ee0e8c011875522ca3b4c83194e702021b3a082c0230eda01dc17f83a30eaa4f048a881ed03ea1584113908302aa457494e84171182074a03bc0230ece008c08282fd0eaa167c03b4105828601dc302822a80ef008c3b3822b020a404401181050eea0bf403b85e4826b1bdcb18950b04960f62082c143004600e49ce87b70eda27f203bc22b0762008c1ae876d0286575c3db80770e960c0c18d8a07026a1c0c0f94077828600e4011835d07621edc08281f500ee0cacaeb876d01e2281c4d9939c820b050c011835d020a1edc1d8875522ca1db41a286cf03fa539c0fd83030636281ca7c41fb8286008c1ae810507621d548b283450d9e07f4a73863b0eda0caca7d824d055a011a03bc0230eda1b1c37b96310b92482cb5b84bb097a01da0f9c76d2a16535433f41d98a8e4f1a093c2e912890226369975e8047076401c808900460bfc93c906303da140401180890072109c9ce4023a9ee02240119279060625fc01c814327fe1d1c3a68228804753dc115802307621d548b281f305fa1dc4b82928927ca0af436780f901e207b409390c906e21c641128618824f1dc428281270952108a0f9c755076245943db8023011200e40a1834b054e07f40fd86cf044607cc86485fb2c9e1bd438c923a83e756040ea81f30a424e7412795bc83e710fc2cd83211f620b2416d81f3118e44042f1847a84470ec419391570606088c0ae42a7828600e404483b1054e0c92011c023007253dc9ff41118ed61e22011c08900460442190c36d13150c063b8882f229a0254293973885b7142c72f42d189fa1ea2166c43f0c32164c294844a851b1afc35c86ff25b5076604490ec837b245c20791ac822343b40de40ffa7aa2a6a044c0ff011253440ec40ff86ea00e49ff835d011247540a190e081130a34166811101f20dd401c80ff273a17dc04440ff8eaa0ec48b282cd01fe07642fb8983243254e441786ce81ff0b3408883231dc603fc0ec85f724323edc7e38ebf12b10b361ba803927fe04441ae814303b2239c127c5f70f6e057c1279174855b17dc3db814311ce057c8ba8745116d044601c837527fe0ec408881f5065645441ae83750072050c153c22327390446088828d86ea08ae01c93fe822304441d8835d028608ac8a88223065508ae08885f729621d541d8916503da07f40fd822b130e1b3c88a81270e4d088e2fb94b10e9a1d1c11141f38cb24b1c3168e6482230dd401c8db107621edc0f982ff22a207b40fe822b02223a6409391bd0e4e0e5c3d39114824f148430c843f200e0c82088c37503e645440fe83b103f6455c0aa915d045607b41b9843305fe1d548b287b700721b3c14682a702f243dc3138127094e044428241278f6e07cc1d8915103f6455c0aa915d0eaa45940fe86cf00720dd41b9828d054e05e487b8627045607b421982ff253a04463d08ad7024e0c740888f650e1e3c4474942a783520a9c1ea80951ee21bf422d85fd09010a9e17f8755076245943db8f290b0609542fe85ea83e70ec415381fd03f6455c0ae8021088e45c430c81f306910a9e1d8835d0f6e050c1958747060605748ab817329f2005c8ba850922e211bc82c83ca851b0d9430c843f0b360db4800424f8e8a1f62114d39d04471edc50387d883b30dd40dec0392739048e35d86bd0c9212fa077c54b0aee44243d640398072048c0a1897f001e1b1c077972707525712091c039028625fc00786c701de5c9c3b6895d03ea51ccae293730b92105403bc077045214c203bc6f70c96190c3b6875500ee0c6c01d8cd080ef1bdcb188bcb00ee0ab2077c03912fe0ebc0fa80ef064a0c0415340ef828600e44bf800f03ea03bc17f915124a605948d940ef8072277c01c814312fe003c0fa875501de048c18d80f901e2356c4b88055278e093c9c282290a71048e0778373007225fc0a1800f075e07d4195874d0e960c0c0ec82cd05b648043b786c7298209dc35f8587180903be01c897f0eaa050c00786c7075e45943bc837301de1a7c0fa826306222b0c111812304520b4423a92511dd63e9c7c090e7105220ac41e87e1037a4e6c7de92e31e15048e01c814312fe003c36380f901e225c41d781f5051a14e403c824f0496048c02a4223807225fc3aa8143001e1b1c1d7916503ea)) (q (ReplayFast.packedGroup 6 0x90612095990b5e5b5a15ec3cd0ee20b5c79583630dfe086c15e94d285af0d8c10f93c32ad6045a0dcc64f03710ab6365841a850f0ddc1cf4269830e22ba12ec6f31059096e1869532849b1e643574233860e4f22114c0a30775085e1f2891c84271b1c903906d0e764eaa058c0b121ea0b6c009815c83f706ac1d687b92196149c15641f58f72270449d86e70d860b5c17590e90e4507a637b950a83c3323c38a8aa8837f28942f089da837310ac30c4163876a55a20aac0112da201260aa804900221dd4a71863b0cda08cc19782250ef2058c23a94e727961e4410f94df28d2148c3418e87046241441768ad5012e3e047d388331dd5058e0aa804900221dd431d87531dc64f2c10f94e70f3250ac23685230d0658b4842956d04b64f5422094632c2e00fca6041558092011c00840f9874e518a029c5071115011e1b48ade802303e48e98047002210f4024877101f23b8c21d91952b46014a09bc1711b4d03e6023801101f2369c33586670f2218fc1a1917081f3011c6d38225009208cc023801101f23b8c09b85130ef21dc421e843b10ce08a4561919522b20da4afa8216826f1e0c480890711b61f5cac381932bfe132c0f0837b032d03e60248771002210f40238ee31dfa53fc3a580539b4e1d4c43381fa80233b8c02380530ef2012411280f90f06369c48387d7119a240446d801081f3164c2d6911d1b4d00460dc801080a70d040238da729c21de4023805303721d4c36487b50f3616b477185130092527c12e82252b623bf401f8f811f7a1074785907f02c609a41fa80f880a7014c0238da680a701247718771008e08943bc91e5287e585c2c982e8808f014c77181f512ce1edc2248049044a1d4c3bc813702aa0c0c0234155941a1edc0d286290a0e0554368936d07ae572a0aac34f256e4d4a09bc7b708923b8c0fa8967009208cc00282250ea61e0c480890711b61f5c0df8303026e33a46d6834f26a61d64265837b15f22c2c5958715042504de11987b708921d4c02481f51dc6259c11281bf06061e0c48088db2e5207a41da818f26c204dc2f18cf302aa33c20dfc783120e1f5c3db81a503d218a42838dad037e0d3c369935283eb014c0248771105e45340fa415598d62c549348cee824b1edc3d492030c4d014e3db844900923b8c11982250ea61de418f8a2f00a60c0c50f859b0f06241c3eb890111b636b4674834f26a60554369837b0249014e51787b7034a07a417e80530f06093448387d7119a240446d8dad19d20d3c9a98759099618ccbae86d306f619dc23b8b1e80a75084a029479050e0afc029834e849b1edc3c18901120e23fc46d88990fae22d49a98dad19d20d3c0aa837b049907a60f497292b7a0f5c901431f80921dc4a4f894323950c3e18295bb073105562ed85e3165e4d441a7941f24d23232076d23f0cc9036e1d3830502aa03b4086903501b50c0e3b8830507a64db42a18d7500310bf63b8830507a64db4a8682b111e90ba61b48fe88537068c2004237a1860a6a114c43d0876465411442339dc6012411b87b9079a1dc479582ab05ce08cc9c942e582ba57bc06542db83560eb4af54233843e0d8c1194217842e5242008d58703263504aff84cb002108de11b83630091032e0d580cb27990af61b187430e960f341a8950c85330ef41f7858f154907661e68771274901260248af700920b6c02741d3887a10ec917404980923b8c00781058ea64ea2024c105044a00140248ee303a6539c0078b570531074e112800500923b8c0078b5710ce07648ac81d305331d743bf8901120e216c46d87d716724fccac381932bfe014c95d829904ca050a0e9c0cd0432074c04a82e504610a6602992bb09960a620f6c5470c0254748b741d9844a00140248ee30a26003c5ab8867075a1d4c3bc852928560c3c3dc879b0cba07642c9901b1fd20ddcacf8f2f2b0e2ce46a0873f0a2214346c741059b4e01263a980490d9a3b8c835800e809307b4024877905b63b8c00782bd00ae259c4b49555020a315402341058a8a015c27a852d0162041216dcee3001e08ae0d588e683db1d4c18f82250eba1df4480885b1dc6003c0f682e905fa51340d583ad0eba08ac4b4830321521ef418d85dd05b50c6e64e80e514dd0c0e17f85dd0bb62caa17fc653165d0bf677181ed1b590ba600281ed2aa50b065d685e3177908ae4b3858083db3b8c00781ab0f8a0124112875d0efa241c3eb8901000a56f448f8507045603740f681cb0e221b444ac87450fb2053c16089070fae24044368bb52eba2e1457f8c7a83db21b442d90a903d908ae40e81ab2b7a569c5e2866683db2c045da8b8705ee08ec1c1822b076a053c0f689b280930f8c1d6804885b7176c64442cd84960a12164d0f500ad0af63a99712855b147c24142a7abae1bdc3b6972712b24dc20d8c37703624bf4760429984ca2cc2130c1ad028d094e1e483a10f721b1431e94890ed20ff2127c29920d1093659e8b3f16422d1424f853b0ae2141c85f422ba4460e1c17b8b7a84531d4c99e863f24650896771800084471b0c2264203966e404c12c809326e107f61a7862d17ad04965a28b21024a2cf20fdd23f19a103be3b88ce301de0d620fac6c9211d07ce37b8b3683db13dc27a87ae83a71c0472741c98d961e943d3841a828f1bfc37e80948287178434b40ff8ede) (q (ReplayFast.packedGroup 6 0x1344954909700dd070627a809482971d64a7793da8233019c8e040ff8dbe12d2008d1bf01fe0464b32801081ff3cac13081c080231b1470e836705ae0d8c08c81e101fe0044b6782db0231004600885ad02950b6e3bb82d50a921b1431e87532666556cba942d9a36a11647eb86751f150b5e1e68363249d0b561d08a6485a31ee40d594a2859b0e6c1cc86b1280d0b160ea90fe858707e40aa42bd83aa0552102d5d728f602520f8c20503e20092150c11723c6045206bc74f20be035c9ac429b80a201a427287f8850f00540074281800a2ce2132c5df058508260e180050411038e37387b50d86270449d80e3016e13c48a096010e86149478742578d4e25b2124c0010efd00f601e92ef21ee0a04826424189aa413c8b9409d813a5cca0cfc4dd0992067a114c3912541089e4428e7c84274a2c96f87a884231dc41e68bd28297052c1504207803e045a08cc20706c60462103c36306ce2b0c1c58fe883f73e342758f9483eb1fec07941cb8eee072a0f6d49f060107ae5dc8c991b922cec6e682f316d9079631988d283b3527c0ec83cd26020b9c474883883c31b24a2587530c7a0794364944b1dc65994ac49359239103fe98083cd0ee203fc0f041e5860a198c3328045040d07869e196790af60b5a0e5c3092b6d070679583cd2702051a0d9c0192122045a09ec307027903fe79583cd01fe56520d6cbe717aa2f220cbc36b27fd058e59c81df0285052e1948e55058a36220a2c30507a6489209ec1eb2b5504de3b8974f038104660ec87970f8a23b479583cd20b606cc91a82bd01290406b30814481ff06b49c040e5885a10ac67240e38f6a54c2058c6992c0900560028057002a0c0c00a86952b0d01d656382d0802b01d400a80b101ca1ee416c81f500ae038c3bc95991565038e3dc82d903ea015c3bc8a5f15861d743bf890101fe038c09e855281c71ee416c81f500ae297c3ae877f120e1f5c48088db0ef22b0cb23864f07923c9ca3580e30da207b4568835f0e224f7c218810081ff079409b40e581620054b028057075a1de4a648b67050e04da02bc05701bf0b6406f40b1802a1ee405882d903ea090406fc1ab0a8a54dc473972f229102c659c80578356151402b88e70bfa378cb9780b1019500563dc801505b207d403a87831202216c43688ff10c6072c0cb816302961e0c47f88631202216c4648af70eba0bc4599958701ca07842ef89c319122a8c6ca911310d618bc99b8da703b6078c06f952f10ce03fc20481191b1614cc08184750a2214a47a641e183c2363a072c1e51912039453441f5875a0ddc14d40e58bb60394646868503aa07d20f2c85b222607540fa8da682c70b641d681ab188e54dcb9783b502c629a45f782f1214e259c645419780ea1e0c480885b10da23fc43181cb002a178c0cb81e502970f240a58da683db051ca2841e58f062404464885b10da23fc43185e3032e0b643dc8af703ca444c0ea8da70bc207d46f78867266e06e40f689131ba6045c5b141f5875a1b1c166821283cb178464f419785b20eb40d58c472a6e5cbc1da816317e229ac17890a712ce326a0b1c86b2a5257c200ac7831202072c32b801502c6195c0cb4163965606ac581816316165534a448b2d06ee17d451e416396061d7438a95551479005603a81cb0f0624042f1865711fe2d2458280150bc22d0200ac2f10eba178c32b8163161a0f24aa6891f002a07a459f8b45286e596a0b1c1ab10da216c1d6886b01ba194c0b995bd029e141c0b1838483971e0c47f886303962ce416c81ab188e54dcb9783b503ca2dd45bf8a4f2e16259c5d541e58bc62ddc5c08a512e16259c5dd41cb967201d43c181e517522edc5ba875d03962dfc48f94188397241c3eb8901119250640e58bb30c5a28d44d141e5835601d43c187b90bc62bec5e38b7703ca25a45c041e58eba241c3eb890110da232417b82110bee56f40e5850717861c449a5927f0da20994b1387ae829705644d795f72cee243c3a68249158e492a0a1c143073a2d0207bc257245d02e617282da80eb01d436580b91aba0b54ae940b980ea1b2c0f28ebb0ef2193c30c843f0b5a07ec1da80b915ee1d743be890111fe23244318b3905e20ce40c99303266e075407b92071df102e636582e70f8602e4b878495240d02e61e787c325aa4d0c3a186e880eb0b9c0f28e810c9e052c23a8ba503ea0f3c96a95d3034e50ec3c780b90f4601d425690c1088d07d63bc82e71d023aec3e183ad281251ac16f8ac3023609747fa8af71f923d4480f83331f4e400c1138fbd1f0208a4775414b8c9e1de40f281f505ce3a0475d8619087e16b40fd90c70c9e10fc8008fbd07ca06e40a5842d047636520fdc2e70f8621a4a3582df04ba210c6f9928b1da907961739537079e06acb9782e11ed607940e481fa85c33d1406583cf01621c6a0f2cebb0d960b843e183ad035654dc513873d0dd2079490380792b4107960f2809484af095c993401d8d860072143c7b9083e0a1a117c7b5045d0c9e3f0805e86471edc19143258dce432210dc3d704364db4155822c86471dc40a387a926da17f4adf43218ee25d3a156c7c10ee21b9ca4f82ad0f510c7e5c69605162d04d64ae8134855f10bc57e401d8dce00720f2c6c3055e0792181c1f500010bb617890a906760374b204201800e0802175c6c323fd) (ReplayFast.packedGroup 6 0x502094c06300a202247c884e101fa025c0468e75052e233c45388a511461f8c3f688d52d9a4484015818b1f123d4c75b81071e72009c8978f8f01a201bc08f84d5022a41fc7c5834d23de417c9ac40e18ace3e4a02ec0af046900ae75b802b1ef1000e7ca800302523e3c20a805d1de602bc070405d9f2a000c02e8eb681c33e1c14b829101c23e6202ec0891f22138402e8f87016604f202ec0fd00ba229c0a1c7e3273504f60948f8f010202247c884e1027a1f7c45e85870b7617ba09ecf5f004e03f40a0412981123e4427080fd0252229c3f1813d1f0e02bc0598ef31ebe3adc0138141ad7e3e4a09ec0fd052a0a447c4813d1de64e6c75b413d9f0603f40448f911cea02b475b8f5f1f2e44acb539735023e5be47bc8f1f04f23b7a094c0fd01123e4404b8515099a3bcc05781291f0d000e0448f911f2a138407e804d1de602bc0568f8702523adc7af80891f2203f404b80770096229c45187e30c62000c02d405d81fa02240948f90809b02247c88f9509c203f404b806300ba3ce4026818b11aa1ffc45188bb0a2a13347c785870b7617b4080c5691f2501760448f911f2a138407e8097011a022c0808f5f2d623adc7c3802700ba1fa44558129ad463e5a083ceb7004e02247c884e101fa5952080c06301123e447ca8107020218c2083c0fd012e1f7c7c98eb7004e5af2080c04b1d6d03f604480f79f2203ce7c984971f2d03869828f82818f3e4c05bc49d1f2d022605b823480ef04cc7c940498e563e3a023c01b1e3d00d602381291b4e00d40028b3900ee2bdc0449587057e03cc07e80c7074e056402493ff0ea203848cf83b50f6609343cd40e181e6001407b404981c2001459c807715ee00d4131960521fe570c0ea804881fb03cc01a804702520224ac382bf000a2ce403b8af701ee2772079c035008e04a40449587057e01dc57b82630a26064cb4080c6811303840028b39008e04a403b8af705e200d413180f3001e144c0c9808927fe031c11d914510de1eec3ee95c3212a0ae436493f30e4a07543688efd0c5619a2079c0f30ec503de01a826303aa058c77195c281e703840028b3900ee2bdc01a960521fe570c0ea8ee281c3001459c807715ee00d407095c327ea2164880808901e6038cac340f380ee2bdc0028b39006a011c09480e12b864fd442c910101121a549da868927fe0ed4b7e95fe8113011c094803504c60222070c047025201dc57b803501e6038415f958721364ffc071800081e7011c0948da7006a098c1da83b7018e144c1d3815909163b8c9ad80f681c3001459c8047025201dc57b803504c6467c1ef81d510fa3b8c43680898a26064c0a080c680ef01dc003819680ef001459c8197008e04a46d3803504c61de4b0280f32b862404485804910b6220c0ea83192226037415d80c6808f00d413180470ef2001459c807705aa001c07980c72c0a2404ae1885b2e56012203bc005167200d41318047075a005457b95c30ea601240ea90ff00021b143dc879a808f0a041d6803504c6011c03b93ff23ea1b1428980c680ef0bcc02393ff06f200d43a983ad0f721e6c362819304761d945ab958726424e94aff83b50111011eae183ad008e47d49ff4047875a1e443ca804727fe0d9c57b82f100ee561c93995f3018e03841da825d201903860c9803503be08ec8d240778d1201da039d597260e2122023d3ff1b4e0eb4023807302b20f241664073806a077c039885f118a49fc03bd3232bfd01ce063930f0069011e01a81df04c6144c0c9931f018d00d601a814324fa4ffc3c3801505b900d66d380772b36031c84d814300ee0994079890101c2064c46d886d10b6369c9ff80050ee22ce488981d502aa570c01a8eb92c2e18040a784af2be228c42a04035a136050c132807701e62404070885b000a2ce488981d510d6011c464819327fe0554ae1933703b604a443682f301fa3e84483832f020257fc01a81b9099e36ec9bb84c1202d00d603b909b27fe00140a1826501e6240442d8b39222607540aa832f120e03840c982f310d621b47d0812901fa570c0ed81012bfe087c1d980dd008e232499b855f0c5e00d447f8d8f137e362c3ad95e7018210243e387c90fd6200441a807301d6085408f81951dee3d840b09486820323240ea81552b864cdc2af8035020e03042048101137e362c29987c9089e20d413a887882030eccb9d81512b0d011e07989011192064c9ff81552b864cdc46d89071b4e0ecc0b88ac30202133c0a880470a82561c36995fe81e7369c9ff877f0f061d643ad95ff01e6040452b82f881e7447492285ac81c31b1c6d383b310b621b407080051672444c43581d501ba04f4079828b02ee08e49db40f38d8e0ecc03d807902c2153ca43814703e9038642d86c71b4e0ecc0028b3910d603740b981792d32055c03d813d028e03ca03bcda70b7604a484d93ff028609940078af70d3e1d743bf890111fe21b44318307018e0edc03b90271e1a0cdc0709650860f05644d8430186021854308892a86033b84309888084cb09949ff42fb8a9e49b4012426584ca0b7616195c284cb000434586950d3257fcac38d410dca3dec16e824b0ef5031e13280c7191d0bde0ea822485cf16349d642e5a2aa3e6c21c42e1a32a0d5a16fc00f1a6e319c1db8cce85b702848c642619fd60bec7a141e1880e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d200dc01b006300247af8169006101c686d82348037006c0958eb6803700247af801b027600c200dc11f0036456c018401b803600c678f80311d6d017675b80270ac6141c207840d1f1e3e34221920c8037006c7c581cb046a141c0048f5f023e0174208841329da567a02ec04305c20aa438d8334809b12647c94047891a3e5a00dcef31d6e5a7400d87e08057138c2708f9924723e5200dc7ed21bd006626a87f2801301dc75b4003803600247ca80031ebe02247c8860f09c203f404b81410a2a22943f6806f004e3ada001c0091f2a000c046808b22a602cc7798f8700563c7c02388190032098c133812d1f063d4c0c381cf04b202fc8bd4019808e1fbc045808d22a63bcc75b801901123e448fc88e51f164dc47c7404780563c7c045808d22a63bcc75b80fd0fc644bc018c1311f2500ae0048f9502be3d4c0c3800300560714045808d22a63bcc0318eb7004e02cc7c380891f2200247ca84e101fa4e6c23387e1052a0a5c14887ed1f123e647c1885d071e096435b826311ca3e3a015c08b011a454c77980631d6e009c0598f8701123e440048f9509c203f404b8f792736119c13587e1052e0a443f68f991f06239403881291f1d00662dd80891f2200247ca80ff00563d7c00c8ef300123e540188081009a041c7c680471f1d00c60448f9101fa00247ca84e100323bcc0158f5f1d6e02cc7c3805d000617b42b180311e721f2c7c4829502a101760a188be806300240808f94805700247ca802b1d6e581c7c9402b80123e540c080891f22183c270881f117a17ba00cc0891f2200247ca84e10006025c05780ad1d6e3e1c7af804b0c1e00640158f8907ee0f7414a819d103e5b3431189a88057034c0c087cb068e158c08a85ed023e22ec413819a803302247c880091f2a02b47af860f012e3ce4b7c96e510461f8c01540099d6e00647af80891f22055c0048f3902fa01747c94009800600243e58f89003202747af40198012000c3a587471cea3adc00c81631f160234045913f1f0e454c7798eb701fa02247c88031099a3e3c20788f30006022c131826b04ce3de47c181c5008a0c2c12c403181fa44bc3f087ed004e00c20b1c08d0116454c7798eb701123e4484381579d6e0024001874b0e8e39d400cc11f003204aa099c1571f2504b6001874b0e8e1d340458e7504c6099c099408582be3d7a004c56301123e4400480850106137c7c6857b1f263ce475b812b1f2e000c3a587470e9a03f40448f91012e02340458e751d6e04b47af9153227e3bcc7c380270e1e43542fc80c304c6099c7a98133872a3e0a096ceb701123e4402ec61700ba00ae75b80fd225900267c9802b00063adc0048133025604c47af834721b23c7a004c02b0ac6000c0448f911d6e04b47af81631e720d1c069857b1f1a002441290b302f63d4c9b7822882c704b47af80fd02c6203c3f2912c82c7158c0b18002825b158c00180fd011a022c8a98ef3225e1f7c404812d1e72058e7fc92a31ea504b6001834701a6068408a402b8ac603f40448f91011a022c7c4802b1de604b47af913f1d6e3e1c14a8f9302a206140c48f531e7215ec7c68157225e1f7c447827b2c16100cb648f8e82af04c40af8f1e82a33adc013806301fa025c3fa412d9f123adc04ec17f00563bcc07e80891f22009c7c9861700c35afc02ec7e5104a43ca015c0891f2202bc0568eb71f0e3d7c1ee817f00c23e4a001c0030037017477940039d6e3e4c00180891f22006c7c5802b023e04ac09885971e3e47c47c6402b80363e2c0a0808d011604b47af913f1f0e3adc7c980fd01123e4489792f90fbe1fa4131826b04ce22144558f791f0643bc9108f990d3e1adcb578f8e80370504046808b025a3d7c89f8f871d6e3e4c07e80891f22006c89792f90fd2098c135826711563de47c190ef24423e6435b809d09ba3e3a00dc141011a000c045812d1ebe44fc75b8f9301123e4473a811f025604c478f801b019215f42bd8577224a21ec0158f8c8283022426b8f90825b3adc0138f93000603f40448f910c2e5afc09987e10fca1fb4412931d1ea605047c58031099a04b20a0ceb71f26009c07e96bf0fc21fb404490df1f2100c604b806e80573e1c7bc802b223e00c209ecf53025b48ac7c7400381123e447ca800301ff182c7c9409d81fa02247c880971f2e4e6c38792a680073e540018f8d00ba3bcc07f8f5f008e041c7c740479d6e009c02380891f22138407e917901663e1c75b806300a202247c884e101fa025c0468e7509aa04a49ab8f8b1f06103c9b8829109821a7c04e884121f621143f187f726ce44bc01581871e72047c0228f5301a20a8204ec267052201441219291036e3de49ac8143013a061c0c58f5301a23ce207fc0ff1d6d04a626a9305081e3e2a07fc0891f22138407e809701fe229c26b851481ff009c07e87e30281011e02880891f22138407e80971f3204a47c380b31ebe3adc0238f8f0816133428a9169114e22940a8889d01fd011e7cc81291f0e3adc0598f5f00a203f40448f91027a055c40888a711461f8c45e912f0be2047cb7c812d0ac6011a0abc1291f0e02cc7af81811d6e02247c884e101fa025c04686db04823e2c0a888bf0bde16ec9b8415181fa224c3f197432d6a44bc2b18f39023e04b4023413d9d6e009c7af806301123e4407e86310fbe) (ReplayFast.packedGroup 6 0x9c78f802f00123e4c00c809f01da3ada07bcc8724de10fc82e850f008a158c0aa85b6813f11fc0638f8c803300240138f1f005e3e447c98f8f099a3adc24c8100801b3e447c580471f223e2c00480271e3e3e4c86f87ef100a027c2ae9189001a0062079c009225e161cb6485bb00ba3d4a076c4d70201035e001803f081e111c8fb80f301ae1b34a5881f101d903ce00191f7007e103c22391bf13a1035e8df84c4819335f410140c78192031c75b40c988ea032423a840f09f2419c93880031cea4f54ba3864301ae03cc7c8966729c610fa064cf3320b9031e23a905d00063e4c24c8f91209217349bc8df280bb009c78f80bf0fbe1f8440a87ed02a6000c0c381851f2a3e2427d915521b6017204ecf93013a3ada053c00321d213c40138f1f1032457c0538f8722820aa41c040a7804e3c7c05f817b1032054c2dd800321d202147cc80a70187161c7c640a782f6019402884ed23b5021600482ab056e3e1c0428f88813b009c78f817b2dc63e4404e80a12c0e1a047ca8f8b2c1241247c685bb090e56a204ec17b004e3c7c05f8f391d6e0284378868110323e2c0a980878b764122042c0a7033101be9bc85d308e61d1433f404d899a110401f8ef28087000c28c96a30e123e1ca8f8f988077578489a819e80673e2c7c984911f2d00b601696be80633e4c2428f96804f00c47c580271de605a47af81651ea605ec01a860900123adc050819b10461f8c86b8f968063009c77981691ebe05947a9817b02de00ec01a80030062012475b8f8d0c120024050819b104620943f180331ef23cf401ec4871f2500ce5e28e752d3609e401e8f871f0607ec04340319d6e009c77981691ebe05947a9817b006a18240048f910152066c41187e3225a01347c84027806a18240198f8b1d6e009c7af80311f22013404c8009225e02743f28f95104a4aba018c0311ea6059c0138f5f1d6e00cc7c58043006a3e4c04c86090012000c0248f8d090e44bc3f087e50fda20940cd960702fe3e547c484f522aa40cc02ecf8311fa3e1a024c4a109e6434c516852c8063009c7af8eb7006a1824004931d10461f8c063912e804f3adc01380331f16010c01a8009034a057c0b58f5300923ce4064813b0ac64de40188f9100ba03dc08084cd1f1e161c8f08f4701f63df4afe40318132012c30480090c3641247ca8f931f1e00c41348f8d051e13cc8a540498012060c024861b1f2a3e4c90e880b102e4c242dd85c520923e3a024ceb70c123e447cb8183004e0264004849b020244bc26687df0fd23e3c40a88ab261216ec9b88d7d09b63e643848518806700cc04c8eb680673e4c0248f3900663adc7a980350c12002424990870e9244bc7c88f8f0fca13c4412931d1ebe186c86c813b0eee47bc9bc85870afd00ce0248f390192108401a86090012000c73a815f02ce3d7c0378f8d08f200cc26a84d11f223e3c8748eb7220a44bc7ca87df0fca41342e6888f104a0574878819b04aa1ab4041944105b2158c8d84033806600240808eb680df057c7af8033006a18240048003010a01bc3f587f1110a20940cd8083030205fc7ca8f8909fe1cac8aa90431f1e23bcb56408589a2047c7c74049806600d43048009010a15b42b48f8d1f2a030c0af8f5f2dca20843f6806f09a20122061cf530186060c01984d900de1fac40a81530b76161c2e18f8e810b00d437d80330012021444a87f1020e01bc7c684d11f1e161c2dd811f1ea6060c86e411f8e56057c7ca8f5f220a3ada042c0350c12002440788251ff25b940428f52820f101423c80330c12002473a960d2c1e115c229960b1f223e54336808309da3e3c30d8f991ebe4584131871d1f0e099cb508f82820344bc04c91ce81fb0b1c0d640d3851e025205ac503012902b6447880908a60034084409d8152002489787e10fca1fb441292ab263a04f2044c0092bc21fa445587e5115a16cc0cf85630111025e04b964b15d1025e34582d2811341747c740818e0e1a7c7c68003012a30ec1478f9908a213b43704031890e00c203bc4870ada00c68a3912e80374bac79c40098006047c0048f5f1d6e3e4c09581311e3e436403b801b036a0d9c2d6401b800a00247af801b1f223adc0958f9302623c7c09d811f0192057c9bc861b1f2a3d4c0188ef3004e02649d0959f1f1607848228f8e80ef00247af8eb71f2604c478f815f01023e1c0048f5f1d6e04ac00d8f9100ee146c001808922aa3e0c148861b1f2a18247c981311e3e04ec2b190d900623bcc04c804b023e39d47a9937904d23e3c40190448113006c7c880091ebe01dc30d8f950c1202047c38eb702563e4c0988f1f0276158c86c80311de602640258f8919c634a414a808880ef39d4001811f00123d7c00d8f9100623bcc75b812b1f2604c478f80811f0e025c09d90d90eee01dc0048f5f1d6e3e4c0988f1f0006047c09581b5079a436204bc47501321c1c290851d036a4e641ed87c30f360fe438c9155059502060048f5f00363e4408f80031cea0204290871f0e4241040da408180123d7c00d8f910006020428d914121b6006c7c880091ebe186c7ca86091d6e04ac7c981311e3e04ec2b190d900623bcc04c804b1f12338c694971f011304cc2e985871ea609a47c7408180123d7c75b812b1f2604c478f813b21b21ddc00d8f91023e0cd403bcce31322)) (q (ReplayFast.packedGroup 6 0x3e548a985031f320a5c14e8f8704ee3e0a016c183004e3c7c7c68009135a563a005c02f001a3bcc0238f8b007e00b40059197005e3e447c6804b08fe3e4a025c0371f1e102c449802f1f22012c13d400b805e002c7c8860f0152060400488230335011e017800b1f22183c01b8f8f09ce060400484c9008e02a428a9193115100b623a802c80c313cc03089612331018676190f48097038400540498aba124c54a402f9d6e3e4c050804b006e3e3c00584e7030201a400480030c1a027c06982da805b3e4c0058181004e3c7c3068eb700520182005c0371f1e002c2748f99005a3e4c0138f1f1d6e00a4b5f87e5104a020c26d8003010a0252016c02d1f25002e7c9800b005b02dc75b400b805a3e640058f8902fe3e4c7ca80371f1e01a40138f1f00063adc01480a100da3e6cb8f402d80163e240bf8f93006e3e3c03480271e3e0a8c0248ef3005e026c0168eb700db012c036402d804e3c7c0248ef3013600b47c5800b1f120a8c0bf8f931f2a00dc7c7806908ea3adc02584870ff23e3437891ab1e7101260168f8b1f2601f475b803f000612642438f911f1a2f141d9804880fb002c7c482a302fe3e4c01b8f8f00d2009c78f8eb7009600a4050806d91e25afa016c00b1f120a8c0bf8f93006e3e3c0348eb70096124c05088f10059002e7c98f95031e00dc7c78027000601f427a91551f06002c7c584071d6e05340258493014200b43ef87e3110a410c7cc811911f605ec0be85bb1ea63ce486180d107a2045200cc0bf1ea5002e75b8f93016e02840138f1f00523e54001807d09ea45547c996bf0fc21fb40058ef300da0f0400c8f9680171f8486787df107a1f8c05080271e3e00a4025800309ea45547c183b5006e3e3c0048bc52086070481982631f3223bc1478f870d4204641229291001605ec8c8407d9f263e5401b8f8f004e3c7c00480031f22003430b8ef320863e6475b802900761264b5f8f6d1f161f7c386803f107a3e1c03e92e12372098c7c18f7903761a8203fc43700bb193c30c405980061c3c3848f871c363e62015cf911d6e0294025800300e23e240c4823500564504b548f82806f01747ca80371de612bc040805880bb13ec0138f1f00ba3d4c05f80371de63e4c0048003010e3e2c044807d002e3adc8c48681097e200403f85bb235102260438f8b09f6009c78f805d1ea602fc7c980092312200440a8089098616ec0a9807f0b623ada044c69f07663d4c0018e7501222b1c1258f8323761e7c7c44087806e035c779405d80ba3e447c980871f2a13ec2e693711f16009c78f800901123ce405e91891002223cb0680c28113021c7ca85cd09f600dc779802700060344861816123f63bbc18283d11221021e02e8f91095e3adc052805880bb000c01b8ef300ba3e5425781611ebe3adc050805880bb1734b6490f10042005c324815d00fa051c91340379f26009c78f806b005e00dc7af809b01d200347ca84f100ba3d4c2e690491f1615740438f3902421824a66876f0b09021e2e6865080bb00dc7af80271e3e00347c980bf02f60174402967d013a3e2c4109049102e45f202ec823014d00de7c980271e3e002475b8099018e3e34243912f006e3d4c340805d001a021c7c540379d6e00247c980c71f1a121c89787e5115a1f8444487df111e12bc0448f95004e3c7c2e6800d209241647c585630aba10149bd8ec50b6a00dc276868b0295031e25780891f2a000c75b8f93004e031c7a9800d20fa173430d94cd20de051c0a482cf10e1031e20a8099004e3c7c34080f3018e3e2a074c4af01133adc04c805881033adc05191f31f0d01667c98f8f004e3c7c75b8029001201647c884990c16016c3ef87e5111e22b407480811f161574b078f8d095a0222074c60b1f1e009c78f800909f23e342b3965681033e4c02c8f910c163adc24c84e10012009c78f802900b61fa445585150fbe2024b088f390fca22b47b687070096000c04a828f22423d4c068806f087e50ac07b93591f1a05542b385b680df3adc7c98f910932009c78f80090052016c3f488ab0c16138425580431f2d01667c980271e3e3adc0148009000613c402c852b0a5e11d402d87df111e202444d96111e7201bc88b95211f1a3e5c2b3808080df13c4001852f1f263e2cb078f8d27aa1a7c3838003238a0a3c3758f9909de1b8a02cc60909e2179c7c980271e3e3adc0148009000601643ef87e5111e202445e88ad2c223ce40748f8b09261574b0785b30b723e342b193d50b0e10548298f970c86001c94686f900dd03a630484f11f263adc207911701d214849d9932d0c7a10fa074d0490b76179c0138f1f0052002400196671f2e12847c681fb0ace1d7c2f68f99031a458c7c4409f804e3c7c014800909e213cc7c78f8d090e159c8a3805a808b12747c940199d6e00340138f1f005e002489788f30fbe1f841318873111e433c8858f8700323d4c05f80e90622071c82a910d0cc2000c0768273054a43a435c40199f0e011400c809f1f3203b48698f8d0912100cb4840ed9f32197c59b91171f1e03b47c684a1081a13cc9c7904681db102c244409f800613dc5f240199f0e098c02281d5004e3c7c004823904124b7413981c3250a0a94330865f06fe3e247da8f95003203a41368849212a4fcc1e1910d1f31006605d8ea3221a1ae2006c00d1f22) (q (ReplayFast.packedGroup 6 0x8ac2fb87b700121ebc4ac87450fb24fdc002837d250e2cdc007854d21924a3482981af00724a7c74682b307aa11245258a9114f62bcc57a8451118500262fb87b709fa00247d1809480131edc22484fd01164ef400985f723461bfc82982b5056e06bc75f86d1095e1edc260946f0c421d143ec814f0456003c2a68743000a06bc0c785f70f6e21d40108f7f03d606941be8667001e075401b80090c661a8c63488dd11c2425444180431732444c63c40439076155a010c0212e2d00fe3478693190d00f60d7803480770b5400a4037801e2ed416f9103199d00ce2fe8fae8063527c87c402f8de61bd48a5402d8d86074459b402b8f361d041cb40298d921d4c9a2401f819a007a013c6c5054e4722012d2970069007e31d86c503e64b6c332401b8272294200cc0132295005e8ba83d70f59004e2fb8959056e3ad2006c7b91e59002e7ee823e801338a47e74003800600dc7c7800d0026005c7c584a1081a3e4400c84cd1de647dc01f84470016568c7ca82fb0011002e00b8f8b001a004c2508f911d6e0294037400980163d7c00c80171f16003400984a11f2200dc7c784cd1de6103401f80091d6e11d40138f1f0052029402d87e1219e05847a980bf01d6111c1f987e911563e5c26e8f93000613fc30e8095008641bc147858b003500660048eb7002611d40138f1f0052003400b8f8b09423e44052805b0fd222ac01b8f8f09ba3e5c7c985150a2e182c02c8f94802f004c23a80271e3e3adc0148009064e009c78f8f930aba002475b80371f1e101c009802908ea002c7af8889219e10d42688ef302c200648c440139d6e004c7c5801f00263e2c006800b1ebe00dc7c780271e3e00240018f930aba2a5400b81a5099246647c840178012009c0098f1f1f163e4c2ae80371f1e005c7ca84071d6e00a40058f5f086a221c44688850fd24aa48978f5302c23bca00bc01700263e2c75b800d004e3c7c004857b029201247c94017802e004c019401f89263e4a00bc0271e3e3adc014800900be00dc7c7801700263e2c20380271e3e3adc01487e1111201fa00bc0251f22003400f846b002e004c7c580371f1e000c73a84d100c23bca012c0371f1e004c7c584071d6e0024052848f099201749d7401f80263e2c75b800d006e3e3c00484f309fe3e447ca848f2bc200ecb4787df0bd2089a009c0271e3e3adc014800d006e3e3c004840d0026158c743846b1f22136c27f80a51f2a3e4c24c860b00b61fa4455804d0a29004e75b800d000639d47cb80131f22007c79c80251de601140138f1f017a3adc004912f0fbe2024084965903163e247ca90330469009601f8060803f0034279840d004e3c7c75b8029006e3e3c0348009000646ac8e28f95051e139c00f8f89031a00948868f8701464392012c00d20ce1ec200fc00d09e6002c0388f5e80273e5c0138f1f1d6e00a400680371f1e002426e80a50936016c3f488ab00263ce48d5804301fe3e52009c0091d6e3e5c24d80271e3e00a4052805b0fbe20243f18507001a002c7af958f03163e5427f802a801b3adc01e80271e3e00a400680371f1e3e340049668801b3adc2b1800b1ebe00b47c680271f26121c2b38f95003e004c08b9443034a00346718047004900360058f5f1f1a00340258ef31f2200fc0178f8a803f3e4c2b1800b1ebe00b400f8025034a046c088859a804b3e4c8768592803f158c0058f5f005a007c0d182110235007e2b18f8d1f26159c7ca803100163d7c0168037000606d40129127023a4a3400f80210176278c2eb8f930ace3e542b2856b1d6e121c0138f1f0052158c01b8f8f081601440058f5f00d2002482c90ed1f2203f4052805b0fbe1f8444787c7219e115431a82f501d61ce447c858b0b1e216443282ed18b500960058f5f005a000c2b18f8d1f26159c7ca8031036a3adc24380271e3e00a401b8f8f081601440348009021a011c671800d1de605847a980bf00963e4425280a50822016c4b9802480970f5c849400d80163d7c01b8f8f1f1a102c27280090006003489784f520b21f7c8aa85bb0f4e221447784b6808f3e347c985671f2a002c7af8003008e3bcc00684f50a5e527c849404780163d7c7c68f930ace3e542b1803702c2175c82c84aa8063002c7af802d034a186c30e8117001a12940108ef307e6111a016cf8d1e7226b40168f39006e3e3c7c680470062582a023c0271e3e02f401b8f8f081613940058f5f0012000c73a8891112a227440784b5021625347fc96590d3e0cbc7ca8f531f12410c4779267250e0e4c1f687a501e100f601e8f8c805f00dc7c784e50012578405287df0fd2482444288ab2d5e39f437786d30b76525c7cc402d9e7200dc7c78f8d005a3e2c2688ef3004e3c7c05e80371f1e13940058f5f001205847a98f93030611e42b69189015a2002016cf391f1a00b47798eb7006e3e3c00480771f2500b679c802d1f2200dc7c78f8d09ca002c7af80271e3e002473a81611ea6060c0178f871d6e00a40518f93090e15b402d80ad0fbd00be0b6803f202a0fc430f81492a1100b60138f1f017a00dc7c78f8d081601440058f5f00d2002400184cd09923bcc7c591f702c23d4c0c1802d01563e1c13b827d1f263e0c7bc856d20ca06ec8cd402d8306009c78f80bd1f1a002c7af80371f1e00b4405880d102e0a6c0a9828f0b8a) (ReplayFast.packedGroup 6 0x1bc0ac85130136024204ec077000200341ed800f00d2019c04e929328d205540ff81ef20323eec2638f54813f18ec1108522813b228403b800d07b6003c184800100d2019c04e833f02aa5b3c77484151f75027603b800100ce3eb2042c07f12020214014c077001a0f6c00783d3000a0184014409b90da01dc00683db001e3e8404489f91332176c9bf81591439022646d82e30da2542c01a408580ee00341ed800f24be01dc042806d00fe24044368005000200341ed800f00ca019c1778305013205540ea927b070e254a042c07f120201dc00683db001e00d400280031e7600a203fc03500eb01dc00087830023259c036400d80ea01dc0428089002a26143ae800d00220c0c3bf400d801a01dc04280751456518400a407580ee0af4002800d00ea25ac03b808500fe019403381cd13360e8453290ff131101fe002896b00ee001c112898903aa07e4040895080eb01840428077124a40dc161809700fe0004003802305d641248238bc513b23d2c03a407f810a249403b82c3012e40dc034806300ce43dc77d8edd1e0d003603b80850022026c025801500c2003403f408180c6019c040400d80ee004404d877f0d1e2764b68800c813701dc3ac89d90022021404d80070f060274ad7806c813b02144768034813701dc3ae803b80c226042ee897480571b14124400d8022021403b877f00021a3c00689d880230214480802b00220014436809b007602744c78fa112bd027643685e312b63e844c6403b807601da04dc9f30bc6275204ccffb12c900a6436809100523e8404c402990da263c7d080908023001404d890111b6216c008802900ee25ac04e8988802300441e2896b1466025c0ea806900ce4f14189409b813600f44cd408f9266211c0318067011d026e002890110da3e8401e92288133176c4ca402b920221b404280770112005404c809b020a1ee400282631eb60eac51489651f42265c1e482510055027615e93f28137236c03480670d52529417187330e6a276436888b910da019403480670f721db49a087ab0bce0ed41e485c7071201844ca409980ee005448088db10da01940338099294a0b8c4ec86d1013626144a5869d0f721db47968996813701dc0aa81d5000a236c17186d100ce52944ec886d013624bc3dc876d1f421eac1e489328137211c031806704e1026603b80150132252c7ad893102aa240442d81d50136251c04e87c50bb2252204ed25727e624ba04dc93d0bc2000c4a440998136001404c409b80ee0054480884700c6019c13881d501360274423806700c609c40ea886d1f4201dc00a885b02aa0eb44c2899713aa42a40ac85e101ba05cc0d58a22813b01dc0aa8a16813701dc2ee815513a9026603b80151202211c031806712ca023c04bc15500ed02464af85db12c50226a308084810f2ed47d08998810b267c2f189a48107018c0339494810343ac9f94077a13601da03fca170bb627ca03ec5dd13cd01de50185e313c101d603480631e0a3bd2038c29f03120ccc1ff96ba80df1dc475a406d806a000c01a800100e201bc14485a700da01d43bf81a51202241c42d88db0fae01dc2d3901127462f5c0aa93532aa61d4c0ea911306260c64177855b1b1a327426583a701b60d3c02081910eea0d4c2a840778002003c3e280f517ae055402782c52aa501be03892c30bba176c01a800117ae055403782990ea61c2c0ea875b175243fc3bf8c191202216c46d91130626322439a83a71f3e4592038c071258601d6707858f1bc901c601a800100e215642ed8289259901c631782870c9e00d4000806f0eb616643bf903b11fe075430c80050f6e1dc4aa9960500e2169cae58369043501c63db85dd0a762cac39c95e72b960ecc1778fc5191101bea178dd080db169caa093a280c3000c01a405f82e64f3caed405d80be1a5402e8c5880bf017c10081031c3d017e345868f040201760818cca80b710a4b1f964480b3025c5768ae30d2a1532028c3b301210136002837c8097001c3bf40498eba425448193f305ee1dfa023c08b07ae0c8c2a140458d2a1c42021c475077100e63a680ee806f1d4c087402f876604ba016c2bf0601008606e8d4c803f00b4771401b8d1e1dfc4808907108e1f5c00cd023127e53ca006c6f70eda003400f40138f7251acaca400baa5a4c5cac84009a9aa52aa001cc7d11ce17dc3db80030352057c3ec85d50e8a004c03a8018800728342fb93d104560024359800f0bee00142a6800b004243244ac801b0e8a17447ec905307b20acc0d2837d1fba000a010c00b000a08ac00486f3056e44dc86d8ba68037001411586b3001e17dc86489590e8a1cec2e887d91fb2414c946928725b206941be8161144e09847818b54801700242fb87b7005e1eba004c0090bee1edc0058eb50f5e47543a285d120a6006c0a38039222e087200dc5f70f6e5722005c5f70f6e3e8c2fb87b700860ed411589590e8a1f64943802105660f540d289590e8a1f642fb93f7000a08ac1be90c9251a053c2e890530eae1d0c004803700163a34116801b03aa440c5338a7b14f229cc8f38a3680170df40018445001e002c2a6402192b21d143db8020806f1edc01b90db008a283c4ac40458bee1edc021d3b90c4100de05985f70f6e3ad43d787450556174427e8094801317dc12b81a5001100861e380948013)))) (q (q (ReplayFast.packedGroup 6 0x220c3db870712ce169c022877100920c8c102800d0126146c2fe950d0c4e0ed40c783e119d1003600283b3009208141918771065e169c34a87b705121c1c04a801707ae402417286d105260ad41418285109e01ec3ca81b3008e4654184840327423fc40c7800d062e42f47898f211e4a076c038400d801a1dfc48388cd11fe0c6c61c81e319d20d3c0fe923102b6579c06088548093022c04691b6808b1edc01ec00f009a39dc028402d87661a543bf89070fae1edc5bc95cb0a0e4d2c02282b90da24024007824b22d900ae6d485e31bc1008e06f82c3004e1e1c00a401fa1364af2005d09b00164e7200dc3a722c9002e005802300720bfc49a801f005a1b4400d8d17007a001c015403d926a345c0078c490d3e1bdc024868f1c71006e0aa81d5007a003c8e486f7037a08e400d403d8ee20c141e995b501f21d4c35a82b10e9e488406a9390805b00f43b8830507a64db43c8879328ca00b40aa8e1d01a256d2016c7b7000e24d468b802d1c5d00f649a800f0d3e00f468b8c49057e01243478e392bb25714a398463041601941da805480cb4734a5f4055a90a542c3034049801a1d7415f893514260dfc87f87d5134e1dfc95c934b03ae0a8c1df80dd1202242c2718847110620ec0c780a90ffa2114123826f00d6431201ec00f02aa404c59b81d50b0e08e4ae2801b80922ffc625803d0035012602490ff10921a3c8118d18803f00e4383861919b21d4c15f8055000e000401f8225181a1b1431e8d6b03aa07bc0ff919f0eda1bdcb9395c5076a1ec4999801f20b9015666c82bf0c3200ac36880650efe1f5418083b51ad201543db800f085e1b141d3924c80cb1d743ac8c0d28d235aa015c2bf00564ae202ac7710f561edc1808d688047426c01c80550045018e34a83608047008c5af8e3f1972347c0ef82f3057e2774039918b18a239144e7854c80ab426c01c802305fe24d45eb4023804605549ce402383aa008c5af8cb91a3e0afc039803b1c89008e0ea805500462c3a02ac055007631c415f8001001e1dc41808921006a0d543bf405583aa008e8898861121607bc011877f007b0a2401a402b86022482005c0392136002c6b7803d18fe0bcc30c87530f720eb469f815503aa0c4c43085e112161e6c490802a807b18643a9909b1ade1ee41e483a10f361b140aa81132945002e005803d273a0f241d087b902aa07bca5181d32392044a01ec00b075a4e740aa81d503de00ec01190ff00aa018c01e9461160d018ea308bf280ab2994626403d82aa07540f7802321fe00ec12f83ad0ea61ee411d879b0cc23ecc8898fad10be0d8c42593ed183900ee0f786c50c7a00ec8e440238002008c362863d007703241464013a22643fc5f9400b801638fca30801315a606c4013401398920cf46f0400ba8c2005462882f116be077c3dc93f52316217c42c854d11a244043b6803b1c8a002c65c83c928e21eac2818de3002500ee3b687b90dee51ccae287ab00aa0f248014039800a0b02014c035026a003a013ce2f0bc236a2010c7af221a189a00fc57924d5003603b802112020034025875913b2273c014400d804224040148077003e00e401d875d205a1dfc347869b13b2003401e895d2b8a24dc2328027299100f6006803900ee00ec01089010eba1dfc34789d90d2a007c014895d1295003601c8077001a00ec01089010eba1dfc34789d90d361a5443e8029057e0f7c1da803d141607a4aec8a232dd6282201ec077001a008443e803b00720afc1ef83b512020014031806704de21243ae877f0d1e276434d902d00521de4024895703d2576407e4039807600a407180770042240401c89d927b600a40028a2b245246fc0aa895103aa020201cc0770042007c4328029007200144ae86f728e648a44a8820b0432020ca5f8a2b076a1b140aa81ff20264ccc917403981b200a200fc077001a00e44b7802112021d743bf887d005200f41ef83b500ca266c3da86e710d2007c4ec93db132d019603b800d007225bc01089010eba1dfc01483db0d2a1a3c4cb89d92da20d1201ec029001a01dc15c893b13360afc34a8933237e265a01cc021120221940148077001a019c01c875d066e1f743bf820b057200f4002893b28e625ac34789d8807b019c03b800d007201940e681d500421d743ee82b910ca0cdc1058230807300d4001804e804300e44e180390042176c4368029139600144ad8fa1060e2632010c069012e00f443685db03aa001442d81ff12b6272c7d0808f00420c6201ec069108e00340318067128209bc01e89fe80d32754423806300ce24f47b9800512b500e62f18035000601f2014c02913b6178c4fc4029806a00a490f88dd120601d2014c02913b201fc48088db10da00140348067007201bc043403980721d4c01489d900fe240446d884700ee00340318067010a09bc95d894f1eb60e948b281be810b00f40348067146601be31986a8807300a44ec807f1202236c436800500ee00341ed800f00d2019c5148099257618cc1e98a2b1a921aaa014c07f120221b403b800d07b6003c0028085005228a404c83d3011100a603b800d07b6003c014809d060a4a4c04f806f01f20c143b894652d8a4df43c983590072081a037c077001a0f6c0078305252614d445c806500d201bc2f385cb0b8e022450e406f80ee00341ed800f000a) (ReplayFast.packedGroup 6 0x6201ec0310eb61d742ed8c2a807700c4007801b0bb600b6018800f005e1edc00a801d000a002401d875b005a30c45a18df917820afc09f8779005e016ca3981e904160ed4032402d805e000c258877f005a240201dcb3d1bb62eec49a8dd480371d4c362801a8063007401883a70f6e0c147e283d30052452c3d586d1004e241c3eb800700663d243884033805e000c9a94031806600c4013890110b6001c01787b70006005400e815519d24d4c0ea842f222607da019c027000e00bc3db8003002a007400292290066176c01cc2af172100ce00e8005041e0092018c007004e24040028003005a554ca11803706c100be00e8033004e2404018949f003a20bc0018005076600bc15691cb229602548db81c900825a6403c825b03da03ea019c82f0f6e000c00a800f064a1b9c78786c30f52048c94382e503524ce44a283a702e900c6019949f000e232400e882f035e000c00291cb2296025401880392aa6507ca118037260500e6190822f026e02bc3cb93548067001c0d78003005b0014aa98bd70cae55c2015c01d001210bc59f40178f52005c382401d800a00d4001801d2aa5008e2f380528043427c48a824f066d0076011801d006a000c0158021006a1edc39d8051005a008c00e803500061dc40198037a2ee2f5a016c023006a000c3b8802d02aa0754019d3d3009d00b60118035003a000c015c5a50065008e3b2802c80431d943b7876d0ee200d400e8003001e37a4011802b0a9a00843ab80370c324b44216868d219a0bc41ad4037806a000c00e84750067176c005402b801e000c0028bde801f00540074023806a06bc0018765063a00d40018765003a00145ef803500061d9400e877106b600d400187650ede007401185db1c25008e01a87650eda1534001801d00461b4c95f402385e21d943b6854d006a000c3b78de90eae008c0058e450d22113c0f240238bb6007601a8765005600d400e87710e76005400786c5003600740aa8771002a003c0198035000600ea00cc77f1202241c423885b0fae0064889802280332bec00c9228806700d43db8449003b00d40018765273a00d400194330ee200543ab80330f02240400780350f6e000c3b6873b000a007402886190d3200dc32b9552806f085c5a240338ee2005400780350f6e1dbc39d80050066014400e94790c3202c40f3401d806a1edc3b88015001e1cec028800500061d5c23a801d00161dfc480885b0bba554ca8b804e806700d40018bd6803b00d43b68765003a016a010c62d0c66397a00ac015058600d403080330042023405c40218066005401a815500c2008495a83ad019601041644021804200d2019c01502aa00cc3dc83c928e21eac01e851312aa094c0d380b4806700cc00a8155006a1d4c03083ad22ca00f4020935521ea09fc86587a52a6d00ce0d58034802b518400a80572b8500a63d685030f5500860d587b92a6e00a42fe80208053378c6c24025806a000ca0b4009805233540048d03004a33fc3488bfb0ec21dfc48088c919ca401467e800502aa0b145c64025804a34140048bfb0eba340c0148cd50d361dfc47f8863001e00145c68033076a52fc1059472806707a401a40298052426c682402980522fec0048d03001e1b140aa81d5000a0b0c70e81ff03de2e3467290ff0bba1a3c67c8cff068a0c3401b4029a136341467e80091a061a545fd875d0efe23fc01a80050006259c5c6820d05e224d439c8b170c5a00a467f4009806a00cc46f8cd5007234140d78cfd001233fc072891c80731d445138033835e33f458b8005171a00cc682800919fe18b499d8bfb25324fd467b88592cfe000c67c4033800a33f40048cff0d160c7a004c00522ce341401a81af19fa2e340048223001e000401989010cae237c58b4009a2ce341401a81af19fa335434c8b8d1ed62c5c32b890110d21bb4807876d2ab23b4c0048027800e1e0c01c806d139e00e40258027000608f2013c04b000e1e0c01c87590eb6009cafd8e16804f011c003878300722e240038783007201b437b864300961d5c3bc86c503e6164c7538155265e3a1c0e18026808f011c025875b0072001c3c1806d000a1d644e78bd0808f001c3c1803900da273c00387830072012c3ac875b0e621cbc023831510be231432a85591bad011e2ad8dd68073259c01a4033806a001c3c1804b0eb2000c0199559069d00ce03686e70d86049c1914023a7e6008c2ed8bf0805b00d4015c0032739009e3a9806d095a1b14809843d046633442c3400d87661b1c0019165249a012439e87a9088a17f4172400b8016003484d939c801b00340168b57005600cc00a8026805706bc30c8521075a432c5b9802a80670d8c0ec402b80663fca006c02d001a00ac00a8e3d02aa00e401ec3a107920b4201cc02b002a38f40aa81d5189e00145ee8e351f96379a015c2d5001b003416b80151c7a055401589671c2100ae65b800517ba0754889886112160a240158780805b4d4c01680350a420074007949f0e3500b630c8d3f035e26da015c58f1bcd007e5ee8b5d2c0a38f2006d46d1c69002e005801f05860032011d3f3019d003684d800b003e008c01c8619006a00ac34a800d018a0a243db8707005a259c2d3803d008b0e943db877107a605149ec830f26da17f4b84400d8056018c0ea8289005600b434a877f1216)) (q (ReplayFast.packedGroup 4 0x11f4738400d801e259c00686ff2b9500363db80510e7a489c006400b8f6e003c0288015026a11243bc836512ce002c026805902360174739400b8d8e000c3c580930dfe092c09140018f6e0024224802f000600543bc800b08ea004c0008007026a0d92009c0030016002400980190022006e17480090032004423a87b7089200bc00f843f0035007e79d8044803700240018049040a259c0214019828a000c02483228027000c00584750f6e0024007805112ce4e8c7424009805e000c00a801d006200241448019003e1dfc480885b003600840118013006e4fca011c7b70006001401c4021802a000c004802f00620064144801f0efe1edc015401b8f6e000c5ff842f160d004e001800b0b4a003c00d801505121dfc480885b00260754b6584210c9e242c44188ff10c621b434f833d134e039c0118b0f00422c6a011c01b11fe22d448388990006002c3db842f150a259c1a28d071a320b9c011849e803f00bc018800900320054002800300160a24007869f2452313c00f8de71a3a2d7487f93fd0c9e006c2d281dd120223fc4858cb710da218c44180208033000c0058475001e005434d803f0d3238f4720801b068900264b38033007600c40078003002a00f42ed802d00121a3c1a2834e801300c400a8009000a003c0178003057a) (q (ReplayFast.packedGroup 3 0x426c9ce8035005e002400283b3001600340078027120e1f5c00c8011000e00043db8003003a004c0d2878b16f20bf49aa900907ae0ad4283807b0da208dc388805f0bb64d3c91490b7194d004e00487b7005e002c006800f003200440038001002a00740098093005217f41da8125031e176c9b0802480270024001800b005e007c024800d001e259c00c8011000e0cbc3db8015003a005c04a82e520120f5c15a82371f7a3fd47d388371eb9003e3db8003255a575c9f0801f236d0036004800b0032004400387b70892006c30c400b92ce005400e802f0012002c3db800f00a204d4224800d0c32084c741843f1cfe) (ReplayFast.packedGroup 0 0x350006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34802 : (runProg 6 (evenMask 217) (s34802,get4 s34802 0) p34802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h68 h69 h78 h79 h84 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R (R Z7813 u108 108) u116 116),(R u1 Z3 1)⟩,⟨Z907,(R Z4582 u106 106),Z907,Z907⟩,⟨Z1658,Z5437,Z1658,Z1658⟩,⟨(R u127 Z2439 127),(R Z5781 u106 106),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3617,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R Z4828 u106 106),Z1121,Z1121⟩,⟨Z1824,Z5525,Z1824,Z1824⟩,⟨(R Z2662 u116 116),(R Z6638 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z500,Z3859,Z500,Z500⟩,⟨(R u121 Z1270 121),Z5205,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2022 71),(R Z5613 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2868 127),(R (R Z6997 u28 28) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4339,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1461,(R Z5330 u106 106),Z1461,Z1461⟩,⟨(R Z2237 u108 108),Z5698,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7562 u108 108) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,Z4649,Z961,Z961⟩,⟨Z1712,(R Z5458 u102 102),Z1712,Z1712⟩,⟨(R (R Z2501 u108 108) u110 110),Z5803,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z339 7),Z3666,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z4847,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1845,(R Z5545 u106 106),Z1845,Z1845⟩,⟨Z2735,(R Z6759 u68 68),Z2735,Z2735⟩⟩,⟨⟨Z547,Z4014,Z547,Z547⟩,⟨Z1326,(R Z5248 u106 106),Z1326,Z1326⟩,⟨Z2073,Z5632,Z2073,Z2073⟩,⟨Z2924,(R Z7103 u108 108),Z2924,Z2924⟩⟩,⟨⟨(R u78 Z795 78),(R Z4429 u106 106),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u126 Z1530 126),Z5355,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2254,(R Z5720 u102 102),Z2254,Z2254⟩,⟨(R u127 Z3254 127),(R Z7616 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,Z4775,Z1044,Z1044⟩,⟨(R (R Z1760 u102 102) u106 106),Z5476,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u121 Z2542 121),Z5829,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u1 Z396 1),Z3754,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1198,(R Z4865 u106 106),Z1198,Z1198⟩,⟨(R (R Z1920 u69 69) u102 102),Z5569,(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨(R Z2771 u125 125),(R Z6832 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z584,(R Z4215 u106 106),Z584,Z584⟩,⟨Z1372,(R Z5270 u106 106),Z1372,Z1372⟩,⟨(R u57 Z2100 57),(R Z5656 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2953 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4514 u102 102) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1565,(R Z5376 u106 106),Z1565,Z1565⟩,⟨(R u46 Z2302 46),(R Z5740 u102 102),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u126 Z3304 126),(R Z7696 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3570,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1075 u69 69),Z4809,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1796,Z5496,Z1796,Z1796⟩,⟨Z2605,Z5860,Z2605,Z2605⟩⟩,⟨⟨Z450,Z3809,Z450,Z450⟩,⟨Z1223,Z4887,Z1223,Z1223⟩,⟨(R u7 Z1986 7),Z5595,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2848,(R Z6866 u68 68),Z2848,Z2848⟩⟩,⟨⟨(R u78 Z680 78),Z4278,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1424,Z5292,Z1424,Z1424⟩,⟨(R Z2160 u58 58),Z5675,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3033 57),(R Z7419 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z883,(R Z4547 u102 102),Z883,Z883⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5397,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5762 u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3352,(R (R Z7755 u28 28) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3422,(R Z7823 u108 108),(R u1 Z7 1)⟩,⟨Z915,Z4599,Z915,Z915⟩,⟨(R u1 Z1668 1),(R Z5443 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2454,Z5789,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z319 71),Z3633,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,Z4832,Z1126,Z1126⟩,⟨Z1828,(R (R Z5532 u102 102) u106 106),Z1828,Z1828⟩,⟨Z2667,(R (R Z6727 u68 68) u108 108),Z2667,Z2667⟩⟩,⟨⟨Z515,Z3863,Z515,Z515⟩,⟨(R u121 Z1277 121),Z5215,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2036,Z5618,Z2036,Z2036⟩,⟨Z2884,(R Z7029 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z722 7),Z4359,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1473 u61 61),Z5340,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2241,Z5705,Z2241,Z2241⟩,⟨(R Z3120 u108 108),(R Z7588 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),Z4679,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1723,(R Z5462 u102 102),Z1723,Z1723⟩,⟨(R (R Z2506 u108 108) u110 110),Z5809,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z343 7),Z3692,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R Z4852 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5549 u106 106),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6782 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z553,Z4038,Z553,Z553⟩,⟨Z1338,Z5255,Z1338,Z1338⟩,⟨(R Z2077 u102 102),Z5636,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2928,(R Z7148 u108 108),Z2928,Z2928⟩⟩,⟨⟨(R u78 Z799 78),Z4443,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u126 Z1539 126),(R (R Z5363 u102 102) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2258,(R Z5726 u102 102),Z2258,Z2258⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7639 u108 108),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3530,Z88,Z88⟩,⟨Z1051,Z4779,Z1051,Z1051⟩,⟨(R (R Z1764 u102 102) u106 106),Z5482,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u121 Z2550 121),Z5838,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3776,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z4870,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1925,Z5575,Z1925,Z1925⟩,⟨(R u126 Z2809 126),(R (R Z6841 u28 28) u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z596 u68 68) u108 108),Z4227,(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨Z1381,(R Z5274 u106 106),Z1381,Z1381⟩,⟨(R u121 Z2123 121),(R Z5660 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),(R Z7274 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4522 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1583 127),(R Z5380 u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2332,(R Z5745 u102 102),Z2332,Z2332⟩,⟨Z3319,(R (R Z7728 u108 108) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3579,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z4815 u102 102),Z1082,Z1082⟩,⟨Z1808,Z5506,Z1808,Z1808⟩,⟨Z2611,(R (R Z5990 u28 28) u68 68),Z2611,Z2611⟩⟩,⟨⟨(R Z461 u14 14),Z3825,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1227 84),Z4892,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1993 7),(R Z5600 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2854,(R (R Z6878 u68 68) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u78 Z689 78),Z4302,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u84 Z1428 84),Z5298,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2196,Z5680,Z2196,Z2196⟩,⟨(R u121 Z3047 121),(R (R Z7449 u28 28) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z887 u20 20),(R Z4561 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1638,Z5403,Z1638,Z1638⟩,⟨Z2402,(R Z5766 u106 106),Z2402,Z2402⟩,⟨Z3359,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3428,(R Z7829 u108 108),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),Z4614,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1694 65),Z5448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u46 Z2465 46),Z5793,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u71 Z329 71),Z3644,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z4836,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1832,(R Z5536 u102 102),Z1832,Z1832⟩,⟨Z2672,(R Z6741 u68 68),Z2672,Z2672⟩⟩,⟨⟨Z529,Z3875,Z529,Z529⟩,⟨Z1288,Z5228,Z1288,Z1288⟩,⟨Z2047,Z5622,Z2047,Z2047⟩,⟨(R (R Z2899 u54 54) u64 64),Z7048,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z764,Z4386,Z764,Z764⟩,⟨Z1485,Z5344,Z1485,Z1485⟩,⟨Z2246,(R (R Z5711 u102 102) u106 106),Z2246,Z2246⟩,⟨(R u126 Z3201 126),(R Z7592 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z4710,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1729,(R Z5467 u106 106),Z1729,Z1729⟩,⟨(R u57 Z2515 57),Z5818,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3708,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z4856 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1879,Z5556,Z1879,Z1879⟩,⟨Z2755,(R (R Z6791 u68 68) u116 116),Z2755,Z2755⟩⟩,⟨⟨Z561,Z4195,Z561,Z561⟩,⟨Z1355,(R Z5261 u102 102),Z1355,Z1355⟩,⟨Z2081,Z5643,Z2081,Z2081⟩,⟨(R u57 Z2941 57),Z7191,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z803,Z4482,Z803,Z803⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5367 u102 102),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2262,(R Z5730 u102 102),Z2262,Z2262⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7663 u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1058,(R Z4789 u106 106),Z1058,Z1058⟩,⟨Z1782,Z5486,Z1782,Z1782⟩,⟨Z2564,Z5847,Z2564,Z2564⟩⟩,⟨⟨(R u65 Z424 65),Z3784,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,Z4874,Z1212,Z1212⟩,⟨Z1931,Z5584,Z1931,Z1931⟩,⟨Z2825,(R (R Z6847 u28 28) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R Z620 u14 14),Z4243,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1389,Z5281,Z1389,Z1389⟩,⟨(R Z2131 u106 106),(R Z5665 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7288 u108 108) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4527 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1590,Z5385,Z1590,Z1590⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5753 u106 106),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3326,(R Z7743 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z270,Z3594,Z270,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),Z4819,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1816,Z5513,Z1816,Z1816⟩,⟨Z2620,(R (R Z6022 u68 68) u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u78 Z472 78),Z3829,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1239 57),Z4898,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),(R Z5604 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2858,(R Z6955 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4322,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1433,Z5304,Z1433,Z1433⟩,⟨Z2210,Z5688,Z2210,Z2210⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7470 u108 108),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z897,(R Z4566 u106 106),Z897,Z897⟩,⟨Z1646,(R Z5421 u106 106),Z1646,Z1646⟩,⟨(R Z2426 u63 63),(R Z5771 u106 106),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3376,(R Z7778 u108 108),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R Z7842 u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),Z4630,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1701 65),(R (R Z5454 u102 102) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2488,Z5798,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z335 7),Z3656,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z4842,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1836,(R Z5540 u102 102),Z1836,Z1836⟩,⟨Z2680,(R Z6753 u68 68),Z2680,Z2680⟩⟩,⟨⟨Z543,Z4002,Z543,Z543⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5238,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2055,Z5627,Z2055,Z2055⟩,⟨Z2907,(R Z7072 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R Z779 u14 14),Z4407,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1496 u125 125),Z5350,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2250,(R (R Z5715 u102 102) u106 106),Z2250,Z2250⟩,⟨(R u126 Z3208 126),(R Z7596 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z4771,Z1023,Z1023⟩,⟨Z1736,(R Z5471 u106 106),Z1736,Z1736⟩,⟨(R u57 Z2525 57),Z5823,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R Z386 u68 68),Z3735,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1182,(R Z4861 u106 106),Z1182,Z1182⟩,⟨Z1909,Z5564,Z1909,Z1909⟩,⟨(R Z2766 u125 125),(R Z6811 u68 68),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4209 u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1364 u28 28),(R Z5265 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2089 57),Z5650,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7217 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z814 1),Z4498,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1555,(R Z5371 u102 102),Z1555,Z1555⟩,⟨Z2268,(R Z5735 u102 102),Z2268,Z2268⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7674 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3563,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1070 u69 69),(R Z4802 u102 102),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1790,Z5491,Z1790,Z1790⟩,⟨(R (R Z2585 u54 54) u58 58),Z5854,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),Z3801,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),Z4883,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z1942 46),Z5590,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2831,(R (R Z6859 u68 68) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u78 Z635 78),(R Z4270 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1393,Z5286,Z1393,Z1393⟩,⟨(R u46 Z2147 46),(R Z5669 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3020 57),(R Z7361 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z871,(R Z4535 u102 102),Z871,Z871⟩,⟨(R Z1600 u79 79),Z5392,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5757 u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3337,(R Z7749 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3613,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1108,Z4823,Z1108,Z1108⟩,⟨Z1820,Z5519,Z1820,Z1820⟩,⟨Z2635,(R (R Z6562 u28 28) u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u78 Z483 78),Z3835,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u57 Z1250 57),(R Z5197 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2016 71),(R Z5609 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2863,(R Z6978 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4330 u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u84 Z1438 84),Z5319,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2232,Z5693,Z2232,Z2232⟩,⟨Z3071,(R Z7491 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u84 Z903 84),(R Z4575 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1654,(R Z5432 u102 102),Z1654,Z1654⟩,⟨Z2432,(R Z5776 u106 106),Z2432,Z2432⟩,⟨Z3385,(R Z7799 u108 108),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,(R Z7814 u108 108),(R u1 Z4 1)⟩,⟨Z908,(R Z4583 u106 106),Z908,Z908⟩,⟨Z1659,Z5438,Z1659,Z1659⟩,⟨(R u127 Z2441 127),(R Z5783 u106 106),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3619,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,Z4829,Z1123,Z1123⟩,⟨Z1825,Z5527,Z1825,Z1825⟩,⟨(R Z2663 u116 116),(R Z6646 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z503,Z3860,Z503,Z503⟩,⟨(R u121 Z1271 121),(R Z5211 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2023 71),(R Z5614 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2869 127),(R Z7000 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4346,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5333,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2238 u108 108),Z5699,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7568 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,Z4651,Z969,Z969⟩,⟨Z1714,(R Z5459 u102 102),Z1714,Z1714⟩,⟨(R (R Z2502 u108 108) u110 110),Z5804,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z340 7),Z3689,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R (R Z4849 u102 102) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5546 u106 106),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6760 u68 68) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z548,Z4022,Z548,Z548⟩,⟨Z1328,Z5249,Z1328,Z1328⟩,⟨Z2074,Z5633,Z2074,Z2074⟩,⟨(R Z2925 u116 116),(R (R Z7133 u28 28) u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u78 Z796 78),(R Z4430 u106 106),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u126 Z1533 126),Z5357,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2255,(R Z5721 u102 102),Z2255,Z2255⟩,⟨(R u127 Z3255 127),(R Z7621 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3522,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z4776,Z1046,Z1046⟩,⟨(R Z1761 u102 102),Z5478,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2544 121),Z5832,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3756,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,(R Z4866 u106 106),Z1202,Z1202⟩,⟨(R (R Z1921 u69 69) u102 102),Z5572,(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,⟨(R u126 Z2800 126),(R (R Z6835 u68 68) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z593 u68 68),Z4218,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1373,(R Z5271 u106 106),Z1373,Z1373⟩,⟨(R u57 Z2102 57),(R Z5657 u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2955 121),(R Z7256 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4515 u102 102) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1579 u63 63),(R Z5377 u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u46 Z2304 46),(R Z5741 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u126 Z3305 126),(R Z7708 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3572,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z4810,Z1076,Z1076⟩,⟨Z1797,Z5500,Z1797,Z1797⟩,⟨(R Z2607 u116 116),Z5863,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z454,Z3818,Z454,Z454⟩,⟨Z1224,Z4889,Z1224,Z1224⟩,⟨(R u7 Z1987 7),Z5596,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2849 u63 63),(R (R Z6867 u68 68) u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u78 Z681 78),Z4283,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u84 Z1425 84),Z5294,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2189,Z5676,Z2189,Z2189⟩,⟨(R u57 Z3034 57),(R Z7421 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z884,(R Z4554 u106 106),Z884,Z884⟩,⟨(R (R Z1631 u28 28) u64 64),Z5398,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5763 u106 106),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3353,(R (R Z7759 u28 28) u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R Z7825 u116 116),(R u1 Z15 1)⟩,⟨Z917,Z4602,Z917,Z917⟩,⟨(R u1 Z1672 1),(R Z5444 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,Z5790,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z321 71),Z3635,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1127,Z4833,Z1127,Z1127⟩,⟨Z1829,(R Z5533 u102 102),Z1829,Z1829⟩,⟨Z2668,(R Z6737 u68 68),Z2668,Z2668⟩⟩,⟨⟨Z517,Z3864,Z517,Z517⟩,⟨(R u121 Z1279 121),(R Z5224 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2041,Z5619,Z2041,Z2041⟩,⟨Z2885,(R (R Z7032 u108 108) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z723 7),Z4374,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1475,(R Z5341 u102 102),Z1475,Z1475⟩,⟨Z2243,(R (R Z5708 u102 102) u106 106),Z2243,Z2243⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7589 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),Z4683,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1724,(R Z5464 u106 106),Z1724,Z1724⟩,⟨Z2507,Z5811,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z344 7),Z3696,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z4853 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),Z5551,(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R Z2745 u61 61),(R (R Z6783 u28 28) u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z555,Z4042,Z555,Z555⟩,⟨Z1339,(R (R Z5258 u102 102) u106 106),Z1339,Z1339⟩,⟨(R Z2078 u102 102),Z5638,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2929 u116 116),(R Z7154 u108 108),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u78 Z800 78),(R Z4470 u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u126 Z1541 126),(R Z5364 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2259,(R Z5727 u102 102),Z2259,Z2259⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7648 u28 28) u108 108),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3531,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,Z4782,Z1053,Z1053⟩,⟨Z1765,Z5483,Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z5839,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3778,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),Z4871,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z1926 46),Z5578,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z2813 126),(R (R Z6843 u28 28) u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z597 u68 68) u108 108),Z4231,(R (R Z597 u68 68) u108 108),(R (R Z597 u68 68) u108 108)⟩,⟨Z1384,(R Z5275 u106 106),Z1384,Z1384⟩,⟨(R u121 Z2125 121),(R Z5661 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),(R Z7276 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4523 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1584,Z5382,Z1584,Z1584⟩,⟨Z2334,(R Z5747 u102 102),Z2334,Z2334⟩,⟨Z3321,(R Z7734 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z247,Z3589,Z247,Z247⟩,⟨Z1088,(R Z4816 u106 106),Z1088,Z1088⟩,⟨Z1813,(R Z5510 u102 102),Z1813,Z1813⟩,⟨(R Z2612 u116 116),(R Z5998 u68 68),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z462 u14 14),Z3826,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1228,Z4894,Z1228,Z1228⟩,⟨(R u7 Z1995 7),(R Z5601 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2855,(R (R (R Z6879 u68 68) u108 108) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u78 Z690 78),Z4303,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u84 Z1429 84),Z5299,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2197,Z5682,Z2197,Z2197⟩,⟨(R u121 Z3048 121),(R Z7457 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u84 Z891 84),(R Z4562 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1640,Z5408,Z1640,Z1640⟩,⟨Z2412,(R Z5768 u106 106),Z2412,Z2412⟩,⟨Z3372,(R Z7767 u28 28),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R Z7830 u116 116),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z4625,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1695 65),Z5449,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u46 Z2467 46),Z5794,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u71 Z332 71),Z3645,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z4838 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1833,(R Z5537 u102 102),Z1833,Z1833⟩,⟨Z2674,(R Z6743 u68 68),Z2674,Z2674⟩⟩,⟨⟨Z535,Z3881,Z535,Z535⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5231,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2049,Z5623,Z2049,Z2049⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7049 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z775,Z4390,Z775,Z775⟩,⟨Z1487,Z5345,Z1487,Z1487⟩,⟨Z2247,(R (R Z5712 u102 102) u106 106),Z2247,Z2247⟩,⟨(R u126 Z3203 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z4711,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1732,(R Z5468 u106 106),Z1732,Z1732⟩,⟨(R u57 Z2518 57),Z5819,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z368 71),Z3713,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z4857 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1893,Z5559,Z1893,Z1893⟩,⟨Z2757,(R Z6799 u68 68),Z2757,Z2757⟩⟩,⟨⟨Z564,Z4199,Z564,Z564⟩,⟨Z1358,(R Z5262 u102 102),Z1358,Z1358⟩,⟨(R Z2082 u102 102),Z5644,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2945 57),(R Z7192 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z804,Z4486,Z804,Z804⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5368 u102 102),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2264,(R Z5732 u102 102),Z2264,Z2264⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7665 u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3547,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,Z4790,Z1060,Z1060⟩,⟨Z1787,Z5488,Z1787,Z1787⟩,⟨Z2576,Z5848,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z427 65),Z3786,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),Z4877,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z1935 46),(R Z5587 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2826,(R Z6849 u68 68),Z2826,Z2826⟩⟩,⟨⟨(R Z621 u14 14),Z4259,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1390,Z5282,Z1390,Z1390⟩,⟨Z2140,(R Z5666 u106 106),Z2140,Z2140⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z859,(R Z4530 u102 102),Z859,Z859⟩,⟨(R u127 Z1592 127),Z5387,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5754 u106 106),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3327,(R (R Z7744 u28 28) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z272 u14 14),Z3606,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1103,Z4820,Z1103,Z1103⟩,⟨Z1817,Z5514,Z1817,Z1817⟩,⟨Z2623,(R Z6194 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z477 78),Z3830,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u57 Z1242 57),Z4899,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2010 71),(R Z5605 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2859 127),(R Z6961 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4326 u102 102),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u84 Z1434 84),Z5315,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2212,Z5689,Z2212,Z2212⟩,⟨(R u121 Z3058 121),(R Z7472 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z899,(R Z4567 u106 106),Z899,Z899⟩,⟨Z1649,Z5423,Z1649,Z1649⟩,⟨Z2428,(R Z5772 u106 106),Z2428,Z2428⟩,⟨Z3380,(R Z7780 u116 116),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R (R Z7844 u108 108) u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),Z4634,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1703 65),(R Z5455 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z5799,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z336 7),Z3661,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z4844,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1837,(R Z5542 u106 106),Z1837,Z1837⟩,⟨Z2683,(R (R Z6754 u28 28) u68 68),Z2683,Z2683⟩⟩,⟨⟨(R Z544 u79 79),(R Z4005 u102 102),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1317,Z5239,Z1317,Z1317⟩,⟨Z2061,Z5628,Z2061,Z2061⟩,⟨Z2908,(R Z7078 u108 108),Z2908,Z2908⟩⟩,⟨⟨(R Z780 u14 14),Z4411,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1497 u125 125),(R Z5352 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2251,(R Z5717 u102 102),Z2251,Z2251⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7608 u108 108),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,Z4772,Z1032,Z1032⟩,⟨Z1741,Z5473,Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z5824,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z387,Z3746,Z387,Z387⟩,⟨Z1191,(R Z4862 u106 106),Z1191,Z1191⟩,⟨Z1911,Z5566,Z1911,Z1911⟩,⟨(R Z2767 u125 125),(R (R Z6814 u68 68) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z573,(R Z4210 u102 102),Z573,Z573⟩,⟨(R Z1365 u28 28),(R Z5266 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2095 57),(R (R Z5653 u102 102) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),(R Z7223 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4502,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1556,(R Z5373 u106 106),Z1556,Z1556⟩,⟨Z2295,(R Z5736 u102 102),Z2295,Z2295⟩,⟨(R u126 Z3301 126),(R Z7676 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨Z163,Z3564,Z163,Z163⟩,⟨(R Z1072 u69 69),(R Z4803 u106 106),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1792,Z5492,Z1792,Z1792⟩,⟨(R (R Z2586 u54 54) u58 58),Z5855,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z436,Z3803,Z436,Z436⟩,⟨(R u84 Z1220 84),Z4884,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1977,Z5591,Z1977,Z1977⟩,⟨Z2832,(R (R Z6861 u68 68) u116 116),Z2832,Z2832⟩⟩,⟨⟨Z644,(R Z4271 u102 102),Z644,Z644⟩,⟨Z1421,Z5288,Z1421,Z1421⟩,⟨(R u46 Z2149 46),(R Z5670 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3021 57),(R Z7373 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z873,(R Z4539 u102 102),Z873,Z873⟩,⟨Z1606,Z5393,Z1606,Z1606⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5758 u106 106),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3339,(R (R Z7750 u28 28) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3614,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1109,Z4824,Z1109,Z1109⟩,⟨Z1821,(R Z5521 u102 102),Z1821,Z1821⟩,⟨Z2637,Z6602,Z2637,Z2637⟩⟩,⟨⟨(R Z490 u106 106),Z3837,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1251 57),(R Z5198 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2018 71),(R Z5610 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2864,(R Z6980 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z707 7),(R Z4331 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1440 84),Z5324,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2233,Z5694,Z2233,Z2233⟩,⟨Z3079,(R Z7508 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u84 Z904 84),(R Z4577 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1655,(R Z5433 u106 106),Z1655,Z1655⟩,⟨(R u127 Z2433 127),(R Z5777 u106 106),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3386,(R Z7801 u116 116),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R Z7821 u116 116),(R u1 Z5 1)⟩,⟨Z909,Z4590,Z909,Z909⟩,⟨(R u1 Z1663 1),Z5439,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2444 127),(R Z5784 u106 106),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3620,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,Z4830,Z1124,Z1124⟩,⟨Z1826,Z5529,Z1826,Z1826⟩,⟨(R Z2664 u116 116),(R (R Z6694 u108 108) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z509,Z3861,Z509,Z509⟩,⟨(R u121 Z1274 121),(R Z5212 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2024,(R Z5615 u106 106),Z2024,Z2024⟩,⟨Z2874,Z7016,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z719 7),Z4347,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5335,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2239 u108 108),Z5700,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7577,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3472,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z997 84),Z4659,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1715,(R Z5460 u102 102),Z1715,Z1715⟩,⟨(R (R Z2503 u108 108) u110 110),Z5807,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z341 7),Z3690,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R Z4850 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5547 u106 106),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6762 u68 68) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z550,Z4026,Z550,Z550⟩,⟨Z1336,Z5251,Z1336,Z1336⟩,⟨Z2075,Z5634,Z2075,Z2075⟩,⟨(R Z2926 u116 116),(R Z7141 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4431 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u126 Z1535 126),Z5358,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2256,(R Z5722 u102 102),Z2256,Z2256⟩,⟨(R u127 Z3256 127),Z7622,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,Z4777,Z1047,Z1047⟩,⟨(R Z1762 u106 106),Z5479,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2547 121),Z5833,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z402 1),Z3757,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),Z4868,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z1922 u69 69) u102 102),Z5573,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u126 Z2803 126),(R (R Z6837 u68 68) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z594 u68 68) u108 108),Z4222,(R (R Z594 u68 68) u108 108),(R (R Z594 u68 68) u108 108)⟩,⟨Z1378,(R Z5272 u106 106),Z1378,Z1378⟩,⟨Z2105,(R Z5658 u102 102),Z2105,Z2105⟩,⟨(R u121 Z2956 121),(R Z7261 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4518 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1580,(R Z5378 u106 106),Z1580,Z1580⟩,⟨Z2310,(R Z5743 u102 102),Z2310,Z2310⟩,⟨(R u126 Z3306 126),(R Z7714 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3574,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z4811,Z1077,Z1077⟩,⟨Z1799,Z5503,Z1799,Z1799⟩,⟨(R Z2608 u116 116),Z5864,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z456,Z3823,Z456,Z456⟩,⟨(R u84 Z1225 84),Z4890,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1990 7),(R (R Z5598 u102 102) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2852,(R (R Z6874 u68 68) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z683 78),Z4291,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1426,Z5295,Z1426,Z1426⟩,⟨Z2191,Z5677,Z2191,Z2191⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7439,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z885 u20 20),(R Z4558 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5400,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z5764 u106 106),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3355,(R (R Z7761 u28 28) u116 116),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R Z7827 u108 108),(R u1 Z16 1)⟩,⟨Z932,Z4606,Z932,Z932⟩,⟨(R u65 Z1689 65),Z5446,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z5791,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z322 71),Z3641,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1128,Z4834,Z1128,Z1128⟩,⟨Z1830,(R Z5534 u102 102),Z1830,Z1830⟩,⟨Z2669,(R (R Z6738 u28 28) u68 68),Z2669,Z2669⟩⟩,⟨⟨Z522,Z3866,Z522,Z522⟩,⟨(R u121 Z1280 121),(R Z5225 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2042,Z5620,Z2042,Z2042⟩,⟨Z2888,Z7042,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z725 7),(R Z4379 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1476,(R Z5342 u106 106),Z1476,Z1476⟩,⟨Z2244,(R (R Z5709 u102 102) u106 106),Z2244,Z2244⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7590 u28 28),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4698,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1726,(R Z5465 u106 106),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z5814,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3703,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z4854 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z1870 u68 68) u108 108) u116 116),Z5552,(R (R (R Z1870 u68 68) u108 108) u116 116),(R (R (R Z1870 u68 68) u108 108) u116 116)⟩,⟨Z2748,(R Z6786 u68 68),Z2748,Z2748⟩⟩,⟨⟨Z557,Z4190,Z557,Z557⟩,⟨Z1340,(R Z5259 u102 102),Z1340,Z1340⟩,⟨(R Z2079 u102 102),Z5639,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z2930 u116 116),(R Z7156 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z801,(R Z4474 u106 106),Z801,Z801⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5365 u102 102),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2260,(R Z5728 u102 102),Z2260,Z2260⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7650 u28 28) u116 116),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3534,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z4786,Z1054,Z1054⟩,⟨Z1770,Z5484,Z1770,Z1770⟩,⟨Z2556,Z5840,Z2556,Z2556⟩⟩,⟨⟨(R u65 Z421 65),Z3780,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),Z4872,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1928,Z5581,Z1928,Z1928⟩,⟨(R u126 Z2816 126),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),Z4234,(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨Z1386,Z5277,Z1386,Z1386⟩,⟨(R u121 Z2126 121),(R Z5663 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),(R Z7283 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4525 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1586 127),Z5383,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2336,(R Z5748 u102 102),Z2336,Z2336⟩,⟨Z3323,(R (R Z7737 u28 28) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3591,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4817,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1814,(R Z5511 u106 106),Z1814,Z1814⟩,⟨Z2613,(R Z6002 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z467 78),Z3827,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1232,Z4895,Z1232,Z1232⟩,⟨(R u7 Z1996 7),(R Z5602 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2856 127),(R (R Z6880 u68 68) u108 108),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u78 Z692 78),Z4306,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u84 Z1431 84),Z5300,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2198,Z5684,Z2198,Z2198⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7459 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u84 Z892 84),(R Z4563 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1642,Z5409,Z1642,Z1642⟩,⟨Z2423,(R Z5769 u106 106),Z2423,Z2423⟩,⟨Z3373,(R (R Z7768 u28 28) u116 116),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,(R Z7832 u116 116),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z4626,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1698 65),Z5451,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2469 46),Z5796,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3647,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u7 Z1137 7),(R Z4839 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1834,(R Z5538 u102 102),Z1834,Z1834⟩,⟨Z2677,(R (R Z6744 u68 68) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R Z540 u79 79),Z3939,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5236 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2052,Z5625,Z2052,Z2052⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7051 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z777,Z4391,Z777,Z777⟩,⟨Z1490,Z5346,Z1490,Z1490⟩,⟨Z2248,(R (R Z5713 u102 102) u106 106),Z2248,Z2248⟩,⟨(R u126 Z3204 126),(R Z7594 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z4722,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1734,(R Z5469 u106 106),Z1734,Z1734⟩,⟨(R u57 Z2522 57),Z5820,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z369 71),Z3716,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z4859 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1894,Z5560,Z1894,Z1894⟩,⟨Z2758,(R (R Z6802 u68 68) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R Z569 u28 28),Z4206,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1361,(R Z5263 u102 102),Z1361,Z1361⟩,⟨Z2083,Z5647,Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R Z7198 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z809 u79 79),Z4490,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1553,(R Z5369 u102 102),Z1553,Z1553⟩,⟨Z2266,(R Z5733 u102 102),Z2266,Z2266⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7669 u108 108),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3548,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,Z4792,Z1064,Z1064⟩,⟨Z1788,Z5489,Z1788,Z1788⟩,⟨(R (R Z2581 u54 54) u58 58),Z5850,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z428 65),Z3789,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),Z4879,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1937,(R Z5588 u106 106),Z1937,Z1937⟩,⟨Z2828,(R Z6856 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z631 78),Z4266,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1391,Z5283,Z1391,Z1391⟩,⟨(R u46 Z2141 46),(R Z5667 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7341 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z864,(R Z4531 u102 102),Z864,Z864⟩,⟨(R u127 Z1594 127),Z5388,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5755 u106 106),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3333,(R (R Z7746 u28 28) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u78 Z284 78),Z3609,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1104,Z4821,Z1104,Z1104⟩,⟨Z1818,Z5515,Z1818,Z1818⟩,⟨Z2632,(R Z6410 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u78 Z478 78),Z3832,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1244 57),Z4901,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2012 71),(R Z5606 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2860 127),Z6965,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4327 u102 102),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u84 Z1435 84),(R Z5316 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2213,Z5690,Z2213,Z2213⟩,⟨(R u121 Z3059 121),Z7482,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u84 Z901 84),(R Z4570 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1652,Z5424,Z1652,Z1652⟩,⟨Z2429,(R Z5774 u106 106),Z2429,Z2429⟩,⟨Z3382,(R (R Z7792 u108 108) u116 116),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3447,(R (R Z7849 u108 108) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z4635,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1704 65),(R Z5456 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,Z5800,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z337 7),Z3663,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z4845,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1838,(R Z5543 u106 106),Z1838,Z1838⟩,⟨(R Z2689 u20 20),(R Z6756 u68 68),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4006 u102 102),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1322,Z5240,Z1322,Z1322⟩,⟨Z2062,Z5629,Z2062,Z2062⟩,⟨Z2914,(R Z7080 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R Z782 u14 14),(R Z4426 u102 102),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1498 u125 125),(R Z5353 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2252,(R Z5718 u102 102),Z2252,Z2252⟩,⟨(R u127 Z3246 127),Z7612,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,(R Z4773 u102 102),Z1038,Z1038⟩,⟨Z1754,Z5474,Z1754,Z1754⟩,⟨(R u121 Z2538 121),Z5825,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3750,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1196,(R Z4863 u106 106),Z1196,Z1196⟩,⟨Z1914,Z5567,Z1914,Z1914⟩,⟨(R Z2769 u125 125),(R Z6822 u68 68),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z575,(R Z4211 u102 102),Z575,Z575⟩,⟨Z1368,(R Z5268 u106 106),Z1368,Z1368⟩,⟨(R u57 Z2097 57),(R Z5654 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2951 121),(R Z7244 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4506,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1558,(R Z5374 u106 106),Z1558,Z1558⟩,⟨(R u46 Z2297 46),(R Z5738 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u126 Z3302 126),(R (R Z7683 u108 108) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3566,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1073 u69 69),Z4804,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1793,Z5494,Z1793,Z1793⟩,⟨Z2592,Z5857,Z2592,Z2592⟩⟩,⟨⟨Z440,Z3805,Z440,Z440⟩,⟨(R u84 Z1221 84),Z4885,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1981 7),Z5592,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2837,(R Z6864 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4274 u106 106),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u84 Z1422 84),Z5289,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2151,Z5672,Z2151,Z2151⟩,⟨(R u57 Z3022 57),(R (R Z7393 u108 108) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z881,(R Z4542 u102 102),Z881,Z881⟩,⟨Z1614,Z5394,Z1614,Z1614⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5759 u106 106),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3341,(R (R Z7752 u28 28) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z3615,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1114,Z4826,Z1114,Z1114⟩,⟨Z1822,(R Z5522 u106 106),Z1822,Z1822⟩,⟨(R Z2660 u116 116),(R Z6614 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z493,Z3854,Z493,Z493⟩,⟨(R u121 Z1265 121),Z5200,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2019 71),(R Z5611 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2865 127),(R Z6988 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4334,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1443,Z5328,Z1443,Z1443⟩,⟨Z2234,Z5695,Z2234,Z2234⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7518 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u84 Z905 84),(R Z4578 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1656,Z5434,Z1656,Z1656⟩,⟨(R u127 Z2435 127),(R Z5779 u106 106),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3388,(R Z7808 u108 108),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,Z7822,(R u1 Z6 1)⟩,⟨Z910,Z4598,Z910,Z910⟩,⟨(R u1 Z1666 1),Z5440,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u79 79),(R Z5786 u106 106),(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u7 Z317 7),Z3632,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,Z4831,Z1125,Z1125⟩,⟨Z1827,Z5530,Z1827,Z1827⟩,⟨Z2665,(R Z6724 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z514,Z3862,Z514,Z514⟩,⟨(R u121 Z1276 121),Z5214,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z5617,Z2030,Z2030⟩,⟨Z2878,(R Z7025 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z720 7),Z4358,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5337,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2240 u108 108),Z5702,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3119 u116 116),(R Z7578 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3475,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),Z4666,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1720,(R Z5461 u102 102),Z1720,Z1720⟩,⟨(R Z2504 u110 110),Z5808,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z342 7),Z3691,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z4851 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1867 u68 68) u116 116),(R Z5548 u106 106),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6772 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z551,Z4034,Z551,Z551⟩,⟨Z1337,Z5253,Z1337,Z1337⟩,⟨Z2076,Z5635,Z2076,Z2076⟩,⟨(R Z2927 u116 116),Z7145,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u78 Z798 78),Z4434,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5360,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2257,(R Z5725 u102 102),Z2257,Z2257⟩,⟨(R u127 Z3257 127),(R (R Z7628 u108 108) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3528,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1049,Z4778,Z1049,Z1049⟩,⟨(R (R Z1763 u102 102) u106 106),Z5481,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u121 Z2548 121),Z5835,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z405 1),Z3775,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1204 u20 20),Z4869,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z1923 u69 69),Z5574,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u126 Z2807 126),(R (R Z6840 u28 28) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4223,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1379,(R Z5273 u106 106),Z1379,Z1379⟩,⟨(R u121 Z2121 121),(R Z5659 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2957 121),(R Z7268 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4521 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1581,(R Z5379 u106 106),Z1581,Z1581⟩,⟨(R Z2321 u61 61),(R Z5744 u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3317,(R Z7716 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3575,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z4813,Z1079,Z1079⟩,⟨Z1805,Z5504,Z1805,Z1805⟩,⟨(R Z2610 u116 116),Z5866,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z460,Z3824,Z460,Z460⟩,⟨(R u84 Z1226 84),Z4891,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1992 7),(R Z5599 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2853 127),(R (R Z6876 u68 68) u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u78 Z684 78),Z4294,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1427,Z5296,Z1427,Z1427⟩,⟨Z2194,Z5678,Z2194,Z2194⟩,⟨(R u121 Z3046 121),Z7443,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z886 u20 20),(R Z4559 u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1633,Z5401,Z1633,Z1633⟩,⟨Z2401,(R Z5765 u106 106),Z2401,Z2401⟩,⟨Z3357,(R (R Z7763 u28 28) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R (R Z7828 u108 108) u116 116),(R u1 Z18 1)⟩,⟨Z935,Z4610,Z935,Z935⟩,⟨(R u65 Z1692 65),Z5447,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z5792,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z328 71),Z3642,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z4835,Z1129,Z1129⟩,⟨Z1831,(R Z5535 u102 102),Z1831,Z1831⟩,⟨Z2671,(R Z6740 u68 68),Z2671,Z2671⟩⟩,⟨⟨Z523,Z3868,Z523,Z523⟩,⟨Z1282,Z5227,Z1282,Z1282⟩,⟨Z2044,Z5621,Z2044,Z2044⟩,⟨Z2897,(R Z7043 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z758,(R Z4383 u106 106),Z758,Z758⟩,⟨Z1484,Z5343,Z1484,Z1484⟩,⟨Z2245,(R (R Z5710 u102 102) u106 106),Z2245,Z2245⟩,⟨(R u126 Z3200 126),(R Z7591 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4702,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1728,(R Z5466 u106 106),Z1728,Z1728⟩,⟨(R u57 Z2512 57),Z5817,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3706,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z4855 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1871,Z5555,Z1871,Z1871⟩,⟨Z2749,(R (R Z6789 u68 68) u108 108),Z2749,Z2749⟩⟩,⟨⟨Z559,Z4191,Z559,Z559⟩,⟨Z1341,(R Z5260 u102 102),Z1341,Z1341⟩,⟨(R Z2080 u102 102),Z5640,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2939 57),(R (R Z7168 u108 108) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z802,Z4478,Z802,Z802⟩,⟨(R u126 Z1544 126),(R Z5366 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2261,(R Z5729 u102 102),Z2261,Z2261⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7651 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R Z4788 u102 102),Z1056,Z1056⟩,⟨Z1773,Z5485,Z1773,Z1773⟩,⟨Z2560,Z5844,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z422 65),Z3783,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,Z4873,Z1210,Z1210⟩,⟨(R u46 Z1929 46),Z5582,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2821 u102 102),(R (R (R Z6846 u28 28) u68 68) u116 116),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z599,Z4239,Z599,Z599⟩,⟨Z1388,Z5278,Z1388,Z1388⟩,⟨(R u121 Z2128 121),(R Z5664 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7285 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4526 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1588 127),Z5384,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2339,(R Z5750 u102 102),Z2339,Z2339⟩,⟨Z3325,(R (R Z7739 u28 28) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3593,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4818,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1815,Z5512,Z1815,Z1815⟩,⟨Z2619,(R (R Z6014 u68 68) u108 108),Z2619,Z2619⟩⟩,⟨⟨Z469,Z3828,Z469,Z469⟩,⟨Z1235,Z4896,Z1235,Z1235⟩,⟨(R u7 Z1997 7),(R Z5603 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2857,(R (R Z6881 u68 68) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u78 Z695 78),Z4315,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1432,Z5301,Z1432,Z1432⟩,⟨Z2207,Z5685,Z2207,Z2207⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7464 u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u84 Z894 84),(R Z4565 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1643,(R Z5420 u102 102),Z1643,Z1643⟩,⟨(R Z2425 u63 63),(R Z5770 u106 106),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3375,(R Z7772 u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R (R Z7838 u108 108) u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),Z4627,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1700 65),Z5452,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z5797,Z2472,Z2472⟩⟩,⟨⟨Z334,Z3649,Z334,Z334⟩,⟨(R u7 Z1139 7),Z4840,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1835,(R Z5539 u102 102),Z1835,Z1835⟩,⟨Z2678,(R (R Z6746 u68 68) u116 116),Z2678,Z2678⟩⟩,⟨⟨(R Z541 u79 79),Z3982,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5237 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2053,Z5626,Z2053,Z2053⟩,⟨(R (R Z2904 u54 54) u64 64),Z7071,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z778,Z4399,Z778,Z778⟩,⟨(R Z1495 u125 125),Z5347,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2249,(R (R Z5714 u102 102) u106 106),Z2249,Z2249⟩,⟨(R u126 Z3206 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z4770,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1735,(R Z5470 u106 106),Z1735,Z1735⟩,⟨(R u57 Z2524 57),Z5821,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z370 71),Z3729,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z4860 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1897,Z5563,Z1897,Z1897⟩,⟨Z2761,(R (R Z6808 u28 28) u68 68),Z2761,Z2761⟩⟩,⟨⟨(R Z570 u28 28),Z4207,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1363 u28 28),(R Z5264 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2086 57),Z5648,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),(R Z7200 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z811,Z4494,Z811,Z811⟩,⟨Z1554,(R Z5370 u102 102),Z1554,Z1554⟩,⟨Z2267,(R Z5734 u102 102),Z2267,Z2267⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7671 u116 116),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3550,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,Z4796,Z1067,Z1067⟩,⟨Z1789,Z5490,Z1789,Z1789⟩,⟨(R (R Z2582 u54 54) u58 58),Z5853,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z430 65),Z3793,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1217,Z4881,Z1217,Z1217⟩,⟨(R u46 Z1939 46),Z5589,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2829,(R Z6858 u68 68),Z2829,Z2829⟩⟩,⟨⟨(R u78 Z632 78),Z4267,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1392,Z5285,Z1392,Z1392⟩,⟨(R u46 Z2143 46),(R Z5668 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3018,(R (R Z7358 u28 28) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z869,(R Z4534 u102 102),Z869,Z869⟩,⟨(R u127 Z1597 127),Z5390,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5756 u106 106),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3335,(R Z7747 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z285,Z3611,Z285,Z285⟩,⟨Z1105,Z4822,Z1105,Z1105⟩,⟨Z1819,Z5517,Z1819,Z1819⟩,⟨Z2634,(R (R Z6554 u28 28) u108 108),Z2634,Z2634⟩⟩,⟨⟨Z480,Z3833,Z480,Z480⟩,⟨(R u57 Z1248 57),Z5196,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2013 71),(R Z5608 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2862 127),(R Z6967 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4329 u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u84 Z1437 84),(R Z5317 u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2228,Z5691,Z2228,Z2228⟩,⟨(R u121 Z3060 121),(R (R Z7484 u108 108) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u84 Z902 84),(R Z4571 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1653,Z5431,Z1653,Z1653⟩,⟨(R u127 Z2430 127),(R Z5775 u106 106),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3384,Z7798,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3469,(R (R Z7851 u108 108) u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z4638,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1706,(R Z5457 u102 102),Z1706,Z1706⟩,⟨Z2500,Z5802,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z338 7),Z3665,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z4846,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1839,(R Z5544 u106 106),Z1839,Z1839⟩,⟨Z2719,(R Z6757 u68 68),Z2719,Z2719⟩⟩,⟨⟨Z546,(R Z4010 u106 106),Z546,Z546⟩,⟨Z1325,(R Z5247 u102 102),Z1325,Z1325⟩,⟨Z2064,Z5630,Z2064,Z2064⟩,⟨Z2920,(R Z7097 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z783,(R Z4427 u102 102),Z783,Z783⟩,⟨(R Z1499 u125 125),Z5354,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2253,(R Z5719 u102 102),Z2253,Z2253⟩,⟨(R u127 Z3247 127),(R Z7614 u108 108),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,(R Z4774 u106 106),Z1041,Z1041⟩,⟨(R (R Z1759 u102 102) u106 106),Z5475,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u121 Z2541 121),Z5826,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3753,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,(R Z4864 u106 106),Z1197,Z1197⟩,⟨(R (R Z1919 u69 69) u102 102),Z5568,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R Z2770 u125 125),(R (R Z6825 u68 68) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z578,(R Z4214 u106 106),Z578,Z578⟩,⟨Z1369,(R Z5269 u106 106),Z1369,Z1369⟩,⟨(R u57 Z2099 57),(R Z5655 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2952 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4513 u102 102) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1559,(R Z5375 u106 106),Z1559,Z1559⟩,⟨(R u46 Z2300 46),(R Z5739 u102 102),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u126 Z3303 126),(R (R Z7693 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3568,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1074 u69 69),Z4806,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1794,Z5495,Z1794,Z1794⟩,⟨Z2596,Z5858,Z2596,Z2596⟩⟩,⟨⟨Z443,Z3806,Z443,Z443⟩,⟨Z1222,Z4886,Z1222,Z1222⟩,⟨(R u7 Z1984 7),Z5593,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,(R (R Z6865 u68 68) u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u78 Z679 78),(R Z4275 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1423,Z5290,Z1423,Z1423⟩,⟨(R u46 Z2154 46),Z5673,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3032 57),(R Z7413 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z882,(R Z4546 u102 102),Z882,Z882⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5395,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5761 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3351,(R Z7753 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3616,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R Z4827 u102 102),Z1118,Z1118⟩,⟨Z1823,Z5524,Z1823,Z1823⟩,⟨(R Z2661 u116 116),(R Z6622 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z497,Z3858,Z497,Z497⟩,⟨(R u121 Z1268 121),Z5203,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2021 71),(R Z5612 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2866 127),(R Z6996 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4338,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1447,(R Z5329 u102 102),Z1447,Z1447⟩,⟨(R Z2236 u108 108),Z5696,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7548 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u84 Z906 84),(R Z4579 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1657,Z5435,Z1657,Z1657⟩,⟨Z2438,(R Z5780 u106 106),Z2438,Z2438⟩,⟨Z3390,(R Z7810 u116 116),Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34802 ok34802)
