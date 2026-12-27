import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s10076 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1728659) (lf 7516815432) (lf 1204357)) (node (lf 1220629) (lf 66528037642281) (lf 855758702970912776) (lf 1220629)) (node (lf 1035927981531652230) (lf 3424613) (lf 7674737329858134196246) (lf 1035927981531652230)) (node (lf 105015911211163) (lf 837769590141796392) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 13221666949) (lf 135804250415255) (lf 1117010363386036310) (lf 13221666949)) (node (lf 2214780937) (lf 8523800663) (lf 7969687071156861091852) (lf 2214780937)) (node (lf 3288719399) (lf 7516553227) (lf 114356189265952) (lf 3288719399)) (node (lf 12953567408) (lf 126450683117608) (lf 12953567408) (lf 12953567408))) (node (node (lf 1400971) (lf 1826911) (lf 7305577260705321746440) (lf 1400971)) (node (lf 8043492070650799079562) (lf 1040449) (lf 81370840039444) (lf 8043492070650799079562)) (node (lf 12282388627) (lf 7517011979) (lf 12282388627) (lf 12282388627)) (node (lf 48933703852103) (lf 8456306732) (lf 48933703852103) (lf 48933703852103))) (node (node (lf 7600842271574581133446) (lf 9076870067985174806694) (lf 738665108095631368) (lf 7600842271574581133446)) (node (lf 14966579351) (lf 3178801) (lf 972859988789952534) (lf 14966579351)) (node (lf 9076653869361651925158) (lf 9150548916650155622428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1495239061920104460) (lf 136347495825460) (lf 1495239061920104460) (lf 1495239061920104460)))) (node (node (node (lf 1597579) (lf 14497235140) (lf 7517012040) (lf 1597579)) (node (lf 85771907383428) (lf 1663147) (lf 882780300735184904) (lf 85771907383428)) (node (lf 26940786647049) (lf 3359091) (lf 936831192845123606) (lf 26940786647049)) (node (lf 102816283967642) (lf 1116992771199516712) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 1368199) (lf 5973401673) (lf 1117012562812010586) (lf 1368199)) (node (lf 5972877321) (lf 16712130743) (lf 738667311682322444) (lf 5972877321)) (node (lf 12819243183) (lf 8456142859) (lf 7305703376888051138596) (lf 12819243183)) (node (lf 14161600707) (lf 126451354222632) (lf 14161600707) (lf 14161600707))) (node (node (lf 79174300680324) (lf 14967038111) (lf 666607518621007880) (lf 79174300680324)) (node (lf 18143888236557) (lf 3195149) (lf 7674737328758622568468) (lf 18143888236557)) (node (lf 1387139475112869908) (lf 126452293746699) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48933166964745) (lf 136347495825452) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 9731940489) (lf 57731273498665) (lf 936823494652723208) (lf 9731940489)) (node (lf 11476983971) (lf 3424565) (lf 6789140491931134230550) (lf 11476983971)) (node (lf 31339772813353) (lf 1116978477951549468) (lf 31339772813353) (lf 31339772813353)) (node (lf 14027448519) (lf 963870383332311094) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 7158066364012550996100) (lf 14497120404) (lf 8456634440) (lf 7158066364012550996100)) (node (lf 819742003734659206) (lf 974899) (lf 891787499989942280) (lf 819742003734659206)) (node (lf 10994466657705893576714) (lf 3187075) (lf 90166933094432) (lf 10994466657705893576714)) (node (lf 106115691405495) (lf 7516782632) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 79174032212100) (lf 16711885015) (lf 8456634468) (lf 79174032212100)) (node (lf 3825377289) (lf 13872496543862660726840) (lf 7969669061156398088212) (lf 3825377289)) (node (lf 1450033) (lf 9329049672) (lf 7305703377987562766374) (lf 1450033)) (node (lf 13222035588) (lf 136347898544168) (lf 13222035588) (lf 13222035588))) (node (node (lf 1187975) (lf 1818832) (lf 6493929528659879837704) (lf 1187975)) (node (lf 10537353364) (lf 3178785) (lf 936830093333495828) (lf 10537353364)) (node (lf 93696104730989123407855638) (lf 85768618180636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 57729259970569) (lf 1116992771199516724) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 14026940553) (lf 57731273269289) (lf 7305649318299359805448) (lf 14026940553)) (node (lf 55528894341157) (lf 3359031) (lf 7969741119849947774998) (lf 55528894341157)) (node (lf 8120639541) (lf 8456077352) (lf 8120639541) (lf 8120639541)) (node (lf 16040845519) (lf 1116994970223247418) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 13221568645) (lf 103367511432038939215151126) (lf 8456634444) (lf 13221568645)) (node (lf 2214780949) (lf 2023603) (lf 972852293282758664) (lf 2214780949)) (node (lf 26941055082509) (lf 100059182333963) (lf 999906875724562464) (lf 26941055082509)) (node (lf 860289795624386718) (lf 117655261069352) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 352267) (lf 122610245001371) (lf 136347898544240) (lf 352267)) (node (lf 1269787) (lf 16711876792) (lf 882786895388737556) (lf 1269787)) (node (lf 3691421747) (lf 7516815371) (lf 972886378143219782) (lf 3691421747)) (node (lf 1035945575865442438) (lf 963870381587218476) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 1695879) (lf 1603338648727339044) (lf 7674521149379438624776) (lf 1695879)) (node (lf 2214846491) (lf 3440941) (lf 828744798566613014) (lf 2214846491)) (node (lf 105015777091751) (lf 85770363043868) (lf 105015777091751) (lf 105015777091751)) (node (lf 57730333745161) (lf 117655261069364) (lf 57730333745161) (lf 57730333745161))) (node (node (lf 14161191059) (lf 66527500738633) (lf 7969741112153366380552) (lf 14161191059)) (node (lf 1351812) (lf 3539277) (lf 7674728322658879438870) (lf 1351812)) (node (lf 16644513974) (lf 126450682724392) (lf 16644513974) (lf 16644513974)) (node (lf 6107619411) (lf 981890280339488832) (lf 6107619411) (lf 6107619411))))) (node (node (node (node (lf 1335429) (lf 14430134467) (lf 117655261069384) (lf 1335429)) (node (lf 3557007381) (lf 62129453998121) (lf 7305793433487435923464) (lf 3557007381)) (node (lf 26940786663461) (lf 3457381) (lf 7969885235038023893014) (lf 26940786663461)) (node (lf 104466155454634) (lf 100062269456424) (lf 104466155454634) (lf 104466155454634))) (node (node (lf 319495) (lf 122609976631447) (lf 1117010363788755030) (lf 319495)) (node (lf 3825475607) (lf 7986667575) (lf 972854491231813644) (lf 3825475607)) (node (lf 4228243495) (lf 136347495268363) (lf 122052770775072) (lf 4228243495)) (node (lf 12953518256) (lf 7517012008) (lf 12953518256) (lf 12953518256))) (node (node (lf 1663115) (lf 69825364451415) (lf 7674512142180183867400) (lf 1663115)) (node (lf 8043618172539877081226) (lf 991345) (lf 6789140490831622602772) (lf 8043618172539877081226)) (node (lf 12550824099) (lf 136347495727115) (lf 12550824099) (lf 12550824099)) (node (lf 57729796874311) (lf 117654455762988) (lf 57729796874311) (lf 57729796874311))) (node (node (lf 3288473613) (lf 62129454243941) (lf 828737101985218568) (lf 3288473613)) (node (lf 14966841503) (lf 3211569) (lf 82470351667222) (lf 14966841503)) (node (lf 9076653869361651826838) (lf 85770363502620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1495237412451287052) (lf 8456634420) (lf 1495237412451287052) (lf 1495237412451287052)))) (node (node (node (lf 1335443) (lf 14497235092) (lf 136347495727176) (lf 1335443)) (node (lf 1237015) (lf 130857051963562) (lf 7674737322161552801800) (lf 1237015)) (node (lf 89464347826474012186542088) (lf 3408249) (lf 972862187813208090) (lf 89464347826474012186542088)) (node (lf 1564735) (lf 102262098051112) (lf 1564735) (lf 1564735))) (node (node (lf 1630343) (lf 8120901719) (lf 126451354222692) (lf 1630343)) (node (lf 2214764553) (lf 16577781943) (lf 675621310113693716) (lf 2214764553)) (node (lf 11745452199) (lf 105558217064459) (lf 7969786163542802956324) (lf 11745452199)) (node (lf 15235342531) (lf 1117019159478976552) (lf 15235342531) (lf 15235342531))) (node (node (lf 85771571798154) (lf 1004422578034032798) (lf 675614713043927048) (lf 85771571798154)) (node (lf 15944730714125) (lf 3162383) (lf 7969885233938512265236) (lf 15944730714125)) (node (lf 11363446580124630417428) (lf 85764860084252) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 57729259986953) (lf 8456634412) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 11879456909) (lf 66528037642343) (lf 972852292208558088) (lf 11879456909)) (node (lf 29140078370853) (lf 3473717) (lf 7969732112650693017622) (lf 29140078370853)) (node (lf 3825655861) (lf 100059182366760) (lf 3825655861) (lf 3825655861)) (node (lf 14966989007) (lf 100064014663734) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 2483134469) (lf 1761367) (lf 136347898544200) (lf 2483134469)) (node (lf 963857191810515078) (lf 811059) (lf 909801898499457032) (lf 963857191810515078)) (node (lf 12550791339) (lf 3219847) (lf 104460584468512) (lf 12550791339)) (node (lf 106115691405487) (lf 136347495497768) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 9195012228) (lf 2040025) (lf 136347898544228) (lf 9195012228)) (node (lf 5972860937) (lf 16712122584) (lf 675621314945531924) (lf 5972860937)) (node (lf 62125695672361) (lf 136347495497739) (lf 7969786164642314584102) (lf 62125695672361)) (node (lf 56630687899719) (lf 100059182432300) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1302673) (lf 1769680) (lf 6789077433839769534472) (lf 1302673)) (node (lf 10537353356) (lf 3457321) (lf 972858890352525332) (lf 10537353356)) (node (lf 93696104703966975552176150) (lf 1116978477548240924) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 57730333810761) (lf 7516782644) (lf 57730333810761) (lf 57730333810761))) (node (node (lf 14027202705) (lf 66528037642341) (lf 7969732104954111623176) (lf 14027202705)) (node (lf 11074289796) (lf 3547567) (lf 7969759134248457289750) (lf 11074289796)) (node (lf 8120639529) (lf 100059182432296) (lf 8120639529) (lf 8120639529)) (node (lf 1712209) (lf 105560633049152) (lf 1712209) (lf 1712209)))) (node (node (node (lf 10000375941) (lf 103367511432038389123694614) (lf 136347898544204) (lf 10000375941)) (node (lf 1543675913) (lf 1728691) (lf 999873891047030792) (lf 1543675913)) (node (lf 1351104630041640972) (lf 117656804573224) (lf 107759119400992) (lf 1351104630041640972)) (node (lf 1581121) (lf 1117010363385823272) (lf 1581121) (lf 1581121))) (node (node (lf 614411) (lf 122060489244874) (lf 5534689829625983565832) (lf 614411)) (node (lf 87421711769747) (lf 8523604031) (lf 891794094777696276) (lf 87421711769747)) (node (lf 3959857203) (lf 136347495530507) (lf 999907975907491910) (lf 3959857203)) (node (lf 44535120453701) (lf 100062269456428) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 1433759) (lf 1603338648727093284) (lf 7969669054559328321544) (lf 1433759)) (node (lf 10671579287) (lf 3457325) (lf 882787994900365334) (lf 10671579287)) (node (lf 105015777091735) (lf 85768618278940) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698537163) (lf 117656200593460) (lf 14698537163) (lf 14698537163))) (node (node (lf 10403111059) (lf 66527500738601) (lf 747672311913824264) (lf 10403111059)) (node (lf 56628540153895) (lf 3359063) (lf 7969876227838769135638) (lf 56628540153895)) (node (lf 16644571321) (lf 7516618792) (lf 16644571321) (lf 16644571321)) (node (lf 1761491) (lf 1116998268758130752) (lf 1761491) (lf 1761491))))) (node (node (node (node (lf 1597573) (lf 14698569923) (lf 117656200593480) (lf 1597573)) (node (lf 10537312403) (lf 66527500509225) (lf 7674728314962298044424) (lf 10537312403)) (node (lf 22542605918217) (lf 3539301) (lf 891795196571336726) (lf 22542605918217)) (node (lf 104466155454618) (lf 1035927976698888232) (lf 104466155454618) (lf 104466155454618))) (node (node (lf 1122439) (lf 9076798002144061571222) (lf 1117012562409291866) (lf 1122439)) (node (lf 5972959255) (lf 16712130791) (lf 6789140486433576091660) (lf 5972959255)) (node (lf 11879702699) (lf 8456077323) (lf 7305658340891777351716) (lf 11879702699)) (node (lf 13356277955) (lf 136347495727144) (lf 13356277955) (lf 13356277955))) (node (node (lf 42334217805837) (lf 14967070935) (lf 7969660047360073564168) (lf 42334217805837)) (node (lf 1286173) (lf 991297) (lf 7969732111551181389844) (lf 1286173)) (node (lf 12550824083) (lf 8456536075) (lf 12550824083) (lf 12550824083)) (node (lf 44535120453641) (lf 136347495727148) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 3288604689) (lf 66527500755045) (lf 882780298318970888) (lf 3288604689)) (node (lf 10625612834976808796176) (lf 3375413) (lf 6125057705276382412822) (lf 10625612834976808796176)) (node (lf 9076653868811560468630) (lf 1116978477548830748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5436465223) (lf 136347898544180) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 1597587) (lf 118761350267028) (lf 8456536136) (lf 1597587)) (node (lf 5838921751) (lf 16040911055) (lf 7969885227341442498568) (lf 5838921751)) (node (lf 89464347826477860678565896) (lf 3449251) (lf 828752495148040224) (lf 89464347826477860678565896)) (node (lf 69823350956087) (lf 105560632983592) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 4899282953) (lf 8120901705) (lf 1117019159478976612) (lf 4899282953)) (node (lf 3825475605) (lf 16577650871) (lf 6789077440436839301140) (lf 3825475605)) (node (lf 12819226795) (lf 9060614216) (lf 828752498369429540) (lf 12819226795)) (node (lf 1613893) (lf 136347495825448) (lf 1613893) (lf 1613893))) (node (node (lf 85771370446980) (lf 14967054545) (lf 6051207670890045292552) (lf 85771370446980)) (node (lf 18143888187405) (lf 3440925) (lf 8191246162823429537812) (lf 18143888187405)) (node (lf 1387139475112755220) (lf 85765396955164) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 57729796874309) (lf 136347898544172) (lf 57729796874309) (lf 57729796874309))) (node (node (lf 14026940557) (lf 62129454243881) (lf 74773770272776) (lf 14026940557)) (node (lf 55528357437477) (lf 3506485) (lf 738672809240461334) (lf 55528357437477)) (node (lf 3825655849) (lf 126450682658856) (lf 3825655849) (lf 3825655849)) (node (lf 14966972619) (lf 1116992771199991862) (lf 14966972619) (lf 14966972619)))) (node (node (node (lf 9463472261) (lf 48934106488855) (lf 8456536140) (lf 9463472261)) (node (lf 963870385950048390) (lf 1666396739890462770) (lf 7969930263337716285448) (lf 963870385950048390)) (node (lf 12550758563) (lf 3416479) (lf 891820483057057824) (lf 12550758563)) (node (lf 106115691405471) (lf 8456306728) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 9664798854) (lf 1794139) (lf 1117019159479058534) (lf 9664798854)) (node (lf 3825475593) (lf 16712122552) (lf 7969687075554907602964) (lf 3825475593)) (node (lf 91880723694654925561987088) (lf 9060728904) (lf 7969930297422576746566) (lf 91880723694654925561987088)) (node (lf 963883583311200390) (lf 136347495333932) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 1433745) (lf 6913040483) (lf 7231799291609604079624) (lf 1433745)) (node (lf 86321998758028) (lf 3522857) (lf 999880488116797460) (lf 86321998758028)) (node (lf 105015777091763) (lf 85765396987932) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933703852041) (lf 136347495530548) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 10134659219) (lf 62129454227529) (lf 738665112659066888) (lf 10134659219)) (node (lf 1351842) (lf 3440973) (lf 7969786155846221561878) (lf 1351842)) (node (lf 136902151184567) (lf 105557411659816) (lf 136902151184567) (lf 136902151184567)) (node (lf 62127843418185) (lf 105561572573248) (lf 62127843418185) (lf 62127843418185)))) (node (node (node (lf 13221601413) (lf 119311441748119) (lf 1035945569556414550) (lf 13221601413)) (node (lf 3825393685) (lf 135255098540210) (lf 7969660049559096819724) (lf 3825393685)) (node (lf 1351106279510409228) (lf 9329049640) (lf 936857579513495584) (lf 1351106279510409228)) (node (lf 106115691389105) (lf 117656200593448) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 1155211) (lf 122060489244826) (lf 666607513789169672) (lf 1155211)) (node (lf 102815008792731) (lf 1040505) (lf 936830091722489876) (lf 102815008792731)) (node (lf 3959873587) (lf 117656804786262) (lf 972891875701358672) (lf 3959873587)) (node (lf 57729259987013) (lf 102263037575212) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 1695903) (lf 56631493189671) (lf 675614717875765256) (lf 1695903)) (node (lf 14966579355) (lf 3506477) (lf 891795194289324054) (lf 14966579355)) (node (lf 101717107859607) (lf 9150404801462079504412) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698504387) (lf 136347495727156) (lf 14698504387) (lf 14698504387))) (node (node (lf 14161207443) (lf 57731139051561) (lf 7305703361494888349704) (lf 14161207443)) (node (lf 819750800901554310) (lf 3514795) (lf 8191237156723686408214) (lf 819750800901554310)) (node (lf 34638576050203) (lf 136347495333928) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794259) (lf 105561572900928) (lf 1794259) (lf 1794259))))) (node (node (node (node (lf 1597575) (lf 14564237461) (lf 119854284357704) (lf 1597575)) (node (lf 10537312389) (lf 1859755) (lf 8191237149027105013768) (lf 10537312389)) (node (lf 26940786663433) (lf 3482023) (lf 7969930271034297679894) (lf 26940786663433)) (node (lf 104466155389082) (lf 100063074762792) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 1237127) (lf 1777753) (lf 119855224062042) (lf 1237127)) (node (lf 3825393673) (lf 16712130775) (lf 7010501415318493364236) (lf 3825393673)) (node (lf 11879702695) (lf 7516618763) (lf 7969741127546529169444) (lf 11879702695)) (node (lf 13624713411) (lf 8456536104) (lf 13624713411) (lf 13624713411))) (node (node (lf 80999653353768227677749252) (lf 14967070927) (lf 8191020976244990836744) (lf 80999653353768227677749252)) (node (lf 18143888236565) (lf 925761) (lf 855765300040679444) (lf 18143888236565)) (node (lf 1387139475112869924) (lf 126451354222603) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 57730333745223) (lf 8456536108) (lf 57730333745223) (lf 57730333745223))) (node (node (lf 5436088337) (lf 57731273498697) (lf 891787497707929608) (lf 5436088337)) (node (lf 2885984291) (lf 3391797) (lf 6493992586751244533782) (lf 2885984291)) (node (lf 1515577) (lf 85770363600924) (lf 1515577) (lf 1515577)) (node (lf 14027448523) (lf 100063074910262) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 1597603) (lf 14094467220) (lf 136347495825480) (lf 1597603)) (node (lf 118209782210711) (lf 974947) (lf 8191246156226359771144) (lf 118209782210711)) (node (lf 1400875) (lf 3539321) (lf 972867685371379744) (lf 1400875)) (node (lf 69823216705591) (lf 6711476264) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 79174032212100) (lf 1777879) (lf 136347495825508) (lf 79174032212100)) (node (lf 5972959253) (lf 2039929) (lf 7674521155976508391444) (lf 5972959253)) (node (lf 12819226791) (lf 7516782603) (lf 999889284209819684) (lf 12819226791)) (node (lf 55530505183301) (lf 8456634408) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 81605370723245044590002182) (lf 1818840) (lf 6124994647185017716744) (lf 81605370723245044590002182)) (node (lf 1279038238836817932) (lf 3490077) (lf 891794097059708948) (lf 1279038238836817932)) (node (lf 1499191) (lf 819740897712603164) (lf 1499191) (lf 1499191)) (node (lf 44535120437257) (lf 100062269456436) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 11879456905) (lf 66527500754985) (lf 6789140484234552836104) (lf 11879456905)) (node (lf 55528894308389) (lf 3522869) (lf 6494001593950499291158) (lf 55528894308389)) (node (lf 3825639465) (lf 136347495268392) (lf 3825639465) (lf 3825639465)) (node (lf 14966972615) (lf 102262098165818) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 10000343173) (lf 52232641372183) (lf 136347495825484) (lf 10000343173)) (node (lf 963870386419851398) (lf 2023635) (lf 936823496263729160) (lf 963870386419851398)) (node (lf 26941055131685) (lf 3383707) (lf 936856480001851424) (lf 26941055131685)) (node (lf 106115691372703) (lf 136347495530536) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 106507) (lf 52232909840411) (lf 1117019159881777254) (lf 106507)) (node (lf 5972959241) (lf 136905708208312) (lf 828743699054985236) (lf 5972959241)) (node (lf 11879694480) (lf 6711509003) (lf 936857581124190278) (lf 11879694480)) (node (lf 1035945575395639430) (lf 8456142892) (lf 1035945575395639430) (lf 1035945575395639430))) (node (node (lf 1695889) (lf 1892579) (lf 7305586267904576503816) (lf 1695889)) (node (lf 10537304204) (lf 3162411) (lf 738672804677025814) (lf 10537304204)) (node (lf 101717107957911) (lf 85768618213404) (lf 101717107957911) (lf 101717107957911)) (node (lf 57729796874249) (lf 8456339508) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 10403094675) (lf 62129454227497) (lf 7305658325498614562824) (lf 10403094675)) (node (lf 11074289796) (lf 3490125) (lf 7305793441184017317910) (lf 11074289796)) (node (lf 12886417590) (lf 6711312424) (lf 12886417590) (lf 12886417590)) (node (lf 14027440272) (lf 9150566950839874437184) (lf 14027440272) (lf 14027440272)))) (node (node (node (lf 11074183301) (lf 135804653084887) (lf 1035945570495938646) (lf 11074183301)) (node (lf 5972877333) (lf 8121147447) (lf 7969669056758351577100) (lf 5972877333)) (node (lf 3288719403) (lf 5100634123) (lf 108858631045152) (lf 3288719403)) (node (lf 12953567416) (lf 119854284357672) (lf 12953567416) (lf 12953567416))) (node (node (lf 1269899) (lf 120410617757850) (lf 6789068426640514777096) (lf 1269899)) (node (lf 120409073885339) (lf 1040497) (lf 972858889278324756) (lf 120409073885339)) (node (lf 12550856883) (lf 1117010364392734806) (lf 12550856883) (lf 12550856883)) (node (lf 40136939708425) (lf 7516782636) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 1695919) (lf 1108016365720846534) (lf 693629116385280008) (lf 1695919)) (node (lf 12819095703) (lf 3522861) (lf 936831191234117654) (lf 12819095703)) (node (lf 7010591510958326464662) (lf 85769423749148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 981897982089117834) (lf 8456536116) (lf 981897982089117834) (lf 981897982089117834))) (node (node (lf 14161240211) (lf 66528037642313) (lf 7969786148149640167432) (lf 14161240211)) (node (lf 1035923583015338118) (lf 3391845) (lf 882787997316579350) (lf 1035923583015338118)) (node (lf 105015911276699) (lf 8456142888) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728707) (lf 1116998269160849472) (lf 1728707) (lf 1728707))))))
set_option maxRecDepth 524288 in
private def p10076 : Prog := (q (q (ReplayFast.packedGroup 6 0x7560e8803b006e08cc0ec8207042e07d40d781e105ea0bcc0ea421785860cca103c27504e60cca0eac25b01e207520ecc2c30685074619b8339063e00dc01c80f102360b6417081d1052609540a383110586059c2a3833a83a300e401b80f102360b6417982e103a20964131827306220cec15282b502ce051c09c82c7065612dc18c41d585860c8a0b0c13f02c1074607782fa8393072419341cd852e0aca0e4c2bf0651071e036804a8197071c065850a80b309d402c41c180b2102c140838e80b30a0c13f83a480a307f411e402b895a041c0e04027804e00ac1aa80ef06ad00ae07580ed06b5009e1a5835101e20d32007c051004e009402c800f0a4a1162007c02b00b2009c0e2800e80b3072402c81cd013600940288468839b026402c41c980b2026401581c509b1071e06680c7094100ae02c81c7010212ec01541c780b202ac01541c1820a14a20dfc1bf08ad00ae012802b004e115c02c81bf8132119a0dec297041501660df81c70056009402c84830922009401581cd00a2122a02cc1c1038e06fc02c8233045e07440de8217067e09fc0e441d1837e009c012845d0382016410b8233045e0cfc16181c8837b009c0128455037a11720dfc1d503a206fc015802709c9075601581c7037e009c22141bf839606fc0e381d5037e071c0e580a10a35075601384fe838f070402c8027038e081c0ea81cb0966028426041d5804a081c013843b0892085c1178233067e0a1418d41c9845e0cf20e3c02b004a01440e384410991071e10381c180b209041274059838e01640e481c083a703c40a6854304b5072602881c90396071429e41c1838e0164015805103a901660e3802b004a01440e98491005600940e98499005600940e981c1092d014602c805103ed071e0e3802b004a0764223824d091e126c0de8207090d111e0e381d9088e121426681bb004a081c24444cd838e07642238485004a125a242c025038606f41038484888f07640e3802b004a122c22381cd040e120a223c1d9004a00ac24841d983b206fc0e881cf0056111c126853a888f00ac0138501014214720ecc1c7040e00ac01381d9038a110e26e84f683b3076427c80a10a2d076612684fd014214620eac1d903aa075c29c41d98a6a076429b41c7838e00ac22184c900560094220c44103ae133a221c1c7004a00ac22084cd099e076412684ca838f071c0e281cb0392134c268824d09a9071e0128447004a110c0e3844888870094222824d0a62110a28ac2eb05a2042a26ec0a10a2912ee015802709ba026c25d45318056009422481c3088114960158027004a11740e1845689cb1414050851e89b300ac012846d0386119a25bc2a902ea0ad2257c21509c912b629281090a6111fe081810508fd114e27584730142143a146c43f014610ea0ffc09908a502c605880b5014202ac25640b1816212dc05384aa8163026c05884d88067116404c84428033028405584ae801f072c2844009803200ca003c005000e002400781ff0419097e146825704bd005e00b80328093034c068801b0091152600e804c8a8f0a9415a454584b2150e14a82ea8a8304e40418148894704e40a44307845e0c1a17dc27704b10a9e15382b282a30a8c17d403d807a00fc069411982320542065c0cb094514fe09580e901fd13ee00d806b00910ffe16182bd08210fee1fe83ff057e0b041fd43ff88720b1c1ff43fd85860af416283fc84630a9c11882b2886307540e784fa825b010409680608693064409f81828243068c0908252868f095412c431783fa0822186c23306190c461a482bf068d0c360fe820a861307f4107430783f6082a079c00101e50c0e0d281b4860304dc02f81f685c708d412541ab835606a414e4163801602220afc00103bd04a60ca8060824304a407182e2822f07bc0da40f780da0122073c039022e039c07b411985e20b92031c01703bd011e09081030027018c0098119008d04460af829902c503de08f8110808f00dc023401f803e03da17ec01f01e50bce1868300809f0c4402742ef85e60bba16fc2f305bd0b5617982d485ef0bf417b42cf85fa0b3a14ac3070605049e18b8309052900a60148126862700ac29f404d807a0132024c03d009103f601480fc81ff00a407f410180520402048c0270121025e0138096806b009401a404b807a012a04ac0270129024e013809280ff00fc03f40c1807e03020dbc02b036d06e601581b8836b00ac0da4135854a0aca088c135022103e601380f885b70bac130c30705b500be0f78260802b0054012802e85c701cc0f58060859707ac125404f8596013a16bc01f01110b4e15e8430824f049c07e42d1860e0b4a0f3c179033d04d616b81e702690b2609d814681cb0b4407241ed83da092a023c047026a0b2418982e280d3066409481a2805f01a401740f980ea024207ac0f5000603e224ac053091b01540cc4033804a00ca018c01900610c561e682bf0791030e01f80c285cf0c5417342b7855205d415b42f1862e0bc217dc08d02a10ba618b82fa859b052416682e1861a0ba210cc08d0431074e0e98495038612320e9c1d3092e071c24540f78112002c07b41e786220b820e9c1d3038212420efc025005d069e02181a703bd00c601280710061077e0f381de8a7f07a40da42ff862a0bfa03fc07f018107fe0ff82010021) (q (ReplayFast.packedGroup 6 0x53414880810562089c16d82108263096c12c81ad051e050411582b080b708f405b837100b60c1416a82ef05920ef40c881a10262043401683c080b702dc02d40ed85a60af40ea823d016e03b4110830b0586071c18282ef028e0534148808105620c1c11541c7816e096c0d7841081db08f405b835900b60c1417780830299016e12d81af0781012e2a481c7009a012c184829e808302dc02082af02f20af41d3837f047a14b2020c2bd055e016c15e82af07be0fac1e38041044e05e4007828480b703b402d42d9808a12a2142c3df078e0d8c142808301d6130c02684a4841303c41b64185827e08240c2422d8602094a115c22b045904461568110853f0944129822f05b1016e0bc852c80830a7c02081588067016c01941258a7e0492029c02b08ee040c23e403380a600ca18cc51109da028423a4033826e068200cc019006504460888184862b120428980ab098d0b1e16383f486270b1c1608410851b094c127807303d607da10cc313062906ae10c81aa846f08dc2494219843202ac14641ff83fe1172149c0e305250c3e283843108b507fe28481cf09fd06ae224830f08b9044606d811081fb07fc0d583ac805300a407e81a084ef09dc23f8473020e14aa13bc53304ee149a189c2c3057a0f2a181c05d03d6068424681f6860307ac12742ff83de0c0a17dc07306010bde0f7825084730afc20d41ed847203740f640bb802a005c06b4097812a02ec04b42e782d61502101c095063e0804105407780ee080a170c2d904a10b6e129801d01ad07fe16181fe83f7016c0298136815b07ec11780ac80eb036c03a428586c60f1c0228414816f0af405b427983fa0a7205bc0b7050a09e41d3422d845a1012169c2c305a5076e12381db0475082606d816481930214008407580ea03220a0c22f0411032e117824e81830ffc16d400f807a003c127407f80fe03040658140854303dc129412182f2068a007c00f024101e600780788253003c0944283801e0a0a096c00f02590046007801081bf056c06f429380ba09420c3c289030d0a0618d82f684fb01d4049411d808a0472007c00f065a0afc19a4105820a13ba0dec1df046606f213bc10908f1070608a818881ab008406a405980b20b840e08409050a0e8a02cc059081e09f41d6405980b2070413b839284f70af4161841884e708f41bf80ed81da03bc1db424b86d20afc1b2424988420afc21140ad849202b2104c1fb04110866260831909c50506000820e80f7050403d412f83f604ba0d4c2a10431027e04f82fa834b06940d4820e840702240108316824304840cf4039840600e2112c2330571088607882ff05ce09cc12c421d875a07fe15e83ae83c30b0c0d5c2bf0761066612580bf0331064e0d581b48037034c00d80d080f301e40f040cb80ee030205bc39504f6103203dc1f30692064403d853f02c902461b2808307c101860498091043a08840c94025804a01bc03040b383560c4a058c0e1012502a605480b3016e12aa056c08f055a089204ec0b103fe02b421e809d0895032606580c882330a8c0468118829714540a542738526051a134c0bf03e5099615f8432809b006c026417381ba05ca097c307045e008410440fd825e03f20f4c1e90371077e11982b2800b00140ef40c9893a12d406484be84c7099413483a5075a098c1d5426d874a0df4078836e84d703ac07683dc84cb09b413283a304d60e82137c26f079e03ac1dd426f81de03b41d9426584ca09cc1d4426d84de09ec140842a84d309a4217826d085909a61348277086909f613e842e8247093c091825286430af41618366851b028425940a5814a10ea0d8c307049a038410582010125048e0f581a100e607da027c123009d0176029805d03ed00060068001036104ae0708096815b02b4058828c80e300c4129403580e200d2074c0e9025603f206dc07b01b5057e04b809500a6057a18fc0750129037e06f8096863702fc14d81848633026c187c09908d907fe058846303fe10fa020c2ef061e0ac201fc03f008206220b9c0e30309036e06d809282e30af40b840f382de0f42005c00b01e505c60b8817306fd0c4618884bf088a0284258431185f6116c05584e085f7026404d846a85b3014c16c40ff825e03fa00ec01d01ed064e0ab829c817702ec0684129832604a217cc403057e101217bc0bf047d0bd607880ef06dd0bce0d281b685c309e413d82730721086612181f904310b7e20882c107e50b6e20982bf081d0b6602b824a859b0b041638426847b03c411e83b6858b03c408d82b585b60532103c267068d05a6078820680fb01f404a4159827203ac0b440d5803a0352092c159030501ae092806b026d0a0e0c281870082050c0a28010821f017c02b81368173043c05c427f801a001404442418272020c0b582cd019d05a60b48146817302e40c3423d81de0dc210bc3d7057a0f52103c139028d080e2a1814c83eb059c15a41f3827e06440c241e383c60b0415e83f683c70fe4162842883c3080c00841d98366132a0eac2bd05860f8a0e8c03b03930afc16183e480770f8c15e83e08073098c1a3403783aa0d040e481d1006e00ec01c832101e2046c16e82f703c606bc1974181830206820eac1c903aa0be416f82bf03b107560e4803b006e07440f081f303aa094a0ecc03700720c941a280f10235) (ReplayFast.packedGroup 6 0xec204dc0ed0791025e07683cc812b03b421c409381da106a045c0ed07e1022607683e480fb03b41f6407581da0da2039c0ed073501b607683b480d303b41be406581da0d82031c0ed06b90186076824880bf07f4005405380be014a028c05100150176132842e80b703c40a640538226016a027c17900d1011e13e80930402083a020c1af006d002e020800b03c50106009800b8016000c0768424807b072c01b40238046018201bc0a902120b1c00180c08057050c0e0402781ea033a011c2bd01fd007e1838001825e00040a04019806e008a00bc0eb01a9002e15f800a8027077c02982248017002c07684288017000c16683f8800f02f408280d109f6034a001c2330005001600c81b880030004044400384a608b40fb8055009e084c15b8203002e001404d828d000604d4080802b00160b5c0de400584a6029412780dd04a600f40278213056e017405c82ca8007013c020801f009e084c15b8003000a0dcc0418135070a044400381d8800b0adc02782130026007c0018005011a12c4270809f019a005405b400580fa025403a85490419000e00982b9009e084c15b819b01020c7c00182fd004e02342758111026a0012013c2b9056e0dcc04081670206053417582950706044410381350709007e02782b700260d3c0468213037a0c7c00f802709d5004e0278013008308a408840058426001402082090741004e0278213056e025c03182b90246067427a80c5056e066c07a825309d60194036849f0026011c08f84f101d213ca032c12300c60ae407a84eb09c2067427a80650336093c11680e3025a039c279406381ea013c15b8063045a094c127804f04260adc02a807300da068405080d280c70234045810308a6143c031809901ea12c4262808d0205013e05a8021054e064a011c023009d001e0db82f3000d005e0048017042103be0fd8104816b0a9c07782b3054a02d2077c1cd04160a9c17c82b7057203cc016827102ce020408583b9027203ec0a580ef0785042e075814d05d60b44085810d01f604cc1f440f3854e0f6415f83da800b02340d98229000a140c18f84ca816b02d420f40d58266047205ac2bf0839026e06a81b480ef05540bc407189b6119404d84b880830dd41bb837902ea099c0d9804106e5016e01f80f2804302d41d78021057a0eb2010c233022a0e64010831d001e0adc0b381bd01020ebc02e837b070e04e41c5805b031e0462010c37b043a01c425b8387027204541cc82a3010205ac25182e500420e7c0fc812705e202340a9815105d2077c15283af07520aec12e821a804308740388081096e0e1c0b584a305ca0bc409c8115073205440c5823304fe0c5c03b83af0042063c141838a80e301c425b838680e308c40a7823304060844038809e822b08c410e4111872a042615f80a8820f06ac0ad8314817307f412981db051a02e203bc30d046601da082c1950341040e137837306d603c41c140ff84e60e9c1e380eb07bd03ce0948182819f018429640af808a047406782cf05b9025e18f8096811f05c404780af02d605b41be40b78406127a057c171011e029c0798388814b034c00d80f68143038c0cc408f82ce089202dc05b029101fe274846f0142143203dc235034d01ae21a82bf086d00ae01582768083053c0468040800b001417981b703d2003404a830e8083010400282f3036e07a4006809503fd0106282831f02be147c26780ab0921000e0018162804b01040124061815e09b2012c19102060d2408a813f01fe041403080a5052e07cc06d8113007e12dc144807b01ea098c019807f0476091c0d0806b004a023c0578318811f03d41a983a506de0df405b839680f7064413481a1026e01cc17040618692045409f810301fe04140c882ad00f605940478287053a0184111824e820b064409f811102c1010605380408207064408183490226068409b8073053d02be057826b05ea0ed2081c257055604fc13c40af874a09ac1e240a9818204141af831307e60f4c25b83e7027202bc08182e705ca0bc40a880a8820b0b7c1188105066201761198253049e0a340f5805d0596068409480bf00da034a082c4b70466094c127828d060502e60d0849503ed02be082835f077e104405783e707a6063c1f7818b08121004022816b0106090405c82c4820b104405783e7031e0fbc0c58105080e0a0405f8186820b102420880af07ce06341f983bf07a6062c11882f902d605a417282e90352089c0914103814e05ac1f340af896e0b7a054c23105f1029609f81250309014e0bb82a902f500ae082802b014a040c0298215089d02962388215089900ae0158109020e12ba04fc3110152029404f80af0895029605480a5087904160ea821509ce04142284193857e0e72059c19301660bda0eac0530a5106e625e84690136137a002c1b9036e015c002402f83e200ba0e3c321049506960d283ac81ff14fc07f818282df08e420b40a7814e07440b780a702e20eb405381e0834b05bc1f040b5875e0b041c640a7855207d2051c0a308c2029c26b40a3814602d422640d584fe0692043c08701aa083a0d6c073026d05860c8816080d301a40cf404181ea0102098c2cf019d03b607a83fd02e2010205bc0f105b1016e09c813b0701010613d82bd05a6075411e8041016e03b402d8221061604c418282ef028e))) (q (q (ReplayFast.packedGroup 5 0x1642978243003100460008060801f026c05480450149002607582b5002d000611880590462009c1188000800f008c0044001860e007c0428001028208bc05680cb04a602f400e80c101a5000618380070001002e09d814705d6098408d80450151001e00383fb004a05e4117800e800f0fec0058007004a0054015825700220a640a180290036094401782e2803709340f3817f00350046012801504ae002c003801100a600d412881ad024100d617181ed03e2043c0c0828a805700e412740118022006e00d80d301ee0942008c189050e00ac01f800b02e6034c068801b00920a8402b82e300f2087c14e400b801600fc01b400b814600ac01a829b028a002c021801b002100e611682e2806f028c02f8087014600d401580c901a100d603f80bf00150056002805d00d609541318023011e00540e4825500720052013c08f02f2009a00ac09b002a00ea019c1d1031e0afc09e821901fa02e408c8158806300c4006804e806307ec090400d804a03bc006808f000a05e407a8023098603e427480310146068c02a806f009100c6031808d00ca02f4065400d800a0094062808f02f203d401184c3009a0034252402d805a085c034806d007604cc057402d829a0bb400681308033022404b80930082074a00ac0f10a8a016a006c219008a02da004c0590a5900160408003000a01d418380d7002a034406d809c800b00141288081000600d40048059035500260028081060e037c040830701b6094401a8003001200cc023400980a2016403d8009005a02ac03980a10486148a004c49b046e117a002c081000600c4183819b049a001405880db025603840068047022e002401b80ab003201642484019815605740408059092e117c083847b00ce079406380d90032039201bc009006e1474290803d08d100de01b80d501ba11b201bc467019a147a002c081006209341838083041e0a5c14d80b30122001404c8071019e00dc23340998156026422a803708ad02460408083041e0c1c14d82970166000c018824d002a035c048809f00ba026406184ff0a1200dc282409f80ba030c290851b006e147a041c00901020c1c17f8031049a00140d580cd01ba06fa018c21104a6093c01881b1013d01d604882bf0112020c03a4037837600da06ec1c3006d03560e28036819f073c01b40cd83ae00da016c02d006d030e13a8036818308d4061400b847e002a05fc1dd001502f6122800a814702fc005407f840a002a02ac0a300fd014e02a805280bb03b402e402781da009a05cc0ed034901ae076806a816f03b40b7409181da024205ac0ed084102a60768416814b03b41b240a181da) (ReplayFast.packedGroup 2 0x260e88005000e023c10c80fd038e002405b4007802a095c008805f011e00c407a802305560a7405d800700b2055c18c4011802200040bc819f03460a4c08782fb05c60942008c01103f6065c0d04011802a0aac00c801103de097a008c0a70022001400b40198002029c008800505c6005e02e80f50046)) (q (ReplayFast.packedGroup 1 0x24008805f000a000405382ab053a026c01d808b000e008402580a501d603d4007802d001612940be8077094d00060048001012a02d4045803300f9) (ReplayFast.packedGroup 0 0x2000c009400187f60044006801504ae))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10076 : (runProg 5 (evenMask 217) (s10076,get4 s10076 0) p10076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h90 h94 h100 h106 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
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
  have u110 := (R u126 (R u112 (R u106 Z2386 106) 112) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have good : Claims4 f s10076 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u106 Z2119 106) 121),(R (R (R Z5660 u100 100) u102 102) u120 120),(R u65 Z21 65)⟩,⟨Z440,Z2684,(R Z6854 u116 116),Z440⟩,⟨(R Z968 u84 84),Z3778,Z7273,(R Z968 u84 84)⟩,⟨Z1487,(R Z5088 u84 84),Z1487,Z1487⟩⟩,⟨⟨(R u65 Z70 65),Z2225,(R Z5814 u120 120),(R u65 Z70 65)⟩,⟨(R u12 Z551 12),(R u57 Z3030 57),Z6928,(R u12 Z551 12)⟩,⟨(R u7 Z1135 7),(R (R Z4243 u86 86) u120 120),(R (R Z7481 u80 80) u116 116),(R u7 Z1135 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5178 u84 84) u114 114),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z2401,Z6741,(R u71 (R u65 Z232 65) 71)⟩,⟨Z647,(R u64 (R u62 Z3268 62) 64),(R (R Z7080 u80 80) u116 116),Z647⟩,⟨(R u121 Z1277 121),(R (R Z4683 u114 114) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1823,(R (R (R Z5257 u86 86) u100 100) u127 127),Z1823,Z1823⟩⟩,⟨⟨(R u71 Z333 71),Z2665,(R Z6779 u80 80),(R u71 Z333 71)⟩,⟨(R u71 Z749 71),Z3545,(R Z7198 u80 80),(R u71 Z749 71)⟩,⟨Z1389,Z5027,Z1389,Z1389⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5415 u90 90) u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u65 Z30 65)⟩,⟨(R (R Z487 u76 76) u90 90),(R u118 (R u117 Z2755 117) 118),(R Z6861 u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨Z982,Z3833,(R Z7285 u116 116),Z982⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5100 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u12 Z2251 12),(R Z5837 u127 127),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u12 Z555 12),(R u121 Z3048 121),(R Z6957 u116 116),(R u12 Z555 12)⟩,⟨(R u71 Z1163 71),(R (R Z4311 u90 90) u127 127),Z7515,(R u71 Z1163 71)⟩,⟨(R u65 Z1700 65),(R (R Z5184 u84 84) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R u112 Z2434 112),(R Z6746 u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z654,Z3373,Z7153,Z654⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z4707 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z1827,(R (R Z5310 u86 86) u120 120),Z1827,Z1827⟩⟩,⟨⟨(R u71 Z361 71),Z2670,(R Z6788 u80 80),(R u71 Z361 71)⟩,⟨(R u65 Z849 65),Z3566,Z7205,(R u65 Z849 65)⟩,⟨Z1396,(R Z5056 u127 127),Z1396,Z1396⟩,⟨(R u71 Z2010 71),(R Z5478 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R Z5706 u100 100) u120 120) u127 127),(R u65 Z34 65)⟩,⟨(R Z540 u76 76),(R u57 Z2941 57),(R Z6867 u116 116),(R Z540 u76 76)⟩,⟨(R Z1046 u53 53),Z3866,(R (R Z7409 u80 80) u116 116),(R Z1046 u53 53)⟩,⟨Z1580,(R (R (R Z5135 u84 84) u100 100) u120 120),Z1580,Z1580⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u112 Z2274 112),(R (R (R Z5861 u114 114) u120 120) u127 127),(R (R Z189 u76 76) u100 100)⟩,⟨(R u12 Z560 12),(R Z3095 u58 58),Z7049,(R u12 Z560 12)⟩,⟨Z1182,(R (R Z4504 u100 100) u120 120),Z7581,Z1182⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5192 u84 84) u127 127),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩⟩,⟨⟨(R u71 Z319 71),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),Z6753,(R u71 Z319 71)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z3469,(R Z7165 u116 116),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1364,(R (R Z4915 u84 84) u114 114),Z1364,Z1364⟩,⟨Z1834,(R Z5325 u90 90),Z1834,Z1834⟩⟩,⟨⟨(R u71 Z367 71),Z2676,Z6799,(R u71 Z367 71)⟩,⟨Z882,Z3572,Z7223,Z882⟩,⟨(R u12 Z1410 12),(R (R (R Z5072 u84 84) u86 86) u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u71 Z2023 71),(R Z5584 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2212,(R (R (R Z5751 u102 102) u120 120) u127 127),(R u65 Z65 65)⟩,⟨(R u12 Z547 12),(R u121 Z2957 121),(R Z6879 u116 116),(R u12 Z547 12)⟩,⟨Z1088,(R Z4131 u84 84),(R Z7465 u80 80),Z1088⟩,⟨(R Z1605 u127 127),(R (R Z5162 u84 84) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2336,(R (R Z5872 u120 120) u127 127),(R u7 (R u1 Z206 1) 7)⟩,⟨Z599,(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7074 u80 80),Z599⟩,⟨(R u57 Z1239 57),(R (R Z4543 u102 102) u120 120),(R Z7828 u116 116),(R u57 Z1239 57)⟩,⟨(R Z1816 u100 100),(R Z5213 u86 86),(R Z1816 u100 100),(R Z1816 u100 100)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z2582 u54 54) u58 58),Z6759,(R u71 Z329 71)⟩,⟨(R u7 Z707 7),Z3530,(R Z7192 u80 80),(R u7 Z707 7)⟩,⟨Z1372,(R (R Z4936 u86 86) u127 127),Z1372,Z1372⟩,⟨Z1838,(R (R Z5387 u90 90) u120 120),Z1838,Z1838⟩⟩,⟨⟨(R u65 Z422 65),Z2680,Z6814,(R u65 Z422 65)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),Z3679,Z7267,(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R Z5631 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2123 121),(R (R Z5677 u100 100) u120 120),(R u65 Z22 65)⟩,⟨(R u12 Z452 12),Z2685,Z6856,(R u12 Z452 12)⟩,⟨Z971,Z3780,Z7274,Z971⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5096 u84 84) u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z2228,(R Z5816 u127 127),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u12 Z552 12),(R u57 Z3034 57),(R Z6942 u80 80),(R u12 Z552 12)⟩,⟨(R u7 Z1146 7),(R Z4247 u86 86),(R (R Z7486 u80 80) u116 116),(R u7 Z1146 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z5180 u84 84) u114 114) u120 120),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z2413,Z6743,(R u71 (R u65 Z233 65) 71)⟩,⟨Z651,(R u64 (R u62 Z3275 62) 64),Z7085,Z651⟩,⟨(R u121 Z1279 121),(R Z4687 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1824,(R (R Z5279 u86 86) u114 114),Z1824,Z1824⟩⟩,⟨⟨(R u7 Z337 7),Z2667,(R Z6783 u80 80),(R u7 Z337 7)⟩,⟨(R u71 Z751 71),Z3546,(R (R Z7200 u80 80) u116 116),(R u71 Z751 71)⟩,⟨Z1392,(R (R Z5046 u114 114) u127 127),Z1392,Z1392⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5416 u90 90) u120 120) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z5696 u100 100) u114 114),(R u65 Z31 65)⟩,⟨Z493,(R (R u117 Z2771 117) u125 125),Z6864,Z493⟩,⟨Z994,Z3859,(R Z7303 u80 80),Z994⟩,⟨Z1553,(R (R Z5112 u84 84) u120 120),Z1553,Z1553⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u12 Z2252 12),(R (R Z5854 u114 114) u120 120),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u12 Z557 12),(R u121 Z3059 121),(R Z7038 u80 80),(R u12 Z557 12)⟩,⟨(R u71 Z1167 71),(R Z4427 u102 102),Z7518,(R u71 Z1167 71)⟩,⟨(R u65 Z1701 65),(R Z5185 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z2453 u127 127),(R Z6749 u80 80),(R (R Z297 u86 86) u102 102)⟩,⟨Z657,Z3382,Z7154,Z657⟩,⟨(R Z1312 u58 58),(R (R Z4904 u84 84) u86 86),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z1828,(R (R (R Z5311 u86 86) u120 120) u127 127),Z1828,Z1828⟩⟩,⟨⟨(R u71 Z363 71),Z2671,(R Z6789 u80 80),(R u71 Z363 71)⟩,⟨Z875,Z3568,Z7211,Z875⟩,⟨(R u12 Z1397 12),(R (R Z5058 u84 84) u86 86),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u71 Z2012 71),(R (R Z5498 u114 114) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2189,(R (R Z5707 u100 100) u127 127),(R u1 Z41 1)⟩,⟨(R Z541 u76 76),(R u57 Z2946 57),(R Z6872 u116 116),(R Z541 u76 76)⟩,⟨(R u117 Z1064 117),Z3868,(R (R Z7459 u80 80) u116 116),(R u117 Z1064 117)⟩,⟨Z1581,(R (R Z5136 u84 84) u100 100),Z1581,Z1581⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u112 (R u106 Z2280 106) 112),(R (R Z5862 u114 114) u127 127),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u12 Z561 12),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7051 u116 116),(R u12 Z561 12)⟩,⟨Z1195,(R Z4507 u100 100),Z7584,Z1195⟩,⟨Z1773,(R (R Z5193 u86 86) u90 90),Z1773,Z1773⟩⟩,⟨⟨(R u71 Z320 71),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),Z6754,(R u71 Z320 71)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z3512,(R Z7168 u116 116),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1365,(R Z4919 u84 84),Z1365,Z1365⟩,⟨Z1835,(R (R (R Z5360 u90 90) u100 100) u120 120),Z1835,Z1835⟩⟩,⟨⟨(R u71 Z370 71),Z2677,Z6802,(R u71 Z370 71)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z3620,Z7234,(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u12 Z1414 12),(R (R Z5073 u84 84) u90 90),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2030,(R (R Z5595 u100 100) u120 120),Z2030,Z2030⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2215,(R (R Z5752 u102 102) u127 127),(R u65 Z66 65)⟩,⟨(R u12 Z548 12),(R u121 Z2963 121),(R Z6881 u116 116),(R u12 Z548 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4154 u84 84),(R (R Z7466 u80 80) u116 116),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1606,(R Z5163 u84 84),Z1606,Z1606⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z2342 u110 110) u125 125),Z6731,(R u7 (R u1 Z207 1) 7)⟩,⟨Z626,(R u64 Z3221 64),(R Z7075 u80 80),Z626⟩,⟨(R u57 Z1242 57),(R Z4547 u102 102),(R Z7830 u116 116),(R u57 Z1242 57)⟩,⟨Z1819,(R (R Z5216 u86 86) u114 114),Z1819,Z1819⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z2586 u54 54) u58 58),Z6760,(R u71 Z330 71)⟩,⟨(R u71 Z742 71),Z3531,(R Z7194 u80 80),(R u71 Z742 71)⟩,⟨Z1373,(R (R Z4946 u90 90) u114 114),Z1373,Z1373⟩,⟨(R u117 Z1911 117),(R (R Z5389 u90 90) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩⟩,⟨⟨(R u65 Z424 65),Z2681,(R Z6816 u116 116),(R u65 Z424 65)⟩,⟨Z926,Z3716,Z7268,Z926⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5085 u84 84) u90 90) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5650 u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2126 121),(R (R Z5679 u100 100) u127 127),(R u65 Z23 65)⟩,⟨(R u106 Z473 106),Z2686,Z6858,(R u106 Z473 106)⟩,⟨Z973,Z3783,(R Z7276 u116 116),Z973⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5097 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2238,(R Z5835 u120 120),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u12 Z553 12),(R u121 Z3046 121),Z6949,(R u12 Z553 12)⟩,⟨(R u71 Z1158 71),(R (R Z4251 u86 86) u127 127),Z7494,(R u71 Z1158 71)⟩,⟨(R u65 Z1689 65),(R (R Z5181 u84 84) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨Z267,(R u112 Z2428 112),Z6744,Z267⟩,⟨Z652,(R u64 (R u62 Z3277 62) 64),Z7091,Z652⟩,⟨(R u121 Z1280 121),(R (R Z4691 u114 114) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1825,(R (R Z5301 u86 86) u114 114),Z1825,Z1825⟩⟩,⟨⟨(R u7 Z342 7),Z2668,(R Z6785 u80 80),(R u7 Z342 7)⟩,⟨(R Z782 u48 48),Z3563,Z7202,(R Z782 u48 48)⟩,⟨Z1393,(R Z5054 u120 120),Z1393,Z1393⟩,⟨(R u7 Z1984 7),(R (R Z5417 u90 90) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u106 Z2186 106) u122 122),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u65 Z32 65)⟩,⟨(R u12 Z503 12),(R u117 Z2863 117),Z6865,(R u12 Z503 12)⟩,⟨Z996,Z3861,(R Z7401 u80 80),Z996⟩,⟨Z1560,(R (R Z5124 u84 84) u120 120),Z1560,Z1560⟩⟩,⟨⟨(R u12 Z161 12),(R u12 Z2262 12),(R Z5855 u114 114),(R u12 Z161 12)⟩,⟨(R u12 Z558 12),(R u121 Z3060 121),Z7043,(R u12 Z558 12)⟩,⟨(R u71 Z1169 71),(R (R Z4502 u100 100) u120 120),(R Z7529 u116 116),(R u71 Z1169 71)⟩,⟨Z1712,(R (R Z5190 u84 84) u120 120),Z1712,Z1712⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R u112 Z2485 112),Z6750,(R (R Z298 u86 86) u102 102)⟩,⟨Z663,Z3454,Z7155,Z663⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z4905 u84 84) u90 90),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z1830,(R (R Z5312 u86 86) u127 127),Z1830,Z1830⟩⟩,⟨⟨(R u71 Z364 71),Z2673,(R (R Z6791 u80 80) u116 116),(R u71 Z364 71)⟩,⟨Z877,Z3569,(R Z7213 u116 116),Z877⟩,⟨(R u12 Z1402 12),(R (R Z5068 u84 84) u86 86),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u71 Z2018 71),(R Z5506 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2198,(R (R (R Z5742 u102 102) u114 114) u127 127),(R u65 Z62 65)⟩,⟨(R Z543 u76 76),(R (R (R u57 Z2948 57) u58 58) u61 61),Z6874,(R Z543 u76 76)⟩,⟨(R u117 Z1067 117),Z3875,(R Z7461 u80 80),(R u117 Z1067 117)⟩,⟨Z1582,(R (R (R Z5137 u84 84) u100 100) u127 127),Z1582,Z1582⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z2295,(R Z5866 u120 120),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u12 Z563 12),(R (R (R Z3119 u116 116) u122 122) u128 128),Z7064,(R u12 Z563 12)⟩,⟨Z1203,(R (R Z4510 u100 100) u127 127),Z7823,Z1203⟩,⟨(R Z1813 u100 100),(R (R Z5206 u86 86) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z2509 57),Z6756,(R u71 Z321 71)⟩,⟨(R (R Z703 u94 94) u110 110),Z3515,(R Z7170 u116 116),(R (R Z703 u94 94) u110 110)⟩,⟨Z1368,(R (R Z4921 u86 86) u90 90),Z1368,Z1368⟩,⟨Z1836,(R (R Z5371 u90 90) u102 102),Z1836,Z1836⟩⟩,⟨⟨(R u65 Z415 65),Z2678,(R Z6804 u116 116),(R u65 Z415 65)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z3674,Z7244,(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1427,(R (R Z5075 u84 84) u90 90),Z1427,Z1427⟩,⟨Z2042,(R (R Z5597 u100 100) u127 127),Z2042,Z2042⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2219,(R Z5808 u120 120),(R u65 Z68 65)⟩,⟨(R u12 Z549 12),(R (R (R u121 Z2964 121) u122 122) u125 125),Z6897,(R u12 Z549 12)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4180 u84 84) u120 120),(R Z7469 u80 80),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1637,(R (R Z5164 u84 84) u127 127),Z1637,Z1637⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z2344 u110 110) u125 125),(R Z6733 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z628,(R u64 (R u62 Z3265 62) 64),(R Z7077 u80 80),Z628⟩,⟨(R u57 Z1248 57),(R Z4610 u120 120),(R Z7844 u116 116),(R u57 Z1248 57)⟩,⟨Z1821,(R (R Z5234 u86 86) u127 127),Z1821,Z1821⟩⟩,⟨⟨(R u71 Z331 71),Z2629,(R Z6762 u116 116),(R u71 Z331 71)⟩,⟨(R u71 Z746 71),Z3533,(R Z7195 u80 80),(R u71 Z746 71)⟩,⟨Z1375,Z4964,Z1375,Z1375⟩,⟨(R u117 Z1914 117),(R (R Z5406 u90 90) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩⟩,⟨⟨(R u65 Z428 65),Z2682,Z6832,(R u65 Z428 65)⟩,⟨(R Z964 u84 84),Z3763,Z7269,(R Z964 u84 84)⟩,⟨Z1461,(R (R Z5086 u84 84) u90 90),Z1461,Z1461⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5651 u120 120) u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u106 Z2177 106),(R (R Z5684 u100 100) u120 120),(R u65 Z27 65)⟩,⟨(R u106 Z484 106),(R u118 (R u117 Z2752 117) 118),Z6860,(R u106 Z484 106)⟩,⟨Z976,Z3830,Z7283,Z976⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5099 u84 84) u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2242,(R (R Z5836 u120 120) u127 127),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u12 Z554 12),(R u121 Z3047 121),Z6950,(R u12 Z554 12)⟩,⟨(R u71 Z1161 71),(R (R Z4303 u90 90) u120 120),Z7497,(R u71 Z1161 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5182 u84 84) u114 114) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨Z268,(R u112 Z2429 112),Z6745,Z268⟩,⟨Z653,(R u64 (R u62 Z3279 62) 64),(R Z7143 u116 116),Z653⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z4699 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z1826,(R (R (R Z5302 u86 86) u114 114) u127 127),Z1826,Z1826⟩⟩,⟨⟨(R u7 Z343 7),Z2669,(R Z6786 u80 80),(R u7 Z343 7)⟩,⟨(R u1 Z817 1),Z3564,Z7204,(R u1 Z817 1)⟩,⟨Z1394,(R (R Z5055 u120 120) u127 127),Z1394,Z1394⟩,⟨(R u71 Z2007 71),(R (R Z5451 u100 100) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5705 u100 100) u120 120),(R u65 Z33 65)⟩,⟨Z538,(R u57 Z2939 57),Z6866,Z538⟩,⟨Z1023,Z3864,(R Z7407 u80 80),Z1023⟩,⟨Z1566,(R (R (R Z5132 u84 84) u100 100) u114 114),Z1566,Z1566⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u112 (R u106 Z2269 106) 112),(R (R Z5860 u114 114) u120 120),(R (R Z188 u76 76) u84 84)⟩,⟨(R u12 Z559 12),Z3071,Z7048,(R u12 Z559 12)⟩,⟨(R u71 Z1172 71),(R (R Z4503 u100 100) u120 120),(R Z7564 u116 116),(R u71 Z1172 71)⟩,⟨Z1724,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1724,Z1724⟩⟩,⟨⟨(R u7 Z317 7),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z6751,(R u7 Z317 7)⟩,⟨(R (R Z677 u30 30) u46 46),Z3456,(R Z7156 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1341,(R Z4906 u84 84),Z1341,Z1341⟩,⟨Z1831,(R (R Z5321 u90 90) u114 114),Z1831,Z1831⟩⟩,⟨⟨(R u71 Z366 71),Z2675,Z6796,(R u71 Z366 71)⟩,⟨Z879,Z3570,Z7216,Z879⟩,⟨(R u12 Z1408 12),(R (R Z5071 u84 84) u86 86),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u71 Z2021 71),(R (R Z5529 u100 100) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2207,(R (R Z5750 u102 102) u120 120),(R u65 Z63 65)⟩,⟨(R Z544 u76 76),(R u121 Z2956 121),(R Z6876 u116 116),(R Z544 u76 76)⟩,⟨Z1077,Z3881,(R Z7463 u80 80),Z1077⟩,⟨Z1585,(R (R Z5146 u84 84) u102 102),Z1585,Z1585⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2310,(R Z5868 u127 127),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u12 Z564 12),(R (R Z3120 u122 122) u128 128),(R Z7072 u80 80),(R u12 Z564 12)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z4531 u102 102) u114 114),(R Z7825 u116 116),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R Z1815 u100 100),(R (R (R Z5207 u86 86) u90 90) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩⟩,⟨⟨(R u71 Z322 71),(R u121 (R u117 Z2544 117) 121),Z6757,(R u71 Z322 71)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z3517,(R Z7188 u80 80),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1370,(R (R Z4931 u86 86) u114 114),Z1370,Z1370⟩,⟨Z1837,(R (R (R Z5372 u90 90) u102 102) u127 127),Z1837,Z1837⟩⟩,⟨⟨(R u65 Z418 65),Z2679,Z6811,(R u65 Z418 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z3677,Z7265,(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z5630,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2221,(R Z5810 u127 127),(R u65 Z69 65)⟩,⟨(R u12 Z550 12),(R u57 Z3022 57),Z6913,(R u12 Z550 12)⟩,⟨(R u7 Z1132 7),(R (R Z4211 u86 86) u102 102),(R (R Z7472 u80 80) u116 116),(R u7 Z1132 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5169 u84 84) u120 120),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z2346 u110 110) u125 125),Z6738,(R u71 (R u65 Z231 65) 71)⟩,⟨Z635,(R u64 (R u62 Z3266 62) 64),(R Z7078 u80 80),Z635⟩,⟨(R u121 Z1274 121),Z4614,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1822,(R (R (R Z5255 u86 86) u100 100) u120 120),Z1822,Z1822⟩⟩,⟨⟨(R u71 Z332 71),(R Z2660 u116 116),(R Z6777 u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z748 71),Z3534,(R Z7197 u80 80),(R u71 Z748 71)⟩,⟨Z1388,(R (R Z4999 u100 100) u120 120),Z1388,Z1388⟩,⟨(R Z1919 u102 102),(R (R (R Z5407 u90 90) u114 114) u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩⟩,⟨⟨(R u65 Z431 65),Z2683,Z6835,(R u65 Z431 65)⟩,⟨(R Z966 u84 84),Z3776,(R Z7270 u116 116),(R Z966 u84 84)⟩,⟨Z1485,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1485,Z1485⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5652 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10076 ok10076)
