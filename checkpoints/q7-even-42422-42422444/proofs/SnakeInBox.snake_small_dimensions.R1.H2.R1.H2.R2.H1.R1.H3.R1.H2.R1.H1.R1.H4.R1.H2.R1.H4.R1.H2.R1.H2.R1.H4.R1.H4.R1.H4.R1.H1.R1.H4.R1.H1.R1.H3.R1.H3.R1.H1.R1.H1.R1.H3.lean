import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22065 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 100064014581814) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 999876092217769996) (lf 3691421747) (lf 3691421747)) (lf 1859683) (lf 9329164346)) (node (node (lf 10134659219) (lf 105561572819008) (lf 10134659219) (lf 10134659219)) (node (lf 12685058221) (lf 7453250294686092181516) (lf 12685058221) (lf 12685058221)) (lf 1859763) (lf 105563317633088)) (node (node (lf 18143888236565) (lf 117656200872022) (lf 18143888236565) (lf 18143888236565)) (node (lf 113813212455107) (lf 6493992588950267789338) (lf 113813212455107) (lf 113813212455107)) (lf 3522861) (lf 85770363502620)) (node (node (lf 58827831877675) (lf 16845684886) (lf 58827831877675) (lf 58827831877675)) (node (lf 1098999269653364932) (lf 7453367415764194721854) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162479) (lf 864790092555223092))) (node (node (node (lf 11074117765) (lf 105561169854522) (lf 11074117765) (lf 11074117765)) (node (lf 103915996995733) (lf 792723703497883684) (lf 103915996995733) (lf 103915996995733)) (lf 1630361895557480490) (lf 116557561708628)) (node (node (lf 117110136283283) (lf 8456454216) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581121) (lf 999876089399148556) (lf 1581121) (lf 1581121)) (lf 8120901689) (lf 116558433910868)) (node (node (lf 12819095703) (lf 123153759010912) (lf 12819095703) (lf 12819095703)) (node (lf 114912724082885) (lf 93464394285088) (lf 114912724082885) (lf 114912724082885)) (lf 3391803) (lf 7896071249239915102252)) (node (node (lf 1351106279510458404) (lf 1130507970409906202) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 9076798001593970114710) (lf 3187075) (lf 963869284760207412))) (node (node (node (lf 147339658625037) (lf 8456536122) (lf 147339658625037) (lf 147339658625037)) (node (lf 135802505322663) (lf 747678911399362572) (lf 135802505322663) (lf 135802505322663)) (lf 201219084509290) (lf 810733705034629148)) (node (node (lf 7822230220957885309060) (lf 1008918473428697164) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15235326147) (lf 6789140490831622602772) (lf 15235326147) (lf 15235326147)) (lf 69826438225983) (lf 10201579620)) (node (node (lf 1351717) (lf 134701181370404) (lf 1351717) (lf 1351717)) (node (lf 14966972615) (lf 792723700276658212) (lf 14966972615) (lf 14966972615)) (lf 3539277) (lf 8265105209906579554348)) (node (node (lf 11879702699) (lf 138001058676792) (lf 11879702699) (lf 11879702699)) (lf 1558295504352788506) (lf 819740903416971292) (lf 1008906378532044854))) (node (node (node (lf 1433745) (lf 918839885556187200) (lf 1433745) (lf 1433745)) (node (lf 101717107974297) (lf 738667307118886924) (lf 101717107974297) (lf 101717107974297)) (lf 811091) (lf 98966247784500)) (node (node (lf 828746454143238280) (lf 1008922871475208276) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 112163408068740) (lf 792723704437407780) (lf 112163408068740) (lf 112163408068740)) (lf 3227925) (lf 864776894657544220)) (node (node (lf 11879637129) (lf 137998776762380) (lf 11879637129) (lf 11879637129)) (node (lf 6107619411) (lf 7010591503803715354666) (lf 6107619411) (lf 6107619411)) (lf 3490139) (lf 819754094268170292)) (node (node (lf 11879702701) (lf 134703463465016) (lf 11879702701) (lf 11879702701)) (lf 123160269340830) (lf 864790093830291508) (lf 954863182198407222)))) (node (node (node (node (lf 1204363) (lf 100064014663734) (lf 1204363) (lf 1204363)) (node (lf 12148170915) (lf 84672462782490) (lf 12148170915) (lf 12148170915)) (lf 15772442819) (lf 1008911878976176192)) (node (node (lf 10403111059) (lf 112158239719496) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 792710506137124876) (lf 1564735) (lf 1564735)) (lf 2007221) (lf 117657945423944)) (node (node (lf 1279039888305635348) (lf 8456536154) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8634004080183119200394) (lf 91269800591386) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3260721) (lf 1053928083168247836)) (node (node (lf 129204227498147) (lf 138001461198910) (lf 129204227498147) (lf 129204227498147)) (node (lf 1098999269653250196) (lf 108864402554942) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3391859) (lf 1008905279020531764))) (node (node (node (lf 13221798021) (lf 8053653562) (lf 13221798021) (lf 13221798021)) (node (lf 9002857885867424759956) (lf 108864000294968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9224444023324234498218) (lf 15033204832)) (node (node (lf 99516071190661) (lf 8053882952) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953509409) (lf 6272586620770541846548) (lf 35737953509409) (lf 35737953509409)) (lf 2056413) (lf 1008923974476496982)) (node (node (lf 158333969637404) (lf 8456700004) (lf 158333969637404) (lf 158333969637404)) (node (lf 130306155323533) (lf 882809985133166624) (lf 130306155323533) (lf 130306155323533)) (lf 3522875) (lf 954857684640268332)) (node (node (lf 103915728511147) (lf 16845684768) (lf 103915728511147) (lf 103915728511147)) (lf 53332287348809) (lf 3408255) (lf 1008905281033994292))) (node (node (node (lf 112710479126669) (lf 128651317035066) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925142) (lf 693636815382593548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1958125) (lf 85772108333084)) (node (node (lf 118209782161559) (lf 112158239916108) (lf 118209782161559) (lf 118209782161559)) (node (lf 14161633475) (lf 7453250299084138692628) (lf 14161633475) (lf 14161633475)) (lf 1040449) (lf 128653062029418)) (node (node (lf 12148121765) (lf 134701986676784) (lf 12148121765) (lf 12148121765)) (node (lf 53331750395977) (lf 999889283538681892) (lf 53331750395977) (lf 53331750395977)) (lf 3375445) (lf 94566456442924)) (node (node (lf 11745452199) (lf 16443031640) (lf 11745452199) (lf 11745452199)) (lf 14832804045) (lf 85771235835932) (lf 100063611666486))) (node (node (node (lf 1695883) (lf 954868682172563520) (lf 1695883) (lf 1695883)) (node (lf 12953526453) (lf 882782497342226444) (lf 12953526453) (lf 12953526453)) (lf 2023669) (lf 100065759150134)) (node (node (lf 101165338640520) (lf 116556689080404) (lf 101165338640520) (lf 101165338640520)) (node (lf 118211393151171) (lf 828759098526203952) (lf 118211393151171) (lf 118211393151171)) (lf 3440925) (lf 864776898818342940)) (node (node (lf 1368201) (lf 1103489670241091596) (lf 1368201) (lf 1368201)) (node (lf 14430134467) (lf 8781505956480817807402) (lf 14430134467) (lf 14430134467)) (lf 3391845) (lf 819754096684089396)) (node (node (lf 1450159) (lf 134703463563332) (lf 1450159) (lf 1450159)) (lf 1843297) (lf 100064886734902) (lf 7822338321638029361206)))) (node (node (node (node (lf 1597587) (lf 1053942376819408950) (lf 1597587) (lf 1597587)) (node (lf 819754100241744018) (lf 738675010411200538) (lf 819754100241744018) (lf 819754100241744018)) (lf 195719848542244) (lf 105562445430848)) (node (node (lf 1220629) (lf 116554944118856) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 7231979437793722482700) (lf 69823216705591) (lf 69823216705591)) (lf 8121147447) (lf 10201579592)) (node (node (lf 846763051944411276) (lf 128651317035098) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1679437) (lf 891813891624337434) (lf 1679437) (lf 1679437)) (lf 3424565) (lf 8633895976193365557292)) (node (node (lf 1053937981860438154) (lf 16442900568) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 135804653068487) (lf 3539315) (lf 918833288083767348))) (node (node (node (lf 83572548509828) (lf 116554944118842) (lf 83572548509828) (lf 83572548509828)) (node (lf 1499191) (lf 104462732165182) (lf 1499191) (lf 1499191)) (lf 1941739) (lf 9329115236)) (node (node (lf 117108525670533) (lf 128650914381896) (lf 117108525670533) (lf 117108525670533)) (node (lf 869299194305118384) (lf 7231817312605183361044) (lf 869299194305118384) (lf 869299194305118384)) (lf 2007229) (lf 117657945751638)) (node (node (lf 11208532131) (lf 128651317149802) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898083468) (lf 111056580591648) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3342661) (lf 7822338316140471222316)) (node (node (lf 103915728511117) (lf 138004682096672) (lf 103915728511117) (lf 103915728511117)) (lf 66526963769429) (lf 98966248185908) (lf 98964503052340))) (node (node (node (lf 112711552966797) (lf 963875879145504832) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515577) (lf 82472768045068) (lf 1515577) (lf 1515577)) (lf 1941713) (lf 954857689203769388)) (node (node (lf 963857191877664914) (lf 1053954471044661324) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 46734412161093) (lf 7231952420594004721684) (lf 46734412161093) (lf 46734412161093)) (lf 3187075) (lf 774704906270769180)) (node (node (lf 810742502000967812) (lf 138001461084222) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15101206735) (lf 936849888703545400) (lf 15101206735) (lf 15101206735)) (lf 3490133) (lf 94566456524844)) (node (node (lf 16040452263) (lf 1130514568553513002) (lf 16040452263) (lf 16040452263)) (lf 53332690034775) (lf 85771236130844) (lf 7896071254737473241142))) (node (node (node (lf 927837191354318986) (lf 963875881829974080) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 864792845495992472) (lf 891802895568371724) (lf 864792845495992472) (lf 864792845495992472)) (lf 2056439) (lf 100065759658038)) (node (node (lf 155035032059931) (lf 117655797973078) (lf 155035032059931) (lf 155035032059931)) (node (lf 14362984647) (lf 738675003700281370) (lf 14362984647) (lf 14362984647)) (lf 3211553) (lf 954848890963263516)) (node (node (lf 12416491657) (lf 1130488178797658132) (lf 12416491657) (lf 12416491657)) (node (lf 48933972369477) (lf 855780692129726512) (lf 48933972369477) (lf 48933972369477)) (lf 3539301) (lf 864790089333997620)) (node (node (lf 106114751766673) (lf 1130525565817438282) (lf 106114751766673) (lf 106114751766673)) (lf 53332287299617) (lf 1008906381418037302) (lf 918834387998048310)))) (node (node (node (node (lf 10000343173) (lf 1008911876090232890) (lf 10000343173) (lf 10000343173)) (node (lf 1387139475112869924) (lf 13288669216) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 196820501061730) (lf 112159515148364)) (node (node (lf 99516071190675) (lf 117654455763016) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565935550638) (lf 882782498684698636) (lf 105565935550638) (lf 105565935550638)) (lf 7986798679) (lf 112160387612748)) (node (node (lf 990895282651824268) (lf 123153356210272) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 44535388872717) (lf 855768597501820954) (lf 44535388872717) (lf 44535388872717)) (lf 3359031) (lf 94566053527596)) (node (node (lf 26941055131685) (lf 137999850618906) (lf 26941055131685) (lf 26941055131685)) (lf 999917328870719638) (lf 3449251) (lf 954862083894837300))) (node (node (node (lf 1663115) (lf 8456454202) (lf 1663115) (lf 1663115)) (node (lf 105015777091735) (lf 13288669272) (lf 105015777091735) (lf 105015777091735)) (lf 1941677) (lf 128652189614186)) (node (node (lf 7822122132367603810436) (lf 954875279242330188) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115490054320) (lf 765693303332274196) (lf 106115490054320) (lf 106115490054320)) (lf 1126034063100707004) (lf 10201579610)) (node (node (lf 11476983971) (lf 16845553800) (lf 11476983971) (lf 11476983971)) (node (lf 16040730831) (lf 6789167521225479897124) (lf 16040730831) (lf 16040730831)) (lf 3375437) (lf 954857685714108460)) (node (node (lf 8707655931444491223180) (lf 1130534359360454692) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 52232909840411) (lf 10201686106) (lf 864791188308705334))) (node (node (node (lf 7527046286980976582794) (lf 105561572573248) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 66524816023605) (lf 6789095450437302304780) (lf 66524816023605) (lf 66524816023605)) (lf 130857723101360) (lf 819754098428919860)) (node (node (lf 84122774184073) (lf 963886876543598676) (lf 84122774184073) (lf 84122774184073)) (node (lf 1459212463857270853) (lf 999880487445659668) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 3195149) (lf 7084369465202851627036)) (node (node (lf 11879637157) (lf 16845439064) (lf 11879637157) (lf 11879637157)) (node (lf 1008921229322190992) (lf 104464745431102) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227993) (lf 1053936879261270060)) (node (node (lf 167130062790700) (lf 134701986283568) (lf 167130062790700) (lf 167130062790700)) (lf 123710025162959) (lf 94567329103916) (lf 864791190858891318))) (node (node (node (lf 11879456905) (lf 1008911878103760960) (lf 11879456905) (lf 11879456905)) (node (lf 1414162721943142426) (lf 828753600296976396) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 2056419) (lf 10201530426)) (node (node (lf 86871888846986) (lf 117655798054998) (lf 86871888846986) (lf 86871888846986)) (node (lf 180325813133380) (lf 855768595756744730) (lf 180325813133380) (lf 180325813133380)) (lf 3162411) (lf 85769960767516)) (node (node (lf 1450121) (lf 1130534358286712852) (lf 1450121) (lf 1450121)) (node (lf 1531270608053633044) (lf 855785090176237624) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3359083) (lf 864790090541957172)) (node (node (lf 1581233) (lf 738667313829806092) (lf 1581233) (lf 1581233)) (lf 15101313244) (lf 105562444922938) (lf 954863185017077814))))) (node (node (node (node (node (lf 1204357) (lf 1008906380142968886) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 693635715602530324) (lf 3959857203) (lf 3959857203)) (lf 6913040483) (lf 918839886428602432)) (node (node (lf 10403094675) (lf 1053947873974894656) (lf 10403094675) (lf 10403094675)) (node (lf 12685058205) (lf 765688908372852748) (lf 12685058205) (lf 12685058205)) (lf 1728691) (lf 105563317796928)) (node (node (lf 18143888236557) (lf 123153356161114) (lf 18143888236557) (lf 18143888236557)) (node (lf 129206375243971) (lf 6789140494130157486106) (lf 129206375243971) (lf 129206375243971)) (lf 3178801) (lf 85769960865820)) (node (node (lf 163831125213227) (lf 138000119021610) (lf 163831125213227) (lf 163831125213227)) (node (lf 1098999269653364884) (lf 882809986475393086) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3285391) (lf 864790092957876276))) (node (node (node (lf 13221601413) (lf 105561572507706) (lf 13221601413) (lf 13221601413)) (node (lf 99517816152213) (lf 101166210940984) (lf 99517816152213) (lf 99517816152213)) (lf 131407411962059) (lf 117657073287254)) (node (node (lf 86321931657349) (lf 123152013983816) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738356228145) (lf 82473304915988) (lf 35738356228145) (lf 35738356228145)) (lf 1693419988264353848) (lf 116558434074708)) (node (node (lf 14966579351) (lf 8053899364) (lf 14966579351) (lf 14966579351)) (node (lf 114912724082829) (lf 96762929217568) (lf 114912724082829) (lf 114912724082829)) (lf 3440955) (lf 8633941012189639344172)) (node (node (lf 1351104630041640972) (lf 1103489671180615706) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 53332287348821) (lf 3219847) (lf 98964100300852))) (node (node (node (lf 147339658756109) (lf 8053899322) (lf 147339658756109) (lf 147339658756109)) (node (lf 135802505322647) (lf 6272559594774731063308) (lf 135802505322647) (lf 135802505322647)) (lf 16040943823) (lf 819740904289386524)) (node (node (lf 100615582834835) (lf 1008918473562914892) (lf 100615582834835) (lf 100615582834835)) (node (lf 13624729795) (lf 7453223277486374420500) (lf 13624729795) (lf 13624729795)) (lf 14093884494345342271550) (lf 10201530470)) (node (node (lf 55528894341157) (lf 16443031688) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714439) (lf 7010591500505180471332) (lf 16040714439) (lf 16040714439)) (lf 3244369) (lf 963864886311043116)) (node (node (lf 11879702695) (lf 138001461329982) (lf 11879702695) (lf 11879702695)) (lf 15101305045) (lf 85771235573788) (lf 100062269489206))) (node (node (node (lf 1695889) (lf 7896161332227578953792) (lf 1695889) (lf 1695889)) (node (lf 12953526455) (lf 765688905285763084) (lf 12953526455) (lf 12953526455)) (lf 811059) (lf 98966247866420)) (node (node (lf 84122707067016) (lf 1008922872817385556) (lf 84122707067016) (lf 84122707067016)) (node (lf 116561454579844) (lf 101166211055672) (lf 116561454579844) (lf 116561454579844)) (lf 3195163) (lf 85769960505372)) (node (node (lf 1450151) (lf 1103466580496564236) (lf 1450151) (lf 1450151)) (node (lf 14430150867) (lf 828755795830571050) (lf 14430150867) (lf 14430150867)) (lf 3539291) (lf 8264961099116549947444)) (node (node (lf 106114751783085) (lf 1130514569493037112) (lf 106114751783085) (lf 106114751783085)) (lf 123160269275294) (lf 954862086377865268) (lf 1008906378532159542)))) (node (node (node (node (lf 1335435) (lf 100063612026934) (lf 1335435) (lf 1335435)) (node (lf 12148170899) (lf 96767090688048) (lf 12148170899) (lf 12148170899)) (lf 15772442787) (lf 105562445217856)) (node (node (lf 14161207443) (lf 112158642372680) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 8191147079233580695564) (lf 35738356244535) (lf 35738356244535)) (lf 8523817079) (lf 123155503644744)) (node (node (lf 1279039888305635340) (lf 8053899354) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1053955576194228362) (lf 8191120065332397817882) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 3309873) (lf 85770363666460)) (node (node (lf 129204361715875) (lf 134703328968772) (lf 129204361715875) (lf 129204361715875)) (node (lf 1761367) (lf 999913472794493008) (lf 1761367) (lf 1761367)) (lf 3424627) (lf 98964100153396))) (node (node (node (lf 9731907717) (lf 8456306746) (lf 9731907717) (lf 9731907717)) (node (lf 9002839869819446395028) (lf 101164197281848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9224444023324234301610) (lf 15033368672)) (node (node (lf 117108257235077) (lf 8456536136) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691421873) (lf 6493947549655459119124) (lf 106115691421873) (lf 106115691421873)) (lf 2056381) (lf 117657945538646)) (node (node (lf 158336117121052) (lf 128650914381926) (lf 158336117121052) (lf 158336117121052)) (node (lf 8707854109071898132676) (lf 104459510726688) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3350935) (lf 1008900880974020652)) (node (node (lf 103915460059301) (lf 134703328296992) (lf 103915460059301) (lf 103915460059301)) (lf 66526963769431) (lf 3473791) (lf 98964100382772))) (node (node (node (lf 95118293049477) (lf 8456699962) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076626847213796245654) (lf 738672811656380428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1958097) (lf 85772108496924)) (node (node (lf 118209782145171) (lf 112158642569292) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235375299) (lf 765693306419363860) (lf 15235375299) (lf 15235375299)) (lf 991329) (lf 10201579640)) (node (node (lf 11611185285) (lf 138000521560112) (lf 11611185285) (lf 11611185285)) (node (lf 1513262256791060552) (lf 882806693175001144) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 3391829) (lf 1008900882584829996)) (node (node (lf 12819226795) (lf 138003608813662) (lf 12819226795) (lf 12819226795)) (lf 14832803997) (lf 1008892087766876188) (lf 100064014319670))) (node (node (node (lf 1433759) (lf 954868682575216704) (lf 1433759) (lf 1433759)) (node (lf 106115288703129) (lf 76971719786508) (lf 106115288703129) (lf 106115288703129)) (lf 2007267) (lf 864791194214334518)) (node (node (lf 101165338624136) (lf 116556286443604) (lf 101165338624136) (lf 101165338624136)) (node (lf 117661570228418) (lf 96767090294832) (lf 117661570228418) (lf 117661570228418)) (lf 3473693) (lf 85769960620060)) (node (node (lf 12416589989) (lf 134699570364428) (lf 12416589989) (lf 12416589989)) (node (lf 14430134419) (lf 7453367404769078444074) (lf 14430134419) (lf 14430134419)) (lf 3424613) (lf 864790088797077556)) (node (node (lf 12953460911) (lf 134703328460868) (lf 12953460911) (lf 12953460911)) (lf 53332690018385) (lf 864791193341919286) (lf 8265060179407863906358)))) (node (node (node (node (lf 1597603) (lf 100064014827574) (lf 1597603) (lf 1597603)) (node (lf 1482805) (lf 765696608175472666) (lf 1482805) (lf 1482805)) (lf 1603336999258325028) (lf 9329115208)) (node (node (lf 46732801187861) (lf 116556286296136) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691372719) (lf 855760900920426508) (lf 106115691372719) (lf 106115691372719)) (lf 8523800679) (lf 954875281389813836)) (node (node (lf 990878240020267148) (lf 8456699994) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535388921925) (lf 828746999737548826) (lf 44535388921925) (lf 44535388921925)) (lf 3473717) (lf 819749698234925100)) (node (node (lf 1053936882281627786) (lf 138004682424430) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 122609976533143) (lf 3252619) (lf 918833288486420532))) (node (node (node (lf 1155211) (lf 116556286296122) (lf 1155211) (lf 1155211)) (node (lf 11437512784544570728498) (lf 108864805601348) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 15906726093) (lf 9329164388)) (node (node (lf 117110136348821) (lf 128651317035080) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115624304824) (lf 891797398547021844) (lf 106115624304824) (lf 106115624304824)) (lf 1941725) (lf 123155503644762)) (node (node (lf 11476967587) (lf 134699570757644) (lf 11476967587) (lf 11476967587)) (node (lf 14027448523) (lf 122052099637280) (lf 14027448523) (lf 14027448523)) (lf 3408201) (lf 918828890037256236)) (node (node (lf 103915460010125) (lf 1103489671851704356) (lf 103915460010125) (lf 103915460010125)) (lf 66526426865737) (lf 100065759813686) (lf 1053941276905127988))) (node (node (node (lf 6346382602072256233604) (lf 1008911876090298432) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737953558581) (lf 6051225687487578062860) (lf 35737953558581) (lf 35737953558581)) (lf 1941681) (lf 963864888458526764)) (node (node (lf 963870386017198226) (lf 112158642733132) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 55530505183301) (lf 855765298966937620) (lf 55530505183301) (lf 55530505183301)) (lf 3219847) (lf 6715425576528734748700)) (node (node (lf 12282290339) (lf 16443293832) (lf 12282290339) (lf 12282290339)) (node (lf 15101206733) (lf 101166210547768) (lf 15101206733) (lf 15101206733)) (lf 3539285) (lf 94566053888044)) (node (node (lf 16040583343) (lf 1130534359763107882) (lf 16040583343) (lf 16040583343)) (lf 69825498701915) (lf 105564659515436) (lf 864791190053584950))) (node (node (node (lf 9731940489) (lf 105561170067520) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 7453223273088327909388) (lf 34638576050203) (lf 34638576050203)) (lf 2023651) (lf 100065759707190)) (node (node (lf 155037179543579) (lf 117656200626262) (lf 155037179543579) (lf 155037179543579)) (node (lf 117661570228418) (lf 765696601867157530) (lf 117661570228418) (lf 117661570228418)) (lf 3244321) (lf 954848891365916700)) (node (node (lf 1515685) (lf 1103483073708097556) (lf 1515685) (lf 1515685)) (node (lf 48933972254741) (lf 882802289893998640) (lf 48933972254741) (lf 48933972254741)) (lf 3359079) (lf 7527136372163099492404)) (node (node (lf 12953460909) (lf 1130534361910591562) (lf 12953460909) (lf 12953460909)) (lf 6510223393) (lf 100064887242806) (lf 8265096208204882935862)))) (node (node (node (node (lf 11074084997) (lf 105559827677242) (lf 11074084997) (lf 11074084997)) (node (lf 1387139475112869908) (lf 9127526432) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 61030076604459) (lf 112159515197516)) (node (node (lf 117108257235091) (lf 117655797940296) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565935550622) (lf 8191237151226128269324) (lf 105565935550622) (lf 105565935550622)) (lf 16577650871) (lf 963886878691082324)) (node (node (lf 10671579287) (lf 123153758863456) (lf 10671579287) (lf 10671579287)) (node (lf 1495239061920104516) (lf 108861986635802) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3424567) (lf 94566456180780)) (node (node (lf 26941055131661) (lf 1130496975293464602) (lf 26941055131661) (lf 26941055131661)) (lf 1108007568553951382) (lf 3473785) (lf 954862085102796852))) (node (node (node (lf 1155085) (lf 123153356161082) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 122054918258776) (lf 101717107859607) (lf 101717107859607)) (lf 15906480301) (lf 1032312)) (node (node (lf 7822230220957885309074) (lf 954875279644983372) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 13356277955) (lf 855765297221861396) (lf 13356277955) (lf 13356277955)) (lf 8523735135) (lf 123155503841376)) (node (node (lf 12013887651) (lf 137999045165082) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 891806195713916964) (lf 13893198023) (lf 13893198023)) (lf 3440973) (lf 954857685848326188)) (node (node (lf 8707709976289488486540) (lf 138000119152682) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1558297154224275530) (lf 10201686116) (lf 918834384642457654))) (node (node (node (lf 7527046286980775231620) (lf 7822338327135587500096) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1405189058732695606) (lf 7010456379322219577356) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 974947) (lf 98966247522356)) (node (node (lf 101715094462613) (lf 963886876946251860) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111747289283) (lf 84672462389274) (lf 117111747289283) (lf 117111747289283)) (lf 3244301) (lf 7527091322972686172188)) (node (node (lf 12416508069) (lf 134705073684574) (lf 12416508069) (lf 12416508069)) (node (lf 1728595) (lf 6789194546121779052586) (lf 1728595) (lf 1728595)) (lf 3359067) (lf 94566456688684)) (node (node (lf 20401496108) (lf 1130525564072607792) (lf 20401496108) (lf 20401496108)) (lf 123710025162911) (lf 11543756844) (lf 8633941017687197483062))) (node (node (node (lf 14026940553) (lf 105561170149440) (lf 14026940553) (lf 14026940553)) (node (lf 12953559221) (lf 91268861067276) (lf 12953559221) (lf 12953559221)) (lf 2056403) (lf 10201579578)) (node (node (lf 85772310036618) (lf 117656200708182) (lf 85772310036618) (lf 85772310036618)) (node (lf 1477229061658452036) (lf 882790193923620890) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 3195179) (lf 1008892086491807772)) (node (node (lf 1515657) (lf 137999045279770) (lf 1515657) (lf 1515657)) (node (lf 1531272257522401300) (lf 999907981276201016) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3391851) (lf 8265006135112823734324)) (node (node (lf 1450129) (lf 765688911594078220) (lf 1450129) (lf 1450129)) (lf 123709958095056) (lf 123154631229498) (lf 963870383869182006))))) (node (node (node (node (node (lf 1335429) (lf 1008906380545622070) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 108861584375828) (lf 3959873587) (lf 3959873587)) (lf 7181475939) (lf 954868683447631936)) (node (node (lf 12013707411) (lf 1053947874377547840) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 7231916387398939181068) (lf 12684992669) (lf 12684992669)) (lf 9224480056518695862450) (lf 105563317846080)) (node (node (lf 15944730714125) (lf 123153758814298) (lf 15944730714125) (lf 15944730714125)) (node (lf 129206509461699) (lf 738675007189975066) (lf 129206509461699) (lf 129206509461699)) (lf 3211569) (lf 85770363519004)) (node (node (lf 163834346438699) (lf 138000521674800) (lf 163834346438699) (lf 163834346438699)) (node (lf 1098995421161226388) (lf 8781532989073698357310) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3482023) (lf 954862082686779444))) (node (node (node (lf 11074183301) (lf 112155286896698) (lf 11074183301) (lf 11074183301)) (node (lf 103915996881045) (lf 792727002032767018) (lf 103915996881045) (lf 103915996881045)) (lf 131407411765419) (lf 9329115226)) (node (node (lf 99516339658901) (lf 123153356161096) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738356228129) (lf 6051225691885624573972) (lf 35738356228129) (lf 35738356228129)) (lf 2056427) (lf 116558434123860)) (node (node (lf 14966841503) (lf 8456552548) (lf 14966841503) (lf 14966841503)) (node (lf 112713566560397) (lf 855785088431357984) (lf 112713566560397) (lf 112713566560397)) (lf 3473723) (lf 864785694508711980)) (node (node (lf 1351106279510409228) (lf 1130514567479771162) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 48934106603593) (lf 3416479) (lf 98964502954036))) (node (node (node (lf 112709673787525) (lf 8456552506) (lf 112709673787525) (lf 112709673787525)) (node (lf 7010591510958326464662) (lf 7010429357724455305228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040943791) (lf 85772107989020)) (node (node (lf 118207768879251) (lf 1008918474770874444) (lf 118207768879251) (lf 118207768879251)) (node (lf 14161600707) (lf 738671708655091732) (lf 14161600707) (lf 14161600707)) (lf 1040505) (lf 10201579622)) (node (node (lf 11611185315) (lf 16845684872) (lf 11611185315) (lf 11611185315)) (node (lf 16040845519) (lf 7231979450987862016036) (lf 16040845519) (lf 16040845519)) (lf 3260753) (lf 963864886713696300)) (node (node (lf 12819243183) (lf 16845947046) (lf 12819243183) (lf 12819243183)) (lf 15101305037) (lf 864776899690758172) (lf 100062403706934))) (node (node (node (lf 1302667) (lf 8265096213702441074752) (lf 1302667) (lf 1302667)) (node (lf 106115288719513) (lf 828739301008474124) (lf 106115288719513) (lf 106115288719513)) (lf 679987) (lf 98966248030260)) (node (node (lf 101165338640532) (lf 1008922873220038740) (lf 101165338640532) (lf 101165338640532)) (node (lf 954875284410613892) (lf 11141300312) (lf 954875284410613892) (lf 954875284410613892)) (lf 3244315) (lf 864776897073512476)) (node (node (lf 12416508041) (lf 134699569905676) (lf 12416508041) (lf 12416508041)) (node (lf 14295916739) (lf 7231979454286396899370) (lf 14295916739) (lf 14295916739)) (lf 3514795) (lf 819754095073476660)) (node (node (lf 11879702701) (lf 1103496270263746616) (lf 11879702701) (lf 11879702701)) (lf 1008928926440472734) (lf 1008905281906409524) (lf 100063611781174)))) (node (node (node (node (lf 1597579) (lf 100064014680118) (lf 1597579) (lf 1597579)) (node (lf 12282388643) (lf 13288784008) (lf 12282388643) (lf 12282388643)) (lf 128658095751330) (lf 128655746220096)) (node (node (lf 14161240211) (lf 963886874261880904) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956091) (lf 7010591487311040937996) (lf 69823350956091) (lf 69823350956091)) (lf 8121147495) (lf 10201366600)) (node (node (lf 1279038238836817932) (lf 8456552538) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1053954476615417994) (lf 792718202718519322) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3375413) (lf 810742498980167724)) (node (node (lf 783720904639398026) (lf 16845947030) (lf 783720904639398026) (lf 783720904639398026)) (lf 12618104422856315822162) (lf 3473779) (lf 98964502806580))) (node (node (node (lf 10268778629) (lf 954875276826345530) (lf 10268778629) (lf 10268778629)) (node (lf 9002857884217955877012) (lf 882809989696618558) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9224435015574619766954) (lf 123154631426144)) (node (node (lf 117110136316053) (lf 8053899336) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115691389105) (lf 6789095454835348815892) (lf 106115691389105) (lf 106115691389105)) (lf 2007277) (lf 117657945555030)) (node (node (lf 158336117375009) (lf 128651317035110) (lf 158336117375009) (lf 158336117375009)) (node (lf 8707854109071898132620) (lf 107758045659168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3547567) (lf 94566053642284)) (node (node (lf 103915460059277) (lf 138002265882656) (lf 103915460059277) (lf 103915460059277)) (lf 66526426882121) (lf 85772108652572) (lf 98964503035956))) (node (node (node (lf 112710479093893) (lf 918839882200711232) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651826838) (lf 765694409420652556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1958065) (lf 85772108546076)) (node (node (lf 118209782210711) (lf 112158239932492) (lf 118209782210711) (lf 118209782210711)) (node (lf 8338874188302428700867) (lf 7453277320681902964756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 991297) (lf 7895981168451274506268)) (node (node (lf 12148056197) (lf 134702523547704) (lf 12148056197) (lf 12148056197)) (node (lf 184724396580940) (lf 108864000540728) (lf 184724396580940) (lf 184724396580940)) (lf 3424597) (lf 1008900882987483180)) (node (node (lf 16040452267) (lf 138004682555502) (lf 16040452267) (lf 16040452267)) (lf 14832738461) (lf 10469965852) (lf 7527136373262611120182))) (node (node (node (lf 1695903) (lf 963875880085143616) (lf 1695903) (lf 1695903)) (node (lf 12416622745) (lf 6789140486433576091660) (lf 12416622745) (lf 12416622745)) (lf 2007251) (lf 963870386016665654)) (node (node (lf 1269787) (lf 1053958869091172436) (lf 1269787) (lf 1269787)) (node (lf 13826056386) (lf 101165136805944) (lf 13826056386) (lf 13826056386)) (lf 3490077) (lf 85770363273244)) (node (node (lf 11879620745) (lf 1130534357749841932) (lf 11879620745) (lf 11879620745)) (node (lf 963886882651390098) (lf 828759094365454384) (lf 963886882651390098) (lf 963886882651390098)) (lf 3457381) (lf 98964100038708)) (node (node (lf 12953460909) (lf 1103512763743715396) (lf 12953460909) (lf 12953460909)) (lf 53332690018337) (lf 954863185889493046) (lf 918834386387435574)))) (node (node (node (node (lf 873787397950750852) (lf 954868679756480570) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 31339638579237) (lf 792718205939744794) (lf 31339638579237) (lf 31339638579237)) (lf 195719848296484) (lf 9329164360)) (node (node (lf 151738242007061) (lf 116556688949320) (lf 151738242007061) (lf 151738242007061)) (node (lf 106115691372703) (lf 891820487754678284) (lf 106115691372703) (lf 106115691372703)) (lf 8523800663) (lf 112160387399756)) (node (node (lf 990895282651873428) (lf 123153356193888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535388921869) (lf 7231979445490303877146) (lf 44535388921869) (lf 44535388921869)) (lf 3506485) (lf 819749698637578284)) (node (node (lf 1053937981793255562) (lf 134700509429786) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 135804653068439) (lf 3375481) (lf 7896161325630509187124))) (node (node (node (lf 1269899) (lf 116556688949306) (lf 1269899) (lf 1269899)) (node (lf 101717107957911) (lf 107761267048516) (lf 101717107957911) (lf 101717107957911)) (lf 15906726061) (lf 9329115238)) (node (node (lf 117110136283269) (lf 8456699976) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115624304816) (lf 693635712381304852) (lf 106115624304816) (lf 106115624304816)) (lf 1941693) (lf 128653061865562)) (node (node (lf 12013838499) (lf 134700107628564) (lf 12013838499) (lf 12013838499)) (node (lf 14027448519) (lf 130849266401312) (lf 14027448519) (lf 14027448519)) (lf 3457353) (lf 918828890439909420)) (node (node (lf 6936768500368374268044) (lf 134703463301156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 66526963769417) (lf 10201686074) (lf 1053941277307781172))) (node (node (node (lf 7526974222789667537028) (lf 105559827742784) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 66524279136309) (lf 6272586616372495335436) (lf 66524279136309) (lf 66524279136309)) (lf 15906513073) (lf 94568201519148)) (node (node (lf 963870386419859607) (lf 8265105231896812109908) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 55531042054213) (lf 882786896731209748) (lf 55531042054213) (lf 55531042054213)) (lf 3318163) (lf 810733702887145500)) (node (node (lf 12282355879) (lf 138002266390602) (lf 12282355879) (lf 12282355879)) (node (lf 14027432081) (lf 999900283486847032) (lf 14027432081) (lf 14027432081)) (lf 3359063) (lf 94566456541228)) (node (node (lf 8781505959783715651750) (lf 1103489672657010736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 69825498701911) (lf 11543461932) (lf 8265006136212335362102))) (node (node (node (lf 11879456909) (lf 105561572720704) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629418) (lf 738667310608580620) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 2023635) (lf 105563317338170)) (node (node (lf 711654513434574986) (lf 1008923972329013334) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 48933703852101) (lf 792718200034033690) (lf 48933703852101) (lf 48933703852101)) (lf 3277089) (lf 963856090218020892)) (node (node (lf 1351817) (lf 1103489670777962516) (lf 1351817) (lf 1351817)) (node (lf 1531272257522516036) (lf 108863463030832) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3408231) (lf 7822284277342989189172)) (node (node (lf 11879686289) (lf 1130534363252768862) (lf 11879686289) (lf 11879686289)) (lf 123710025212113) (lf 100064887291958) (lf 954863183406465078)))) (node (node (node (node (lf 13221568645) (lf 105559961894970) (lf 13221568645) (lf 13221568645)) (node (lf 1387137825643986964) (lf 91270472073252) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1630363545429098570) (lf 1008922874092453972)) (node (node (lf 99516339626131) (lf 117656200593480) (lf 99516339626131) (lf 99516339626131)) (node (lf 105565935485086) (lf 8781532961585907662860) (lf 105565935485086) (lf 105565935485086)) (lf 16577642678) (lf 116558433828948)) (node (node (lf 12819095707) (lf 1053965466160939104) (lf 12819095707) (lf 12819095707)) (node (lf 1495237412451287052) (lf 999883785980543002) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3227961) (lf 7527136367765052981292)) (node (node (lf 24741897609229) (lf 1130500273828397082) (lf 24741897609229) (lf 24741897609229)) (lf 1108003719927611542) (lf 3506553) (lf 954862085505450036))) (node (node (node (lf 42334217805837) (lf 123153758814266) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642841239) (lf 5682263784414951669772) (lf 105015642841239) (lf 105015642841239)) (lf 1957999) (lf 9329164408)) (node (node (lf 7822230218758660702340) (lf 963882478899740748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 13624713411) (lf 882786895388737556) (lf 13624713411) (lf 13624713411)) (lf 8523735103) (lf 123155503890528)) (node (node (lf 15235113123) (lf 16442785824) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 765702102512386084) (lf 14966972619) (lf 14966972619)) (lf 3457357) (lf 954857687056285740)) (node (node (lf 8707709974640019669132) (lf 138000521805872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1558297154224275482) (lf 10201686136) (lf 954863182198292534))) (node (node (node (lf 1187979) (lf 918839883811356736) (lf 1187979) (lf 1187979)) (node (lf 106115288719541) (lf 7231817308207136849932) (lf 106115288719541) (lf 106115288719541)) (lf 974931) (lf 864790094702706740)) (node (node (lf 101715094462601) (lf 116556286345300) (lf 101715094462601) (lf 101715094462601)) (node (lf 117111747289221) (lf 10067050528) (lf 117111747289221) (lf 117111747289221)) (lf 3260685) (lf 819740902141902876)) (node (node (lf 11208532105) (lf 138003608567902) (lf 11208532105) (lf 11208532105)) (node (lf 5839167571) (lf 891809494651502634) (lf 5839167571) (lf 5839167571)) (lf 3440987) (lf 7822239241346715402292)) (node (node (lf 167130062790700) (lf 1130534360165761072) (lf 167130062790700) (lf 167130062790700)) (lf 123160269340878) (lf 94567329153068) (lf 864791192066850870))) (node (node (node (lf 14027202705) (lf 105561572802624) (lf 14027202705) (lf 14027202705)) (node (lf 12953559213) (lf 6789167508031340363788) (lf 12953559213) (lf 12953559213)) (lf 2056371) (lf 105563317403712)) (node (node (lf 86871821664394) (lf 117655798071382) (lf 86871821664394) (lf 86871821664394)) (node (lf 1663051) (lf 84668301180954) (lf 1663051) (lf 1663051)) (lf 3440941) (lf 1008892086894460956)) (node (node (lf 828759099600830600) (lf 16845553696) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117112149942421) (lf 999900278654959672) (lf 117112149942421) (lf 117112149942421)) (lf 3441003) (lf 864790091213045812)) (node (node (lf 12953460881) (lf 792710509358350348) (lf 12953460881) (lf 12953460881)) (lf 15101313232) (lf 128652189450298) (lf 963870384271835190))))) (node (node (node (node (node (lf 1597573) (lf 100063612010550) (lf 1597573) (lf 1597573)) (node (lf 12282405043) (lf 81372987981844) (lf 12282405043) (lf 12282405043)) (lf 7181492323) (lf 105562445135936)) (node (node (lf 14161191059) (lf 105561572966464) (lf 14161191059) (lf 14161191059)) (node (lf 864795044384964764) (lf 891809492638236684) (lf 864795044384964764) (lf 864795044384964764)) (lf 2007253) (lf 116558433779784)) (node (node (lf 18143888187405) (lf 8053882970) (lf 18143888187405) (lf 18143888187405)) (node (lf 927853687049044106) (lf 828753601236500506) (lf 927853687049044106) (lf 927853687049044106)) (lf 3244337) (lf 1053928082765594652)) (node (node (lf 129204361732267) (lf 138001058545720) (lf 129204361732267) (lf 129204361732267)) (node (lf 9003002017000365523092) (lf 936857586895552574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3359091) (lf 963869282075738164))) (node (node (node (lf 13221666949) (lf 6040387642) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759972) (lf 93467615887402) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9224444023324234498250) (lf 9329164378)) (node (node (lf 117108525703317) (lf 123153758814280) (lf 117108525703317) (lf 117108525703317)) (node (lf 35738356162593) (lf 747682210471165972) (lf 35738356162593) (lf 35738356162593)) (lf 2056429) (lf 117657945456726)) (node (node (lf 53330676293661) (lf 128651317035108) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724033677) (lf 101160975794208) (lf 114912724033677) (lf 114912724033677)) (lf 3506491) (lf 864785694911365164)) (node (node (lf 97318390292645) (lf 1130534358689366042) (lf 97318390292645) (lf 97318390292645)) (lf 66526426882133) (lf 3383707) (lf 1008905280631341108))) (node (node (node (lf 95118293082253) (lf 128650914381882) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651925158) (lf 666609716570521612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 131407344681134) (lf 864776900563173404)) (node (node (lf 100615985504407) (lf 1008918475173527628) (lf 100615985504407) (lf 100615985504407)) (node (lf 15235342531) (lf 828753600833847316) (lf 15235342531) (lf 15235342531)) (lf 1040481) (lf 128653061980266)) (node (node (lf 12148056227) (lf 138000118906922) (lf 12148056227) (lf 12148056227)) (node (lf 1712209) (lf 882795692824231972) (lf 1712209) (lf 1712209)) (lf 3342673) (lf 94566053789740)) (node (node (lf 16040468655) (lf 138002266636362) (lf 16040468655) (lf 16040468655)) (lf 15101304989) (lf 954848892238331932) (lf 1053942375476838454))) (node (node (node (lf 1433739) (lf 954868680830386240) (lf 1433739) (lf 1433739)) (node (lf 12416639129) (lf 855760899175350284) (lf 12416639129) (lf 12416639129)) (lf 1666396739890462770) (lf 98966248079412)) (node (node (lf 828746454143238280) (lf 116556286427220) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 116561924366468) (lf 792727002972291114) (lf 116561924366468) (lf 116561924366468)) (lf 3375389) (lf 864776898415689756)) (node (node (lf 1515687) (lf 137999850504204) (lf 1515687) (lf 1515687)) (node (lf 14295916691) (lf 855777393594843178) (lf 14295916691) (lf 14295916691)) (lf 3375461) (lf 819754096281436212)) (node (node (lf 12953460911) (lf 134702523154488) (lf 12953460911) (lf 12953460911)) (lf 122609909481630) (lf 98965375615028) (lf 100064014434358)))) (node (node (node (node (lf 1335443) (lf 1053942376416755766) (lf 1335443) (lf 1335443)) (node (lf 12282388627) (lf 10067443800) (lf 12282388627) (lf 12282388627)) (lf 195719848542276) (lf 105562445381696)) (node (node (lf 7748434236364146507923) (lf 1008922871206674504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 828739303156154380) (lf 69823350956087) (lf 69823350956087)) (lf 8121147479) (lf 10201530440)) (node (node (lf 86322065875085) (lf 128650914381914) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053955576127045770) (lf 7010591495007622332442) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3391797) (lf 810742499382820908)) (node (node (lf 8633859947400709554314) (lf 138002266505290) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 122609976631447) (lf 3506547) (lf 7822338320538517733428))) (node (node (node (lf 10268844169) (lf 112158239719482) (lf 10268844169) (lf 10268844169)) (node (lf 9002857885867424645268) (lf 108864402948158) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9224444022773874507946) (lf 123154631475296)) (node (node (lf 99516339626117) (lf 8456552520) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115557171377) (lf 7010456383720266088468) (lf 106115557171377) (lf 106115557171377)) (lf 2007261) (lf 117657945702486)) (node (node (lf 1297089473536073756) (lf 8456700006) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 8707854107422429315212) (lf 13288276000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3227973) (lf 94566456295468)) (node (node (lf 97318390243469) (lf 16442392608) (lf 97318390243469) (lf 97318390243469)) (lf 53332287332425) (lf 94568201674796) (lf 98964100399156))) (node (node (node (lf 112711552835717) (lf 954868679756546112) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 792716007184924684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040730801) (lf 94568201125932)) (node (node (lf 819742003801809042) (lf 112158642585676) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1613893) (lf 792714904183635988) (lf 1613893) (lf 1613893)) (lf 794689) (lf 774704905868115996)) (node (node (lf 99517413499013) (lf 138001058431032) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027448525) (lf 909828290939273272) (lf 14027448525) (lf 14027448525)) (lf 3473749) (lf 94566053871660)) (node (node (lf 12819226791) (lf 1130504672948715562) (lf 12819226791) (lf 12819226791)) (lf 1826911) (lf 85771236081692) (lf 7822284278442500816950))) (node (node (node (lf 1695919) (lf 963875881427320896) (lf 1695919) (lf 1695919)) (node (lf 12953526425) (lf 7231862344203410636812) (lf 12953526425) (lf 12953526425)) (lf 2007219) (lf 100065759494198)) (node (node (lf 50031738724379) (lf 116556689244244) (lf 50031738724379) (lf 50031738724379)) (node (lf 14362927298) (lf 104463671689278) (lf 14362927298) (lf 14362927298)) (lf 3522845) (lf 918820092602056732)) (node (node (lf 1450149) (lf 1103466581033435156) (lf 1450149) (lf 1450149)) (node (lf 1744981) (lf 7231979457584931782704) (lf 1744981) (lf 1744981)) (lf 3506533) (lf 98964502691892)) (node (node (lf 1450157) (lf 16443293784) (lf 1450157) (lf 1450157)) (lf 53332689952801) (lf 100064886997046) (lf 918834387595395126)))) (node (node (node (node (lf 9463472261) (lf 105559156588602) (lf 9463472261) (lf 9463472261)) (node (lf 31339638464533) (lf 855768600723046426) (lf 31339638464533) (lf 31339638464533)) (lf 1612353545167495266) (lf 123158993305676)) (node (node (lf 86321931657363) (lf 1008923970718318664) (lf 86321931657363) (lf 86321931657363)) (node (lf 864796144030826654) (lf 7453367388276404027404) (lf 864796144030826654) (lf 864796144030826654)) (lf 8523800631) (lf 112160387563596)) (node (node (lf 990895282651873420) (lf 123153758847072) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 42336231399437) (lf 7453340374375221149722) (lf 42336231399437) (lf 42336231399437)) (lf 3522869) (lf 1053936877918699564)) (node (node (lf 1417261) (lf 1130493676758532122) (lf 1417261) (lf 1417261)) (lf 1108007568553951430) (lf 3408249) (lf 8265096207105371308084))) (node (node (node (lf 1400971) (lf 8053801018) (lf 1400971) (lf 1400971)) (node (lf 105015777091751) (lf 114362497957968) (lf 105015777091751) (lf 105015777091751)) (lf 1941709) (lf 128652189565034)) (node (node (lf 6641530511650192507012) (lf 8265096220299510841420) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115624272048) (lf 738671705165398036) (lf 106115624272048) (lf 106115624272048)) (lf 1810621) (lf 10201530458)) (node (node (lf 15235063971) (lf 16442900616) (lf 15235063971) (lf 15235063971)) (node (lf 14966989007) (lf 828753601907589156) (lf 14966989007) (lf 14966989007)) (lf 3490121) (lf 8265096202707324796972)) (node (node (lf 8707709976289488486564) (lf 134701180977188) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12691900407449987498068) (lf 105563317952576) (lf 98964503199796))) (node (node (node (lf 7527046280383705464964) (lf 105561169920064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 66524816023607) (lf 6493947545257412608012) (lf 66524816023607) (lf 66524816023607)) (lf 1712305) (lf 94568201568300)) (node (node (lf 963870386419851410) (lf 963886875201421396) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 55531042086981) (lf 108861583982612) (lf 55531042086981) (lf 55531042086981)) (lf 3383707) (lf 810733703289798684)) (node (node (lf 100067236438178) (lf 16442785880) (lf 100067236438178) (lf 100067236438178)) (node (lf 15101206673) (lf 882809991709884478) (lf 15101206673) (lf 15101206673)) (lf 3490135) (lf 1053936878858616876)) (node (node (lf 1450033) (lf 1130514568956166192) (lf 1450033) (lf 1450033)) (lf 69825364451415) (lf 1053936880133685292) (lf 864791190724673590))) (node (node (node (lf 14026940557) (lf 1008911877701107776) (lf 14026940557) (lf 14026940557)) (node (lf 1414164371814629402) (lf 8191093036038052151308) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 2023603) (lf 116558433779770)) (node (node (lf 711654513434574986) (lf 1008923972731666518) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1477229061658452036) (lf 828746997589868570) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 3293473) (lf 963856090620674076)) (node (node (lf 1515697) (lf 134700107235348) (lf 1515697) (lf 1515697)) (node (lf 1531272257522515988) (lf 999895880608448560) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3457383) (lf 7896071253637961613364)) (node (node (lf 12953460881) (lf 666609719791747084) (lf 12953460881) (lf 12953460881)) (lf 123709958095056) (lf 12885426234) (lf 954863184614424630)))) (node (node (node (node (lf 10000375941) (lf 1053947873035026490) (lf 10000375941) (lf 10000375941)) (node (lf 1387139475112755220) (lf 765702105733611556) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1630363545429098538) (lf 116557561659476)) (node (node (lf 117108525670547) (lf 8053801032) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015575691422) (lf 8191264172823892541452) (lf 105015575691422) (lf 105015575691422)) (lf 8121147449) (lf 1008922874964869204)) (node (node (lf 14966579355) (lf 1053965466563592288) (lf 14966579355) (lf 14966579355)) (node (lf 1495239061920055308) (lf 101166210285600) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3359035) (lf 7822284272944942678060)) (node (node (lf 26941055082509) (lf 1130504671874973722) (lf 26941055082509) (lf 26941055082509)) (lf 1108007568553853078) (lf 3539321) (lf 963869284357554228))) (node (node (node (lf 147337511141389) (lf 8053882938) (lf 147337511141389) (lf 147337511141389)) (node (lf 105015642742935) (lf 6051198665889813790732) (lf 105015642742935) (lf 105015642742935)) (lf 69826438324327) (lf 774704908015599644)) (node (node (lf 7822230220957683957892) (lf 112158239834188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14161584323) (lf 81369766297620) (lf 14161584323) (lf 14161584323)) (lf 8523604031) (lf 10201530468)) (node (node (lf 8338730055520019054755) (lf 16845439008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714443) (lf 891809494248849444) (lf 16040714443) (lf 16040714443)) (lf 3490125) (lf 954857687458938924)) (node (node (lf 8707709976289488437388) (lf 134702523793464) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1558297154224209946) (lf 810733704162213916) (lf 100061598400566))) (node (node (node (lf 1302673) (lf 918839885153534016) (lf 1302673) (lf 1302673)) (node (lf 12416639157) (lf 693631314334793740) (lf 12416639157) (lf 12416639157)) (lf 974899) (lf 963869286505037876)) (node (node (lf 101715094446217) (lf 116556688998484) (lf 101715094446217) (lf 101715094446217)) (node (lf 116561924366530) (lf 765702106673135652) (lf 116561924366530) (lf 116561924366530)) (lf 3326221) (lf 819740902544556060)) (node (node (lf 1368229) (lf 138004682309742) (lf 1368229) (lf 1368229)) (node (lf 6107603027) (lf 792726998811541546) (lf 6107603027) (lf 6107603027)) (lf 3473755) (lf 7896026217641687826484)) (node (node (lf 20401618993) (lf 1103489673193881656) (lf 20401618993) (lf 20401618993)) (lf 1008928926440472734) (lf 819754097556504628) (lf 864791192469504054))) (node (node (node (lf 936845489248239752) (lf 105561170165824) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953559197) (lf 891806194103304204) (lf 12953559197) (lf 12953559197)) (lf 1859795) (lf 963875883574804544)) (node (node (lf 1286173) (lf 117656200724566) (lf 1286173) (lf 1286173)) (node (lf 58829979623499) (lf 6272631660065350516762) (lf 58829979623499) (lf 58829979623499)) (lf 3457325) (lf 85769960849436)) (node (node (lf 1400875) (lf 137999716368420) (lf 1400875) (lf 1400875)) (node (lf 121510330671253) (lf 891820491110121534) (lf 121510330671253) (lf 121510330671253)) (lf 3457387) (lf 864790091347263540)) (node (node (lf 1466419) (lf 76974941470732) (lf 1466419) (lf 1466419)) (lf 15101296848) (lf 9329115194) (lf 100063611928630))))))
set_option maxRecDepth 524288 in
private def p22065 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4c22c44f98242092a269cbb709560474269423988fa11c431c8bb7047225ec6078997023a3034125829d02c613e24bdc639176e25ec090829f047e266211cc639176e258411c811d12f52f0e10182188c7318e4608499b898a1eca4cbcbb7023a0a7a441c1f9057118e60cb84a511062f0c148863917f6265c4cd4bfb894a18e40cb8c0f1306064c0c8800f00d62fba5e1c883051212ac23e8471094a2fec1468c151786303c60d4bfb91060a245fd8c0f178530562528c1504c6142a60ac4a5182a20425e1c197094a266c01b8997832604e44cc48838512220c5e18c1f051a265c0b9899702de265c255847d08e2129415887db02be091a4cbc47d08e2265c0cc899d02ee308425584a51831307e14484a51022307c4cb8199133a05dc23e84711843058c1234c1f851212ac23e8471094a05cc123899f02b2267415882a311092f0e44184a505220a2c4428bc302e60a2425582b102b226625e1c47d094a265c5e187b50286249a441c289094a220c148828b110a307c25581770569307e25582b2983b05ac15a491f8996247a441cc0f05122fec1468c0f095611f423884a51106306e1248c198fb6305e0fc82b09107303c5fd84a511063056262880e9107129413184c511052fee23e8471094a2044124826317f62212609c12112f530464d08989181f046c07e4bb783a6071402144f9823a12ac27c81d3176d303608e84ab03ae010c0e984d2980f0814148827697532ea449d4c019802301a605c33900e130261a283e2980f075c02184ab05722fb211cc12104720a7a2e9c0730ba5301604185da980703bc4b34c0197ea074c252896117ff01b422349b1824226c25fac1d7008526c611c80ce92cf080c4b34987899a1c9a4b3c21917be09da28fc5a70a3d258614e85d584c60a7a2d1c06d053d142e44184c51109076e27d850503b5010e11b8981095604844b084f9046e129c25289b10baa271c01c84590a160ccc4b3830b03360c440ed8987008513662d184d88bab048407e8237133217544d88121046e106c2528bf5139613444e24bfd89922fee266893097f313144234bf788222fce2338bf30acd2fd61dc84bb122126c611b89ba934f008402944d1868213424b6c50b08b125860e5829d053e08e415c45d38066005c029450b866600cc25289a689f308dc4de44d187260f9a11bc5d512da13e44e989b1095608dc15c8299047e174c4b0819b0a1508de4e989b1039e08dc0b28299053e0a84090894b12c2066c268496d89f2274c4d881cf17ea08dc4b6829e97eb12ac15c8299047e260a4c3c4d90a0b168c282497f80720ccc03845d389560ae414c823f1309142e4be89870552134227cc15f0ba507760ee84d589aa142a268c4a503b2140c2688983131a13e45e281850836263a2e9c1cf09562fdc090897f024226140e780330d9a25b409084ab094e06dc0cc816709560ae44be89870552174a4b6c12113051b362528bf88bab12ac25384a50baa1b340198bf5139a073c4b681b717f304e40ca496d8baa25b40f6829897ef0a7c14e823705712fd60ba895e93eb073c12544d3853e27d414e4129825213c426984d9007d138e2d184e28d9b17544e981c517ea1b3414e4bf58baa07b44e9c4ab094e12944dcc1bb037e00dc0e58133032917562ea86cd8242264a2eac5d50d9a25b64b6899281f300d407c46cd89560a6414f81c5057117562ea89dd055a0a6411c89928bab26c44e985d5033226e40b8895e8bb704745f745d58baa1b342ed4bf38b4e161a5dbc29f13eb098c15c49b1894a25e601b89788d9b264c36689b1039e27324d8c96d053d269e191830a92db08fc4e6474180722eda366c4ab0952129423d847100be01940368125024204744fa89a713620f5c1e983b912da27cc5e2830b07421b343a0811706460fea2bdc5a50af525e60e5819081fb00d404480fc92db03fc080810312f225b400f805297e3017c030829e97df00d407e429b86820fda14cc29b00d60a625f6c4a503a6111c036829c97bf2f7c28f4bd384fe2f4a5f5c02f01d12fa6064824a8a1f16942874be589122f925f3c49907192f96103822897c704dc00a45198b4e14625f0c48706c60f2c053838297bf169c286458b86be0dda2adc58b08cd15362cc854c89af135c2ad83ba97bb0ef413b85618ac215942934bdb8a922f662d3855a97af0d5c1ff45558b4e1552288c4e903fb166428841eb83fa07ac0384bd5801e00442064bd3879a012408b4bd184fe12e25e7c1cb03192f361d28bcb86ba0dd25b9ca99033e2dca5e4c133035606325e3c223010a02da1cfc2c3073d2f1601c833b05860c3a5e1c48904d209ec1134bc1810202da5dfc05f00c60f8a5dec34102460e4c1ef4bbb84fa12e25dcc069002904de09a813709090bae19d82ea976f0cf41874bb5868a01c21b6c08706d92ece1e2832c976311cc23f839a975f020405c4bad878a0cc25d5c4a510910e7e01c833b060d0e661cf847507312ea64aa83b912b92e8e01c82bd17452e9e19a83e185760bb21eec3e100da0f725d2c07b00612e8e1908333060d2e8619a82ea973f0f3414284b8973b0f3425c4b9b827206325ccc5970ad316942b44b9788f611b421d8b95878a12e25c9c48308ea046c08e824887830bfc1e040f7811a03da5c8c36506ce00525c7c1390392055a5c6c3610775) (ReplayFast.packedGroup 6 0xa0c11349f1878a0caa4eec33505d9276e05e83cb022d275e1b1838093a30d7c1dd49cd840e089a4e5c121053d271e09080709387048c06749bd886610b222ac455097103c613980f0937707140928c28931b04944c649ad8172030404282269353110c03849a18102035a4ccc4d909e1264e15f82e2931f090c11e8484931b074c5da44db89c2136a4c2c4310859260e1a082f29303080c13a497d863201024b0c3c90705257e1f8812a8b4f0cd41ac45a188a212e22ccc06100be0a722c9c01305c116461b980948b1310b420581508b0f0f2425c4585826e05422c1c073002e00c20edc1210373020406741b5837212d40da418583b606122abc5570b1d160615d82e28a3310d40dd42bf85820afc242424d8a321432122c24508ee09322b5c0070b11156e2cc855a8a37166428d45658b3215aa2acc5930ab114762c9851c89c3164c270452d8b421602294c52d0a51145e29685168a0314b428044ef8a5a13ba2abc5650aad15462b285508a7f159429f45378aca14da276c56509d915fe2c2857e8aef16142bb453d8b0a14f229ac5850a6915b62c2856c8af3169c2c345738b4e15e22a3c5a70ae514ae29585468a6314ac29844f58b0613d2233c59108cd163e2c784668b1b163423345878b0e119a4aecbb712c1251e01b8bce928b00945e3493f806e2f22183c039060d016e019805a80af00cc02b422b891208aa116c48904590c2601c8308861b00e41864429894a10a20cac0370329063601b818c831f00dc0c74191806e064249cc0371735064e01b81928707121c1c1442d894a10b202ac03300a9014e019805280b300cc02c4389890e0e221c2c48707090e062438380870f121c1c3442b894a10aa217c4a5085d109e252842684531224114422f891208ba113c489044d03de01a80f681eb00d407a40fb806a03ea3edc0db0fb50bae16182ea903f102400a44ff8b0a13fa089c27d036d044608984b702211c4621d81b68a0b0a9c0ec44fb8a0a13ea306c43b065517de15d82e08b13004c0a844a7894e303c4c784a701da304425385f70c1a12ac1588711181e25f44c282a70b111c4638884a6902f067c01f460d8c1a129a3dfc95502ca271a306c17b0c191c4660789808c1b303c49c45898e2e1294306898d0b12260a2fbc4a701da26743888161133a1c5c4aa8947089a106c4af44a7894e17dc0b4893a85cb004c17245f7894e17dc0b489508bef12ac49f82b5094e1c5c25285f713ae26b44e882a704e6208c40f8817132627cc21f881c8bef129c49f84ab056a05a438b894b0f7e264c2fb493f894e2514253893f089a129c0b0871712be26844a3494582c2254249fc16112a916261a18c14894f129c4cc44d182461342260c01d1749129e4e189c7127e129c0918980894f12ac4ce82b5094e13044a589dd0b12276a49fc9c7133a26f426089c509a22602260c4ab133a0ad425384c1139a16244e544c192be24fc5d4895d054e130443a458988fa11c41dc84c11856162412780dd0d7117de252895f128e24fc20d82731835129e4ce84a50bee07345ff84a70956129401b81cd0322065409981bf128a01cc03883431389205e40b8823095227c41e983f9103117de4ce84ab056a26ec4de89a904e60a9c2fb47bf928e252c49f8ba904e61efa615c4ab08fa11c412382b10b1130a603e8c27866e01c2612c1e900e126760bc894493270d1460a49839326106c4c147bf854e205a2c4c7bf133915d620b85890ae90c2e01c830a9847074c2234c21847e0a7a60fc4a5061f00e418741c3838601c260dc2a7103d30562528c1498330cdc1f34c1583a2111a609c1cd088d2fee0b18458934f00dc25281cd032a004c19f830e934309cc252841b097a21222d2c1f9056916262d2858908cd1efe3df828b051e20e24cec7d310ea0a4440b4989904625ee26288208f7f200414687be90230484123452f8b2614ba3edc08113611c5e01b87168f8f132c4534759838a0a72391cbef0106046238bc4a50e2d14862d28520835f00cc03a81af134d1c5e09c81c903291b3648f89308a9716942a545d78406086a269c20304ed08e611c871109a61c8c6078989181e12ac3e387590bae12ac23e8471094e093c12481550d9a056c13181b70e2d1f1e2eb84ab08fa11c425382a10e2e1f1c127824902aa1b344bd47c7854212943e3472389a612944d0872310220a843e3c7db0f8e2eaa408c4ab0e22134c4d087230eb30ad42528bfa8e4720440aa89988e2f129438b8759051a1c8a408c4d30e2208e44cc89a10bae12ac25286cd1022267438b8759051a1c8c13182b0933b12ac253815f036d20464ce89a10956129c2528811036e056c4cf82b105462fee3ed881e9023129440887168baf12ac25384a5006e00cc0dd85d689a71c442698c01133925ee0ad81b68e2308e43888bb712f62fea606c16101d12fee0fc82390e222edc609829c97f3058c125471197f211f42388bfb13421c440f687db02ee3082388cbfb13422fe423e8471094a1d6414682910e461c441318c2090231d6414887108fb712943ed828b052222123edc4a510220a343ed4bfb82ee303c25582b308fa11c41248bf9094a2fec3ed8885052226225fdc47d08e209245fc84a513120a34145881097f312940f7871692f704740fc829c8f8f0a3c3e34239847212945fc8baa8c73)) (q (ReplayFast.packedGroup 6 0x65c019800b006a17142e585f302d616c40a885bb0286294a2e5c26f04d2002400080b70b8a019c03280330b9517d655b8103147d172e139829f0b9505ae0cd819d020e2bd40b58af08be700cc01a8a3d03360674555816b154917be01c803306a60cb22f6c4050821171601b85c50bda040c0828ab88bdb171401980371486040453145eb80ce019401c829f094d0a5e0198037006a03bc01e829714ae066452a45e9880a060420f45e5880a06042f1c2ff0841170e1bb821b0b7f145c2a9456380660024000803513b6044214bc033006e00d45298aff03362c02126c06700ca170c12682970ac60a7c0048065019e00d42e785e30b7e036450b45e381de18922f0c62d098e18f22efc60f099218f22b1c5c3052e158a2e4c439037517062bf85248ac717cc148863c852f170c2b185c1052d171e2b6840e8b830a2425b800900ca033c2e0826f056517160198037006a29545798107155117062f085f5051a17aa14bc24d0ba20a5c2b1806500ce0a7c0048065019e16fc25b80db05650a5e592824d0b8a019403382970ac609342e185c1092208140048065019e00e4019803501de296c58b82770a46146c2a6823304ae177c2e483c3078a171c302860301220d7c18b83788b9300cc01a8a5b0c122be40838aaf015a329c302456380ca09342e18067151a158c2e4829f0bde328c2dfc0330b7e172e5228abb020a299a2e0c4cd0c0d158e0328a8d049a170c0338033006a158c14b85c70b8217ac07785f5051a172a2e3c5c70bc30a2c14886108b8f171407785bf806600d42e5456380ca002406b8a8d189e09342e180670b7e0fe41e7829f0bc2174407785630b8d174626285d08ac700cc01a80ef0ac6188414885cb99362be22b1c0ef06be0ecc1de85630a52301c30a45bf80ca002406b8a8d189e09342e185bf0b8217b407785c68b7f019400480d7189e033c01a85bf01ba09ac5a180ef099618742f280931405171e0198035194a2ad22dfc0eb19520a2415b82b304f6172c2f185c70b7e17a22f1c03501de2ab412a85e3076205845844aad806600d457b8a59020e2ab22e5c0350b9618742f280ef012609545564ca981d6124410284cb0b9603bc13b85230a3608cc12a8ca90bc916fe12a85bf195309ec117816d057131362448c4c994f00cc01a835f07620ddc652cafd020e297a546c06500ce0a7c5464ca38522189a546ca8d00ca002406780db193d2d0e26585ca951b019400480cf01b609345468b25899a17aa546ca8d0b8b13342e24a8d964a2d0a2fdc0090002122424380be8be32c645958103152517a61d885fa849b002403280cf151a17a465185e90012019406785c300ce00cc01a8289052e09fc5b181110122029412684cb0be1093612684cb0bc90936248820504aa086c126823299472d8464cc27f056517b62f683b10be12d8e0198035078e045a5b0c4cd1687131430845e1898a17d22efc5e10bd609642ef45e184ae09542f045fb806e00d45898b6304e62de22f4c00900ca033c54685c300ce17a425a828504fe0a0c14b85fa951b00cc01a80db022117ee01c8033000200dc2f9860f0bb2179c145825316c22a340c0819d0c6e16245a145e98b86002403280cf01ae2f8401980350222045c04880a501b60f3430c86250be6187c2f385e904a6220c30745e986be175c28a855106f20b5c31845c38bfe17a42e18033006a326408b83c70bf532662f485c304fe32622f4c06500ce0a7c2f44ca1896e0ae264eca8f02062c9a2f4cc9d0bd2327e0fc82b68bf7132c2fd4c9d8bfe002403280cf04de326264dcaaf020e296a522c1010206291264cc4cd0bf1325e0828a6a8bd317fc2fc85e900ca019c14b8b258066095c64c8c97151a040c5924c99806a2c3c64bc28b051e18021c6c45b08c20e3264ac0c906c60e041cd839d19270d041f0413b827604f42424b2998be0a1402a4b159652040c58a4c91815208ba647c34305e132360e081a702660632645c01b0061322626284cd11010e461b48391058e1212643c3c718570d8c6154c85880a104a641c54d0af9320620d818498ff009405e44418836110263ec037039601c2631c433085113ee01480148307076427d81828237046c04480d686770cec6314c7b840e0a0c1144c79823a072c14b44eb807a0c7c275810c98ef0f34028811898eb0ae4639c9bb07fd31c6201841098df151c2b34bf788062fda636c3c707f131ae052822898d30f0c25c4c6787860e02060c08301e902ee06080030175319621884b898c70b0c1764c61881e31162b2857c85cf311418e42df85be001c1734c5f80ee015a62ec5170431316e2af853d063931662a58569081e11841ba4c578896109a62ac49b0741314e24d824898a30d8c1c24c4f86c60e0a626c27b0971312e103822a98932f7c2eb4c47893603241244c458ae614e2621c49b01920e6a620c1cb053930fe059822c987b029c1c14c3b83e60ad249fc1cb127d30e629e855e986f07cc22c4c35840609e2619c1ed056130c619b8c2f86ae01c2616c405084130ae059838289d714f42754c1b896a12dc1954c1580460152608c30b061e0af45d64bff878e04625e7c01700a92f2608d808901e9266601f899902552f1e07580ce93070aec1c98982830b06640c2481f8816207a5dac40d09092e961e584b897370b1c162848493e7) (q (ReplayFast.packedGroup 6 0x3666231821c9b2f240c26389129b2b007c03a80529b270f5c1e988f49b2309543374d8f898a1b5a5cccb990945363615e802705c1362e430803d0e4d362616783808e27094c3894d87805200941c34c37887230da6c2c1ef037d18161ae82d5147e18142b74d8386be0d74478415782ae05f248bc4cb122d360645a8d7f898e229269ecce51a79285e50b8d429afb24a4264887a9af70ccc6bd491d899a2182366c6cd098a24726bdc353061535e6082831c9aef0fdc6944d7585aa024c6a68c849a9335242b74d7383f235c613782b89adf1e4c26287909adb080410c4d3f8dfa34fa6b5ca3f0ee130960fd8c249ad30c7430e84129acf0c7430e8a3c9acb0d1c21e84589ac7008402d4d6183f21162165c6d7098a1b52164c2c90595357e3ad84c70e953576203843f083933962658ce49ab713143d64d59828600f40d146fd89961bf26abc5170439355616b8a3c91a7080410e48c5918a131c4694d539252131c48a4d51804201526a7c5f30439350e6a18d0f899a343a6a6c56f0ae2145c2a8846588ca08726a5c1ef036d119623283789a9315441bd4d47891e21c2674cce9098e132c4774d4585ae103a48ec4c71239350e38584c90dcd350642f84c911a534fe38584c70df534f63db84c70f4d341e1998d0686130ccc1844d3b85ae2f2a69cc1d308b134de0f784589a4309f46904d358aca3212699c30f06660cc266bc039002a02dc66b4d31857a0e02697c263048915f62be8d2d8aca28f2488c91109921314439491190ea13344894239922203bc11c4cf781de30d25fecbfd099233da5fec86b099a23ba067c06d019d266e1e2899a8a172ff42854d299a5234ae26584cd098a21e2694cd290992133c4904d29910e131c43b4d259a4a349e2668cda9a4b1edc26487809a2f01ac0368d169a47047414e4d2183da06fa68fc369002934761bc8d1b8aa215ba68cc33f039a345e0ca8013061d34562cb850f0a96086c23283769a27024c326488d87560ed44464d1186d61212622c405188a28fa687c4c50dd134361b580cb18a9342e23484b89a130d3c683c33f08b1035606a80e883e307c40df4d05899213344254bdf986a2f7c5e14c45988a1082670cce10f5213243bd4d038a9a0de2680c2d5179933fe12a85b093370d4c1fd47b593361ed267ec83d098a20ea67dc3af076222a267cc5170bad087e10f837a99ef13144344cf58f3a13143cd4cf3898a21f2678c1f319e104e609c81c9032933c613e82b499df020c05f43a3875e0ec41d1889a99db0ebc1d1868899d71bcc26286f099d3238c26288e48dfb131437e4ce78f4e339626287a899c713143334ce1899e337266fc3af07621e2a66ec78119b713143c14a8d878e2a325e3c123178d18861698620948b121c5224c6b850631aa301c3c50c052abe0908aae965301dc5944cd981f6004425280f900da0c3c08e84a6811b047c04649db814a276a07bc11f01ed24e60e4893899af0af41c34cd585c20e02669c34519a307340384ccf867a0c2a666c14303452686241824a81ab03544d080ea999701dc02c4cc9868a331e09283e2998b009405f4c978bce18c42e7861901260b5c4ba4a5f94be325c57e4cc387860e0a660c499091e125449748af915e0b4c4674cbf91d60b5c466408d811a2fba5e7c073179d32f600c808101b202e265dc11f018132e615d8ba0996f19cc33382550d9532d621984090606109a652c3c7050a3292659c02300a532c600e8030995f0f3408c4cad87920e1a1bac35f06e9297e083810114bd31761e58c4e812b041404a44e589c2139217cc4a318ba0be210fc5530a2e087a5facbf5129532ae1e783f89953050c10f8ca78be6105264ac49b1929329621c84b8994709bc05b4c9b8336067c50f4c77833a28921c6c38d082d318623f847307392c262448b0898bb14dc2ce4c218792313a26dc10709b52ee60a1841489b7010426d8094973b100c2074b4384fa07cc15c45e18bc231c2592c36307392c5e1428c7696130a0c5ce4b018b7e175a2abc4990aae2f9a57fc49b17352be605e80b707960e0257ac007001a004c579cb9107092aee5dc82ec95730d0c1764aaf839e3082556c06300c2111a555c2bd060d2aa61b482cb85961212546c285022e2ffc0418bee94cf15fc2af4a638ae6143252dc5170b3e128a52bc6630c92024c3504a4987fe0d4c1704a4586c6126c2424a4386ca0b8251fc2d5147b101420745c389360e6a22ec45d08be170a50bc3c707f5276e1308c7a8c7b0b4c207462f85aa3162310c403081e0c6c30ec53f0add186e2028c610839185620284110bc331742b845af8b5e17162e285fe8b5f17842e585af0bb2173c2ee824d006600d430c803d0c4a03bc52445e18b5e1782308c431088d17be0eb81a48bbb0f142f745af82d6177426586070b5e1744262862f049a13142f786270c3603bc01980350c21180e01c8033001a000421986028c2300f45244609898a18ba2d7c4b70b5d181e13f88828b1f163c302c55106e916be0b5806700ca07e414f82b082d705ac2e4826f0b5d177626285dc8bdf10dc2f7460385c60cba300c4110be715b428945c984fa00cc01b81f30b9116c6100821a82d705ac2d845cb84fe2d8a2e2c4c50c0116c613785b48ac70f0c627416b84de09a40b5827f0ac505ae13785ad001209bc0008269016e) (ReplayFast.packedGroup 6 0x1eba613c07b039304946134191806e0724038413d8322063409e84269cf701dc199832300aa001c1834bd187962f4207ac27f01e939e610185789cef37440a0817f036d387609d81949a330a0c70e426984f609a261ec3cb187910962128d189ceb0f0c1ff4e73803200c2738c2810292089a737c0930bad39b614084b89cd7032407341e3837e06f40f1819483e3011c0f84e69806600e41974e5d867627741954d1181960e7471c839a8fa7389c68847799cba1f7c12a87828ec31d843e987789ccf030c12547d384aa1f4a3b0c25904ae1d82732c813110e094c3db4e5f80e6015a5b8ce5f1a490a8e1518b7105522caa731c4c510c939860c089809cbf131426682550fbd1d8e3ea87628fc31e5c42982530fc1397612b82590ed11946328875c9c17120423982489c0f381c2628e0a9bfb122c6fe4e5b87660e9c44e4e5984fe2ffa72bc35f06f12d062648b4117f919a614686689c9b049414e4803805e01fa3f0c7e1100538de1b38bee9b73046408b808318fd23c66c988f11205300671b888696bf126c6dc48ff998223fa0f2c1bd037e07940ca4b5b814e0fe4088808d07052d0642b83a510dd06860c081a090c7218c1d383b310a12ce626284cd0d09252e600894a94fb2d6c59c819f14f92cf601c8e4c94eb29d45af8a89033a2d0253aca750332067c5414a7594ea066c59e4e559296300425341c183820642391c723022d394e0e0818c9ca3060413a4dbb80be36ea727c1330325272e07480c91395393615e80149c970af468383069c5301d47144e4983e606dc15a8e4783960652722c4c5112d390e3d9870c9c83004c0078bef0bb601b471fcc1f094d1fce1258247024203423f0c7f3076a1f826eac05f1ba937f66608dfc9c7b0d4c62f4e3b961a0a9c57e4e3986820bb2718ce310eb538de425828b1025388e1cc83a28fc7341c18547e18fc21f8c1d887e49c3338647114e3585762aea6d6c823030222125e3cbc701c10eae1d58dac9c67092c04584848f671db40c087b29c6324c40c0884a9a23126c6884e2f885a11140c6409d813a0052716c72b07621ca2715c20904160052713c20d1c4d38a655684588e971cb43a583af0e79389e10780149c4b0cdc1ac4bed97da129a343c68707621a2a711c82105221f72478c3d511e13886423843f10852f9e059822e96db126c1b5820f09092c8e1b083d717cd225e5b68b23112d2fa624d8be89c3f03241224e1d814a08ba676c483048d219634286cb04b2199a401c8030fed214e429885710d20ebc43b485390ca0ecc1d8885296db22d447783af12412c8e1d983b1114d1ace5bc8b6d054e2c9a151c2a3054a2c8a354c28b0cf51a9e35386b307ae1aa234dcced0d35386e35c83d10d611f3e40a82910f9d3866147828d0f91385e0668c549c2b021404384849c2710d425284b88f83080c10087c091ff123447f4e11886a0a142528e0f878e12e2706c435094a0f1c5dd4e0b8d4a1a441d286b09c1321641d688709c0f381c35148e586a60ffa328c8e504aa1d72327c6510766193a431c84f075a218a703c68f074a1aba653cca7043138161ce89c3072d380e6f987269c03101431e4dff86a20f9a6e3cdc7078137f624988fc9bf713243db4df98ea6050c3d74df785760bba20ec405083937d62cb84a284d309a44414df3840237326f8cddd044d364616b8d909bdf1c94264875a9bdb22d45b9c4c910ad2d1e5b98b469b9f373c0d24deb878e0ffa6eac06307cd364616a888894cf299c1e046639b22198a667cdd50431033e66780ce9bd307ac15c4de7883a299c1df4de585b60e1a6f1c263182d378643982530ffd377e64282ff0ace2f641df4ddd828e053400a4ddb8936099c5f44dd9886e0cc268dcd1b06e915f62be8dd08e87050c3a14c6b84da31aa6e3cdc71909375e6da850c9b130d6c6c44dd58be632121efc33707bd135e26b8566995f1004209404d809a32ba6e9c3cb13ad1a9e1e983d50d4d3746202841e8347050c5dc81a31b9f14042b84dcd828618526e5c3791a3628f218dc2ff063537260a18d6c9b8f2f642b342f397360bca6e2c2d706ea370e68d84149b8324142628d9687c70e6c1ce834107c536c6002800f1b6136fe00f80bc9b7b12641ae858e8d371a6c3434db39b661a2a6ddc06d06b136e61b484849b6f0bf4167832a9b6b2f641de4db3874a1aa234dc3a90d3536c605e81149b5f0b445e64da38266368a6d3c265188d369618d853d8a7a153a66fc35f0781239612c87ce8ef70ec41d9868a8ec71dec12b876291ab2f141cb489791ca0ed444a480390060ebc3f24865912e21923cbc7970f161e9c1d7879a8f2f1e5c66f83b50f091e5e3c483b30f2d225e1da884e8fe71fcc1d987e2911f1aec32ec68f075e1a8a32ccda70cb2197412b8664911b21c45f388808ebb1e6c3ba82570eb91f563ea8da48747223c1d1888d1b5d223e44788971b61223e46a88e3075a223a44bc3a70766225a6d4c691098a1a3a6d3cda71b521a0a6d8c8a5074a23d26d7c8d90752224a60ec48b092212344064689983a0aca1d5c3ab076a1a226d6c68b075a1aa26d5c491091e1f42067cbc50616033c1d04da984b2094c3384da784aa09643354d339a660cba6d2c80304a621da6d1c1c1031d368605381188fab095412c87d49b3f0d0c1794d9d857a0c326cdc1e902f9)))) (q (q (ReplayFast.packedGroup 6 0x8426f3c0a7162d33ee0de807500a933b61408149036d32e626288fa995f13143c64ca38d06326e26486ca98ef2f241cd4c158b9216ba5a0c4c510e127b626288e88cbb0c7c30e841483d3118c10c40fd968203f41b981e9098a2d0407e837303d20ecc34841e9890e197435784af0d7607a41ff848706a60b7c22589ec83d31b2c0f485a589921a0a0f4c43d03d212bc23584ad03f211641fc85a506ae0f6c63e86c3085210fc3634b4181fa121c3528487098a1a8a57bcbf3081d2ac60a185e093670244075475d864e0b7a267c327182903f62588d731562133c2578b41136607a457b807101fa0fe2328c6510eba1fdc129886895ef12bc228c3db07f107a625783d906a20fda07ecab101fa12bc22583fe81fb024425784b1156207a4256845916820f6c55980fd022a0d4c57b825101d62f3c2288d4295ef024457b8ab2989b0fe46ff83fe988713344314b41988613142438b409887121c4808e5b11b52e960e7829c95f704941fc4af789a227840bd89529567038c0bd80e4956334a42588d72936711a4236800d00d20bb41ce80c90499133e26784af17ad245624484870f2e1d2c0a1885391ce33ec48a44cf9566133a37dc3b31561133e017809101d612242438797095e12c426788e3122a0dcc04986fb0232011c02481730e960b7c0a189b2899f121c2588d73099e214a55ec2671cd5228e4518cfb11212ace24384b11ae613344294ab1876a2382557c01d0b0129a6243858094cb1aec26386ca8b4b12c42d24a598cca050c35f4a4789922402353c6a71c361af250ec2ff1bcd2856101818104f1284e24382851749282e2438247049604847198a4501a1282614482748b2700142c94a05803e016a3e9c7d3002927c61b189cd893603241ce49cb87963a324e1c0171cbd26760108c5e932b38fc15e84a692cb0d8c62144d786be101416b840f05fe135a4b1c563078624fe01383808c8f0a441028274825f191c097810515ed209e191801f18bd20961e58386903b097c4e6481786a627c2323c107025d190e323864b04ae190a324c4c50d09190623a8cec8c7f220440e82910fb114260c0882505fe209a26cc33505e111462288995020e258a228c105020225921dbc3b7020a040453443b794ba041c57d41e7948e2ad40818abe83bb2ac40818abc825f29940808a5881ab18c42ec81430bcd025627a8508807f0edc06a81f91caa0edc0ee8095007e0a841f4812f09e213640f38451090e0f0c40b81f9004e31345dd8641142602dc31f800f1d36326c510464188a20f0c2438bbb189a0edc0ee8095007e0a841f4812f09e2136406a81e7102e07e401382cf127e094413780b70c8a19040078bc3031a064c28981cd084e15b46578648927f03a415b80b7001e251a40bc1f9102e282a3edc00d05c111461e1845107fd174626286c083cf0f0c1fc803b03cd08fe2e885ce83cf09fc279811f0e4503561e1809507fe0c846c6403f878602541fc81dd076e00ec15083e9025e13c426c803f0246020401380db1386097405b80fd09e500fe1e183ff07f20204013803f056609fc13d80b7056e048c19b83e7019209340f3403f87860ffc3ed83f901020cdc1be8027090e267413f827b04fa0aac05b80d5127e08fc4e58293039e156400a8137143a205c63b803e93970fe409183ff066e01c44e58dd4847f01742d780c9047d26761e183ff090e28123edc4ab1746129c55787db133a0ae2502c455057113ce13f811689c304ec0c64095876e077401d8e59140a0dbc1f482a1011604bc27984e1012a0f0c1fc8ab3142a2822502c3c3140a0ffa555c33d155528162b18cb9076e281250ac5630786048c1c1836701a128461e183f883bb077475542af85820b820eec487078639d41db80ff02063ab415783f914220a841f481dd194524fe09d894681ab0494121839501a9077607f8cbb02062854096893f03ba13da651c3c301fe121c73a83b702063ab42d04a1185561152157ce75055e2842559c3c307f203dc1c142af87860fe473a8107020603fc1e182af0ac60e0c65c80f715650abe07f8cbb004e121c1e18e75076e03fc0818ead055e0ad413d8ca301022822157c2af08a93ab666c893a942709bc074423f82460a4c11f89c69423115c15b41e783ce30a249fc19b033e284c49f8a109d57330c1db8107020603fc1e183f901ee280a045c563078603ac1fc80e307060994091808b01ad3a9e01e865495d3000c5744ea5840a09da11fc06907cd08ee11f823b056d060e0cc818295d3004417045598026004410882be876f0f0c75282a107d204b427b84d509e615647538c4f01b20e2c1b7826f054207e475583b703be2ba2755c1df15d50ede25083b69d530f0c4724ea787863a941ff83f902f209bc15b812518313a9626083fe8a6314c426f4bc180322f02619c27d18653a8e2c1817c822710e40894ea18102034a74fc0930b613a4e06480e88e673a4c39942e580520b940a84e9d84fe35ca74dc02902a13a667158015013208a274bc09119853a560598c7a9d27131439a4e91867a0c1a747c48308ee0e6a746cb9107013a2e0bf89809d13341c22184269d0f110c2144e85896e0e0a741c295056d39de13d8e769d030dac1ce4e7f84ca0ada73bc25d13992356202856d0afe39dc20847418e8223522b0c561077939f6405887f04a6) (q (ReplayFast.packedGroup 6 0xfa40c180df04e2040409541e187b20f6c0d9818307d2065c12681e104e1037e32280db01be283a322caa301ba281a138cadd01ba286a126c285050209f412680e501d2006403d80bf00120044042807104e2156624d89f50d650936140828504fa065c0648299049a1de42ac8645165515660818d42849b2c9c0f0c103133106ce0c18285050209f425884ab06c6158c5088ee701360f6c26781b301920e5412685591dae28e409d81b503c230a20d9ca110ac632ec56d8ee70ac606cc06f84cf0cb62a3c5d389f105321de43228a928387070c53d465b9dce2e9c2b180df13e209c2322c4c51c3109c614c8aef15da2b743bc82a502061b8414886d883672e9c5064183850a0a040c189630ac602dc040808315b6060c14282811dca09f477384b707fe2e9c77383ff099e158c4b180b701022c9424d865904e232720c1cee5050a0a0405d8ee107b6060c1c98ad7050a03e414081b30c8a03bc58d46458d3a024c3304183850a3b841ed80f9050202ec772827d096e12d40c1829d1882074c1ff81e71cf610ac55181b315b603bc08086b516422cd420d8b3083073b841ed81831dc906ce322865a83070a1407c82810176079c0d681b30362060c56d810115b9060e55f8ab515a62b145658183159d3b9e1b18c669dcb0a1413e8d429dc7133476f4b019602162a770c4b707f13b7e351864b0126199233bc52104f1191632280930ced3b760b18139036916fe1bd85bf1d811f0e2df821c8d531aa43e14e1d88ee11bc23e84831c393b6e26389009db323c44894ed7813602ac00a4ed584de2faa744c4311d1107c613f81f088f311ac23c414f8502053a6f2c3c91bc92f0606c8bc0902f10dc40b411383e6044a079c10101e53b4e1328e829da310e4690496386c6258a267c077099d39261e183889c6710e47244c978912325a717c20f1c65078e13e81e29bc310c47174d09887207925adc3c716b523fe24588fe99a310dc6844be3884e10b41a18cd08ec31d846f087a2947300945f14a3780460af419282e09467047463e49a188ea2682463ca3914660bd451b447988e6120423c88c69933100c1d38c989d9f02b46274ecd8872284a64ccec9179531d61e3827f18ea3262765c0a701d531a62438c689d93171c2a74ec78806105a762c09306f5399604981089b6710442f98ec095bf244c077870a8ef31de4732426184c23a640548be48d3f21ac04986e88d371a6c6d9869e949b0f241c04a4b95be292c5264ec3873a02047024ec18406087275dc9c301c114c616c853100813ae60a185690a1e36666cc84109bd3050c2b4850f03d307a42084ca783d60c8a4c2c81f130917561a281d3194e049475c8ebb04fe00d42ea8de89d7f099415c4ebd83ee0ae275dc1d31c993ae6279829c994f0f1c6644467880612642334ae78406329a1c6c4990aaa151c1c6430f867a0c3a56fc03b14962b7c0cf8ae69d6f001400780b8843f024c10f42a78046264a0c1c2a704e6060a199c333060d2dde08b801f02292dd65ba839316ed34be16b8dca9a3f021c68f416182c234ba75ac26702aa0a4c70f4a5f84da0f0c05685c18706107e241836506ce297a13ac41f0b8209d2759c01f00a9231e5cd82ee8f4f132c46347638ec61e9a3eac8f112411e9e3ea87a6996b004c0c68193039a32d268cc26d1a31373e6e78410921b24342514b95886e2e52758c43902963612632c4a518c926a622289a8995b0b746564eaf840e0984054822a9d57081c1308c469d1b0a1408a4451896e1142745c20704c22fa2486c48b091a2432736c28102922072187c2bd061d39ae0088007016d397e25b82b29cb7047c5f74e1b88ea120c1244a7d830229f2157c431055e109a6c9c203028628540c08ccd020a087269dc4891cd92ede5db829c9a27147c7454c3f850630fa676c3a71a7508b60768c34829f053c05a822c981700545c882db104919d6197867380ee014a334c6690ce60a3c1488674864709fc15a43098646317c0038308948301c400682ec911f0aec55c41c780fa071c6054121911e290206bc12101ad05860b082b69893074c55c8343001a01c24fbc4c51b2513ee15f84fa911f05a44fb477b9892134a343c88f0d0e1dec1da869e908b089c5f2802501711f5e21c81ef19d91f1669e80931a7d18fe31f8845051620323e1c80910fa0a2c42046a98d521f5c148881a8d530a3c14687c28d0b18fc147828d0f8919ce33486a90d0919a63348672980338646004c539abe2b862628a4f89961d32525ca4b033a06645274a4b9496066c5704447888e0b0c55c486990d21b9c0498780956f2adc35246b39c4e314a308c0cd0b850a8e15186b2888f07441a1861103a20d0c223842d058e0bb25cfc01f017d288651081bc94d3008c5344af1857a0b8a335c11f01f119a6334866a956f344c3334aa580f639ca540c7f9106a0a2c4354a6181de2f7252fcddd045529561ae83a706ed17f60c08039006600dc01a803d1502295417f80ef0bf9079e52f81e68c13132c3044a218002002c5104633898a18ca28cc033006e1462510c1ef02a1287e21d8b9e93fb00f418f45af84fa16ba2fac5f5154927ee5308af1020a2ada4fcc9fb143e27e40cc89fc943f066c0ce8a2082d705ac50f4a25807200dc4c24a1f986616ba0b5c26302d527ee4fd8a1f033e2892108c0130022) (ReplayFast.packedGroup 6 0x8ce54982051d4a148c28d8232952703bc4504a89898a1f1a541ca6b098a3a74348499d878e2ffc6528b95133a270c5e383fa94d713145354a7b88720a146a54a6b899a2162533c28500a20f3408b4a6183da3a8c6904999878a266252dc4c50fcd294e26288aa94a3172c63a8c6c94930f1c08a8c0f01c928c609d81928843101429185250aca13fc2bf8413199a0c5c21045e581de0d842f24a278402178250ec48717a1286e13782b6941f0d6c74b45e594ce1792506c0ef1bad281e5c88382922f176c19142a597de13ca059c0b305491b661e580b30db2183c661802914850c9e69a852282230a1448b408d87962d6c61e80a70c1e0ffc1fc8023064e02340884a0380ea016229bc41308c614da4fdc16f08b127d66418378933310ec69d48519996016403a8458909b213467688508b17050c049858b0a9e154c2b685171b3125ee1e288e4834306842f64917887601440de41a1834215c230dc2ff0c3523be144827690af03bc01e8a529027224c6c888a88fb7207c24247d3886e2eb23dcc2db14990276057809c84d709ac13d82b28e5710dc1f446e184fe0ae236cc0b3187e120c1c146d38906330a35ac483070d044608a8b2902211ace1428051087606fa34ec54f0b8f100c2e34661887234ea32dc5670ae2147c28085171b2519161b08a608c7b09ec6b944e1884e10b40e684e08c23046c75d460f87960e222fac4c5122d161e2c385f48c1b2f3c2e983c50c19161e4fd81070202294a2b0c4b10571068628081a08ab300f409045578086265229bcec501261f0a14ec065053904a608181288a232d7c3e943859dae0e12282c3c71d1913de13e82b889e30d5c22c44e3927225e412344d5806e334a20dc40908163b5a1f4c4870b0d07660ec8bb087270ecc1d8872a85ef0a040a4822e85830eac34742a584be31ea14dc2d71a923512139c11f067a2fbc0088c1e849f0cb4659832a849b07842018bf284372aac5d183f683c3100c31e41c387520d841e885568367126425a85670ade151c29b8ec71aca0bda0d4c2d51d920dea00bc27d002e34a20b2ca5b0bad056e1b18c4f13e23b5c15d838081bb389c00a840b1489021600087da802f0a14140827d002e021426680dc81ef0cfc18340dd8122158c69284c911de024c3854085810a005c0b2828b040a0a1414080f71bf6094c10d850d0a3e037475240f7899a005a042c017010a1324266881281bf0f6c3084085810a070c25b8281050a032406581b30ac609f41fc816503520a0414280c9019606cc2b181e0810b02140b2828504fa24440778d42810b126c142828104fa0934592839907b6021424d824d073a09f41cc83db01be056c14280f7164a0a0405d8aa7049a126c59281e081bf126c1ce8e1b01be0a720adc24d07320f6c1ec849b073a093c1ab81ef03220554618815b036b00cc0da424f890609f425a8271049e059c70d4271853a071469c424d896e0ffc142849b049a0f6c07c828104fa0d5c5d38ee713ba001c0d8808500620784501424d896e0fdc1cd836913b907fe25b8335053502161338084818b1bcc1d986ec810b0314107808483530f3c432864d0d721a940d4866683c3005c14282811dc5070e2648016836702ec4b180b68363004400380be82cb341400b40df8936037a062c0c901ca3a4c00c80be810b03146234017850a0a0413e84b1095605944b185631dce070c0d980170bf206c40424017838612ac25884b704fa0a04142816503c206cc250801683c33b9c167856312c61b9c439860f110e03bc0d883f90fba38641e78c07025a148c2308565081e21ea0d9c4ab04fa05940d981c303fe12c425b8281050a158c0488ee712c612d410d850d0a3e262412686e710e6183c0f0424d8436143428f8bd9098a1ba443a80ef186a0fe41ff817f079e2e8c1df83bd085a1184442841b143a0d4c43041ff83fe08041018a450f71078644380ef09a638640d8cb6d148a02dc0d88e268387070c0b241d99c7231820e1cee712c612dc1608a4883670a0413e8cdc83630aec4f8416582ca3b820d6c0ef1cde14447324165802e09f40b2886b110e0ecc42c416584fa244413e816506be2ff20b2c27d17fa059407883cf050a0a0413e8d43098a03bc4348353077a215c42f855d05a2340a0d4c0ef06be375c2eb418381de0d7c096416584fa25ea096c5611d4903c625b83fe81bf0e7470d81cf1341005e25b801707fd03762648ade812b1b4c12c86dc810b1ee43b582551041005e0f78017050a114407c83e9161a025404282a915f903165d28be8812b0a140c1845101f2005c04a826716250256142845101f2005c58683e904fa0a6458c8e3b010b065c04a8afc802f12dc00b83f880fb05140a58014802f06cc0c183e904fa065c1ed83d903c203740788017151e01f454482a9025a13dc26a8a5101920a642828a9280fb09f40d4807d15061d6454982a504e617e40e14017830606cc0f080dd01e20f641ed83cf07d20a14140827d032e00cc0d8807701be005c0388085173e03940648299054602545ba40858022031407280850ab20a641518aeb012b076404a812c81e30a141408a6b01be03c45e08adc81e303941c98b2e81bf03a407580c5173d0376126818303c2037c13e84f109c609c408081650192037414c89ff146206b40788a2682cb283c0b28ae4849b))) (q (ReplayFast.packedGroup 6 0x135e51081ba874f0f1c1fc8bfd10fa21841e784d712210bde69580a51dce284421c8aab002e31a4139c299094d029626680a4823709b408d847d1ce107d60fa83b3075a1e520fac787074e1e120b2c8d7112102960528abe82371224140843905ee05240f78e71172a02a40df81f500a9029626280a510e20dbc53540a597fa0294695849116720f0c056838307120d6c1678165040a046c3058a5e82cb17e452f40a582ca029412a8b0d0ca21ddc1b78770814b059405285950efa1b944338273012614542a88a548b2b0594248886314d6128c2cb862f17f909ce3be86e51d3e219a0b2c16504aa34920b2cd2b14d60f0c248876b02ca0244661838906b60b3c13941658ed60f0c24885950b3e1814436877d075a059440d4605880a103c6c485788b3f12442b8856d0a2e166c2cf4595892214342ca859f8b62128c1d6877684e72afc08dc40515ed029659c8d2b078e09cc128859f014a0a0c08a811b01c9167e5b8827286df0eb430242739a560f1c59c84910b3e0dbc33b87210506045443184a30b2e15a42a5871f0506122421b899b1c1e0a6413984a68e432ce4695859f0cee12441b788630946165c2b4854b0e3e266c1e78b170e420d742ca8555098a223238fc36f10aa28fc426467786de124404880a510c6128c2cb85690a1e16c46b5877c8b3f34ac1e38b390922167c4278283022a03b43ba885d10c6128c40a871f0b2e081433b485d85062d8c52f484f967234ac427808d10c5213e248859f0eea128c2cb850f011a30fa3bacb170c1e218c5cc87748c1f0f1c142811900962c5c61e8a430c1d1dd642788668b3f124404880a7014a1dd42d885170b3e218c251485590ce21b442a8daf10b9213e42d8e01109d31d62628d251c062afa390c7770e4237cc436437186e228f23b5c2010ed531ce10c845f094531b601e8a8e83eb10e403081f51c3a06da38fc81503021c7a3b5c2050ed531ae262886098833b9c6944c3f90ce1c7c6e4877492db07bc21c81b7037e2e3c7514661887205240f78281037e0f0c6348299094e19844b647c789061f1a119c9db046530d62fa8d528fa70d4c3e9476586ca37923a5c27d1c6517ee2fd8c9682c3098c0b047378eca39f21c9c74b1c5a0e4c1da8736985710e46344c29800e013c0138d32983f007c00c8edd02f91a4e16a82d30d252fce1d986a4905b0b54169882c8cff0eb433f4be785062f9a46dc4c511390a76033829c913b236c44e83a71129236e1d683b311b51f1e10487c7195a38aa5d8c26d1c562ec25eac3651be12f465c88cc281070f1c72c808309e529564368a5510cd2f1e1e58c2a97633a640078df0975b02b42b140d381a63a841b38cc281af03a43ec80d6974b024c52a4ba384fa07b46b847d981d602040744685850a012c758463f8d0a18fa3bfc01306191d963b2825504ae1dfa3b2c7d904b21d92057cdad0e4d0276057814d028e02725bac483041638121d8c80507621fe2057c28313e608bc0578e2a813b0a0c04e8e2b04512db6030805f00c60a7c6534b5f88c2104a5adc4cd16812cd626684c50fbd14f629e831c9663158c597ce6b13292cae21d83e88c230f2c13f8be1014e046430881148cc319843eb89a7094d2ca61ed8a10964f0d8c1e487b91dae313a340c2570d012c861ab898c963703b401d84f2963302ec090421f85a2087a274c6df040613a2589c4c50996201246bc3ad0766235a119c26d091231ac14180a51a3211f41194b0d84aa095c3be4afd93860462577ce1501712bb61b58ac495d7098c5284adf83da1b82159c2b9056631cc1fc4add899a362c6874adb87860d141fb4ad786c6037a4e3c35706a2271a51dc6a714752b4e03f89a8959f099414a8acb818e0912562c49b1a210d3e1aa834f00e12afe2668cf2908b081c4228aa797aa2db2551c00300ad2a4e26284cb12352a0e13f8da094b72ddc02b84f2827b04f42154a0d8e021d4401e88ca933b00641c34899803e06fa3e3c0b50f8d0b761e482dd07060e0416d8ed685bb0f241b28b911dae0b741c442a786560a9c196489191320e9c448493f927e0e0a4cac96305c23b9a459c6b1074e1a9244fc08301f5224e5db8e3e9057097474a47e7894a03723f2ca0d0bad1f1e05080148f87083c733463d8f5a096443e455b898a1c0228dce2f0fe5142614a807089d30d7404987c306ed0f660a68eae84f3042445a87e504d609e46bf86eb105222d445483d9113e081414880ef180e149c276803f11360f5c1b08bdc807f158c7738091007d0f66375889307b2227a273c25116850f66102849701de0d7c60385230ab6100c456427b8a3e260213cc10904d609fc6b9868e84d704246f6423384162672084c1090466296c12a84c504d21e32119c109098a1f9c12b88588213131408441fd851233c2084ca5b14d62a0c41582330f8e121c41582050dda0f0c084828904d622742b18a931dce02441fc88a1079e0f644ca803f09d2139c0fe8bd90a3e33fc1df82790f1a09ec3308c65172a1cbc28488b284d7042414486ed115620ac3488a110c7a0f3c678878d11421cbc07783611bae3722084c6ed105609ac2b18a931dce0244752852709da00fe084803f021909ae41586ed113a28441e788a101de0d8409642338f8e225437688ab09221a444bd888b05ae08cc144826b19e21e3439780931951) (q (ReplayFast.packedGroup 6 0x64e134809d04d62c3414182331d6e1dd40488299035209a4112826b05020a0c25b84b5060202940c98449145e2ae472e8459140608aa224c35306ae016411543018c8628ba0d4c63f051a0a3c3548403035108ce586809d04d20a0c1408233014a3b9c4bd85e484672c3404e84b70da6027413484b5096e0a641408669070228bc1b286428457195435f869705a61c7a114c229070e051c0a685b2844f264c11382de84531ad4115422785c611cc18142238b660e1a105c5d3154a0cc20a4cd9502f9033e5c48b7f05ea2e1a054c02d02f90276586897b161a02a41e3848918ca033c0a48233013a393c1348299014a300436c8448813b09a40548b0d078e122463280a518020a64119820b086e2e542ee8353094e254404e83010b063042105c269161a033c13580a9078e122463280a51802321c0a48e4f02820a6411982df045e2d942db820b0452024411786bb0cc215bc2a8837906be1ada105c14d02920f1c1058223022a1bec08c40cf84d20a640548b0d078e122463280a50466089c5f3848308fa11dc6528b9514623004067844985be09ac70385b8819f02a458683c7044e11f45f3847704d2122463280a518022e547078ca509060a6411980cf0d762ff41138483091211f423b8a3117ce09a405282df04d636445a28b651702112422986c919022dba38fcb65168a067454846fb80ae017c5f746d3954a0ffa364cb8516d20b542db466f9c42212a20bc403082e31bc20845b791da1c7c41945b588120c0e65a830289c3102457743f582ea231a104c8a30df6214a0c3c17501d1055e43f84c9125d046e2628b72815302a4738847d161a266458680a91ce208240a483f503de046c21c87d7037e061c5e78156851733ec0db422f8b6a16dc47340a9961a09a414c83f509c2122411785dd172a0d4c05484371762129c0528301182230042e98950845f09a41178abf1af908be134826b07ea2c3433782df09c2016c14c828b045e2ff416a8175145908be14c866f05be09ac145822f113e2ff46a182d515ed0a2e135863f051a0a3c14582d51a36244235dc0a51af91a0626489288c0738c46a184c90e4a00f442f40a98cde13843e8860301522ec40a3840903990a3e60083b3051b2a043e7828d051e1ef2337c0ad0da513860a68c908153129411782270152120c23b848109c116e65c185b916cd19862da85f198e2321449545b98efa16d42db8720839b10cc4de81cd084d16de16882d5119116d616982d51171138624487d1086613822d9c47f144a2e42093c6bb024e1a0a2d6ca2513521f1a1fac3f5147e00ac2d681750ee116b658683f5147e01ec73a43f587ea09a414c80350b6e16cc33485b50b5a16e42de80ef04ae2c3a1fac96d07ea08a423e8661161a12242f88b9505bd17c613483f5045e09ac114814d1c5611f40a3866105322c342448b950cd217c47038b8316f21a4c33745f18d02103e0528ca287eb19843ba8787081e09a4330877505322c344bd8351199638fc36486690e720fd444f85f11c0e27741cc45f18be22de239cc4890b411b263308775081e2c341a886e51d420204241847705da3812207c26904d6231c3308775161a38e41fe428b8806103c0f082d5105a1fa4145885a8cc309a45868661161a1b24369c6d304511b2658683c301422c541c0873904d212243648c65014a179258ac48317a91b260508b0d078609a424483631dce0b3c39c88d71c0a11dc1138141162a0e641e78c65014a16943644b15965206e239cc2db0e712c361348d2895ef2c54548496d829225b2321c2ed15720cec037813c8be317c432146818022102405c822908ee2bbc1618b748cdf1afc340866e87d312941f44aef886237842134aed967a378415745e58d8e192c35786b70cf21afc34b85e50ca91af626586bc955705bc15b4a55944a1442181c3031379294e26286bc9487231426287a691e3131c48c47d591e21f5476c83d1120128fe6458031003208ba470cb9b0739230647082d111811cc616982d50e6122de16982d5116d288677382bf132926b60088aec909b122477380a1164a0afc55d46c98d821a6433d86b90c9a213436448d79dce0aec4ca489183021b8a446c125053d1fae26587ea90db2f1c343895890cf11541ff485d978a38140088740819f033c008830c90ab263422c464f8c9e1952427ca53115121360778dde885f0bac21743079d0e0c1a418c3e707f10ea635786b707ae1b2a160c2c107560ea240dc3c9065d20561e18bba8fa300e41818bb0885f323c21741cd839a06323e3c429085600e440f4795804e2bba3c3c02705c51e165448d808efb23b416888d08eeb004400380b88ee326b411741a7834e368a2bac3610ae91dae19b83f887531aec1d486ae8e731f1c6f847219062060439c471f83021cf22d1c06f0b451b961138229004a2eba33bc2d51b8634022bdc403053510762b4857b147a36dc20e460f814e183a052c0a51669182e12c87d08c0b0b5464c45f988c20de2052c0a50a1506f601b80330379167e4bd8d2a8b2b0f2476744d786c62932052c0a505ef25ec69440a5899a02946958b3905ee08cc5d6859485ef133417b84c50ef231d217bc4cd05ed0e9e21c80370066135a17bcd2b05ee13141d38595898a2ff443e8d0f10c224446aa82d706be0bfc2b3856f1a5e2f6429f8d7919bd) (ReplayFast.packedGroup 6 0x165474a83c9093610dc1038489054e02d40508053154a19cc147801305b60d54197881d1552115c0af894b048d0a3e00a8ddd02a60a3a029c2a7014202d41e48e95093610dc10382690606004c16d83551bb22074029815f065b166412343038936081c134801502a6091c181824a854f1d941b74193815e25ec13682c7015e10dc103825f0326276c4f98b0902ea21b20c9c2c7015e10dc06e826d04be0cb4153836d03250a9e24484a9096e21120c9c49b040e12240c98be518960dbc15384ab029a2aa415f867483271dd40c980871a66007c05c42a78936081c2448be506de12ac55482a686df12245f28c4b09562a9c6ee436d80021982196c2c701ba09b412f8e8b02a605540ac8c4b103a0264120c4ab04810b1e05782c707922394196436b883e11da1aac489016a0284217428f88ae05f20fdc1fb051d0cb61348d2a844f089c6944303819a09c2113c49b1dce2b5c6ce8a21176e129a057c0dd04d209b412f80af1d2a2afc26284cd0a162b74430885905a6089c6b34159828e12247558e8b019205540ac815d129603845538240858f03741348a6b157e1314266829d97fa142c1b788708483126c103826909120f6475580c9053a39342888d1f002a0b1c1d040af81ba09a453580af044f131426689110a160bfc43040af898a2afc2668bfd0a1602bc622422382be0cb20c6c225060602e206ec18d01ba051c0a6822704da097c21884a504d20a8c111822518d234aa113c25f04da03741208227065b05340a384a5040e09a4244849b14aa092c123840901960a746ee422397ca12dc111430397ca122410384a514aa102404342e3935210a2151c2e115d22cf4270408f840e09a47558e8b019218fc0aa809906d6348c047424182be0372113c0dd04d2050462184c5157e13344888bfd04173714430414985a20b5437740dd88621294136820704be1224625881d13e612dc11383030292126c10580b50142103c06e8037006600e43e3844b0659082e24d820713e6207462584891d6e114c224820b08963adc24d84b7094a0a8c01c84230a221e5400f8dd884170554218842908562fec1aa897f03fe033463041498606089c136881d096e081c12f89f3189610c41348149016a0284068864f103e054c09f820b084a1134225817d0ba60cb2105c47908ae05e41ff83ab039b0f7451d41498606089c136881d096e081c12f89f3189610c413484891d6e11240e6845308e6318c2258193041605246ec41cd896e073423982410846112c151c4b7086212941968c1b003e264a120c43105c62fea0e6c77506da3adc22484a5039a318c24282eb0482112c0c9897b1bb21a6c2e98d950546231c33e430384da097c6258207094a09a42dc8303016a02845228b61103d111e1388e4d088e385a199c43108560ccc5fd4453840e27cc125881108a516e6136825f18960c0c05080b504d2089c068881f040e207425b84a50b72004c0a98a0b08ea33522dcc26d04be312c18180a1016a09a411380d1103e207425b85b3002a34c4577458f88621fcc0be8473089a10a2181c25f04da312c10389f3044e3adc2248775103a10c413483030666112c2154303896e163a113c26d103a12dc12f8c4b040e27cc218826909120f6405680990c7e16e4330881f0c9e0c0c0a9813f044e0b8e1a98d28844f089c21282e31835089e25b8431094a11646ca82271bb1198600682e31cd1193e40f8303002918fe1ec84a5040e09a42448eab1d160a740a9881f0a2116e612f826904da207425b84310b72002c0098153081618fc1998c568c7f10c432784270c7e110c2e0464f9d2218fa2dcc25f04d209b41038c4b13e6207425b83d9015a026421884490b721f1a31fc3f71a5517066ea83e7131a2b2a2dcc44b0b1f0ffc69544499272251c7298449048911e622c8aa502f90346032829d144a034470544779d0a2f92229c207048e09a4625875908a5021e0438ac488a7092c224ccbd02f910be25b84ab096a103c2068015090a0df4734440f896a0b6c164881b0ce6306a12fc25f04d90fa621983e884db10bc04e826d0d961324207442f899a103e04e826d04d21a0c04e826d04d21922180cee717f90a3e55684f0851b0ed4529428198d234a2135c3991c0d08ce41182050fbd08ae16b8d1d1a89049e23c842e819f049c325409d813a09a414c8281161a25ec067822b046605a416f829916b22d5c135822f07662ff2119c26b096a0b7c51781ff014a08bc516422b84d60a34600828f0d52131416a8b35099a1244411863f040a100c2c7835f122107fe19d86430373004c27040cf819e06e458685dd14bd06e606780ad013a12dc0dc80850b8106e6056838883532bc45d940cf819e06364bd8b0c819f033c0c6809d096e02142e082de819f06a4134809d05320a04141826b1a5219a40dc8353102e0cec06741b98cd234a40ff85d3053205d40bc81b917062a445a28b6f0443067c32741ff8cd20a64517833b03fe0bb400984e1081d06e61358b39045d06a60c6809d096e0e220c6c09d050606340c9809d031a2c341108281095609a40d4897b0b2506a6050802709122cf40d4849d057e0b842ee801483532ca40dc884d08e62bbc20741938eea1e1a0c6c09d050608cc75b8225012209a414c8281096e12d413581930ba60064105803100c206340d48b390455))))) (q (q (q (ReplayFast.packedGroup 6 0x15c467c871a818b23a4062879d106a237c39f80ef0286259a146cc1d00a6128c2cb8569051a079e0928a11098a079c1ed862f1bd21cfa146c4a30b3614d42d18053051a0bec50882cf1dce0f9a221cc1d00a60b2425185970ad2042426286c107b637a43aa83f583c21cd21edc05303ab07543d842c9844e2cc420f428d8946165c2cd853505f6079c39882d505a637a43c741e7898a11244744149829207e427181f90292286c15b82b5096e079c1fc83db083d079e0bd8053183a128c2cb805f00b227fc26286c10cae37a4229414983f2286c0a4805302120a3422141d580a61e4c0f0878c82d728f45ce892c829307e40a483c300a60ad425a845906a205ac1f38b2f189d05ae508814983f2286c02981490d0e111c54484cb059105260fc82b500a602ec0b581f9183a12d4428845909e203e41a882df021201c415b816702f607540bf82270946079c51a85970292148426283f489ef13143c944e3856a12d46dd845889c3131455b44ab89660792242c143144d11e621e857c88ef121c2528435102911ce6658e7488bb1c043d688e9054e0ecc455445785ae0b4c44a44538dae00f43c944498e020a9c3d642c9916e2302041c0830741084610882c8888f307425185970ad2143c2fa8b9d18b21fd43cc8dc90e75110e60e84a30b2e143c26284cb162634f461a8dc90e9910be0298e62884b1dac1ff4229803e08a21c2c3630709108e1e18c95065d107e262840f8d620eb434843f7898a261a1fac8350f3a237c67b86f287cb1a7c3c143e39a4a2ff41538d0e83eb218c12c81f487bf02fc07543d984c630ca1d5c265014e0eac4e180ea82330f2c058811887570f2c54140838bb62a8c04143a1878e09fc52d43758966219a1b7c4c50d790dae1ff836986a209821aac3e507be0d1422c43339422306473a433186c6126c06483e2854b0d8c627893f05490cbe2b1896306c60a967358ac5016d039e06480e7139a007471a4083878e020c152423b84c605f411d80e0865b0324072430789962a241d688f6860b07b413184f6860707b402142a781260a3e22e8d15094501e603c81be850713143b787930e1e1b5c3d280ef09d509861fc82b7024a0f9a12fc7a904aa2012120c11f00e108a61458eb300c20652113c4c5044b2fcc348422387660dd2096c29101de04b20e6c39f17c506be25287da831b0afc068418b80160034206415999960ffa0a6c6b705fe1a5a09fc2eb1b3e10aa068c137176902e601e82ff1ad102ce07786b6815b132c46140a188b206bc646833100521f1a04ec02303c9014e13482f700a5023e0ae832d0061014e13480530142097c04e8e6d011e0a0c059881d0282051c1308d7c814309a4694808f050612241e38c648133330420b408f84be027406880a1040e023c056815917d2026440e815302aa0902056c053015a0b7c0a3808f04d2097c04e8e6d0142126c10384e301a228143ba830d027d023e05680d104be0274050808f1d6e02e40a6818c817309a412f809d1cda028424d80ad01a2023c3ba8eb7040e114c2248333089610c475b8775089208a423f844302aa281424d8447049202040668cbd017200044d48c2500fd034612f809d1cda312c0508be5096a02b413480530446062a056c0ad04be02740508269040e122411340ad84be0274050849b04d2081c24484a5144234a2050c053015a028412f809d1cda034404882691afa07345fe82251b0627d2130c5f10ace15cc112c1570a1624446a082ff1aba38c461641cd9afa35041698dec815b097c04e8053014239b406880ad0bc90346050825f013a39b46258be5096a09a402980d10317393c6b182df028e34a409f8d7b06160cfc4fd4147845e204a09fc50b1222350417f8a970c062daa068c25f013a02840298e6d054e0daa050c25f013a09a40298e6d014204fc0a385df01a2089421881ff0316098427082fd05be02446f6822f07ea0d1c5fe8d411b0636941bc418b813a39b41128147040e1dd4372815f0862092c1228473128e08a209fc25f013a39b406880a1040e014c134881d027e001400180071d5e006422484b50c860b7c2c783330896231c6f6413f84be027440e84b7096a39b405082df01a209a402985df03fe073404c881f027e112400a8aef0f8e0c146f68d29031605a4140c44b118d062e2e0844b07ed04fe04e8153040e09a402985df039a026440f813f0316207425b8281197a091472683f91a510a0604e8153002609a402985df039a026440f881d096e12d40be828f089a109c7488d76839b027440e84b7096a39b41348e071d6e1dd405c8449010208a42398e0b08a61664199803108960ffc0e64229860e2bba068c25f013a312c1348053194602d60ba80ea8143097c04e84a504d2081c2448229014202b405a80d1103e10c41978303044a0a02197c4a5141612140a985b28607097c04e881d096e39b411480b504d202b405080d1103e11d41818aed07010c0e2c983808453097c04e8e6d17ca312c25b8147029a0a8c11442c7807a1972153c6370b9e17fc2ec86190bfa1892136c36911c108ae39e88b9007a1bc20eec3b703ba04820c9c0ef1075037616b8dc6815f100c115405380a639b41364069802a347c040839a80cb0dfc25c405381ba09b4103825f04d202bc163819300a6002c006806500d210344498a4480a7) (q (ReplayFast.packedGroup 6 0x14c056422385aa088a056c26b05920a0c090814105ca080412a85e101590b9613582830fd50a3e32d85ec84d70b24141812102820b9412a87ed0f7612342018c711b66159c048826b051d0b9616482830242050417282010bc2131446742e5898a1fc2164c4f7050713341418b7105061314164812102822cd410085e111010b2666d8283898a0e6414182c904aa32dc5898121028209545d18715007a09e416984150cba15bc25083470aa23b1473a87f8859333940fc812102821da465b8ba31436358c387876f051200f4102878d05a6105432e85670ade12841a3851f0aa239d413b879d05ca03b41db837a85071314164828287cb132c589820107c7178448d43db8b263a6a164c12102820b244068d6d0a2615b445784148593178410182010f950a0e262839903fa1ec4090814107b61234638856d0b36128c3c682d3075a0a0c5d18666850704846b182c904de284473a866b068e04bc14142c996620b221edc48d02420504638856d0b36128c3c683b30f390e666c784c50732363c262812102821b7c100821902420504289856d082a0b4c376439984aa1b7a0e6c7d9198904860628121157d021e0648beb010e120c24080df039a2732114c22903c9048606283e3098a0484062849f099a29ac440840303c20f6c2b3429b97fa220420183e505350cb616b8378839f235c4f840878192376c623832d039e054c0d880871c9a0e64074802d157509ae73c835b19850486090826a87c71334635412180a604821b5c0ef1d590be61698a6a839713341b54121899a031409081cb07c60fd42628d2914d6108c16988ff1c120be21fac4cd098a208c374886b110a35542f98e6e87c713340628cda8397133425280c5039610d41f184c51a5231a40f7801714d63824438888105a606cc0f043e3818a13141b5c86b07c60b461d98a6a83970314262828705a20dac3c1820303950dae25284cb103210c463442d1818a13143c1872710d60f9416b8ca8824303140908d2a84af095c12a860a84af1ddc12b875e851f1b6c04987e8824303140298b71024109ae26280c51239072e4408ab10e4d048606284c5123a031408480531a4e307409084cd040622040f0824d0ae20d6c28b85d70122330c34f41219a0a208a035c43100d6072c17140c5818a17d4090827d098a03146b986bc8243031426287a7098a031409082a1099634fc3a68143007a229c1698bb90346159c2b785710a8e14fc280831d034a077c281852d123611042468ec683fb132c3d441d5899634fc674825f054d04860298d3d018b07540628e77174635cc0fc8ed3051e0b7c11381fd06d609ac26287011196283445588e901260b4454a812103620bba135c2df098a09ac45d88bd11161814467426b913a115c13583830eaa1d1464c873e8707050c01e8a6e86d72e8c5028bcf047509ae37b86d10dda1c140d98bb883fb0dac6ad41d5818a07f41288b431cee09ac1c184730ba2075426286910cae193434c814305a600f45378df714e1075647f84c503aa1ec42b3840307b7151c20c4383818a39dc13580bb05be381c1c18a5715aa1a5435082d10d190e0e16f8e07098a02ec55b86910d262b521b5c4c5070509ae0fe80c51cee0c1459885d104d6131411282fb8cae1934352858b0d7109ae25084c5156e1e743c9857b0f6107f60628e7703f20c140fe8ed3051e09ac262845c851f39d450884231bfd09ae11388ff098a052444e8df4844f098c1968e93135a00b405f41fd8ba2031473b81fd16620c1447f84c5081e05246fa41fd8ba2031418282631cee07f416f80bb098a2adc1128ac115a20a3c0a187310e5107f60628e7719c5079e04981431a9a2ee2062c1e709ce03120f3c1f9044e031402981e703f9089e0fc80c5044e35cc25a885109e211641a384a103f2286c2d18053018a09ac5088125098a31f453a870f04aa1c52135c1f9143635cc02980c5098a09ac40482550f5909ae02985a304f209ac299836b08a231f453a873105f50dae1c1825506d61c521c1c7a10f261ec43ce845719310dae12a81430f961fe427487fc84d715a431783db04aa1fe2113c053018a07f62628cb6818b03140898ed1174609ac22581fd07fe0f0c11341fd84d610f460e8ba304fa07e425181fd0b2e148428785690b3605fc21c8053098a1b041ed88d513022eac6348ab70b621f2a135cba30b0609f42e4843903f230dc2788351099e015400382ed06d633c402181cb18fa271c634812504d50dae4ac8c6904f228d434985d08593197c329866d0d56121435642ad870624fc1c08ae9016d0a8e1b287b8838b12945e284a7024a071472682ad08fa13442388bf9053d08de2528bb700da308c0b18236851b009460f41d380a616120b5c14308410316029816b018a07e40e981e7943635c425b85af07fe2c841fc41d383a6014c16441498ad205220e9c1d300a60a342fa41d3818a307425185970ad207e402982a31436074c08481e7053d0a8e2e8828d983a128c2cb8569098a05260ea8de90291031602980c502d730d426284cb1a7a2c4c3a68485123505263aa83f50e5d03160a4828903f2014c221826f1ae212d425b85af0212168c428845909e20d1c14683b307f20dac0928c31098a31f40e78d9b005a03142b18ee701220b3c2c982a3050605ac493875114fa21020b5c16b1952) (ReplayFast.packedGroup 6 0x34a402382310542096c28e8507041609445a181f91da610c411d8021005e26a422c834f01430a4c73f4021894a07e421880e7048e05043ea83c900a60a8415b80e10142090c01d802102be020c1ad82fd1b2e357c1dd855f09fe077c0d240a19da610c415b80e10526030c1a78ad30141091e123817c8477014c0fc8ed301ce0d543ea8d5f1a7a34fc4628143007a08ec2e9817514ed08ee11d8d63140108e6478892e81cf06441b18c51135a039a105c20b029234a2105c20b1a51073641b87a31cc2243a0afc487195a074a04bc7b70f6a1ebc3d98258808f0734023809702be0004005805302a2172c2ee8120839b182404b415f96c2025e02984a1012e057c0238239098a0bec6714097898a011c0af8097039a195c333814304a219ec101849f0c0e0cbc35886b906c22fdc36241cd898a1af40afc05304a2025c11c824b02be09dc25b83c5057204840b681cc84ef0fe41ff833704ee032475a8e93184e05820e6c1cd01d5057e73a8a1102be0f0c19b827784c20f9c56780c7181909c6012815084971284262824b0472011c2658dc11a7a33a437e858b0e99092e250824a84b310fc2be424b898a34f40238a4f047209440af80970286132c6e086fd11ee20f40fc80ef06c2080c76980f904962aac582424b851209dc29484671235091e0a982dc8473025c128860684170eac16e800f014e09fc02683cb022a302c0a98acf17dd025e0298e6300a612841288047012e34ac0af84cd098a34945fe8727122225ec0a1820a832308340a98be882bf06545f081cf02be0482098c48b1a8d025e2cf8053026229ac2668097098a06445fe8c9910e104c60298d2b008e094411c824702420f0c1ed8c6707120d9476b8131049326840638c4c848f0f0c0538afd1d9508e60238d2b011a0a1a0b5c18102d62852119c0c917d2268474789cd1c720ba45204191898a06420fac47d08de287a0cac3c91929057e4b289f10682331c08cce1f02ba3a4a025c04b0231011e1288047032a057c5a1842e82bf07bc21c801700a603244d68beb0366108c0af8121036e2e5c141899b01be13520d9c2711d2605a45f4415f8872005c029814b02be05d45f48abd04e202fa0cac251168634aa0c8c7b104b22202023c1b304a22b7c0298e630366094456f80470366379c02981f5032225644ab8a1e832305e40ba86b2808f06cc0a48046812f0b54169885a808f06cc1428053087207bc342829b1a56091c0af816902aa054c0db81bf008e065414284390e2e383c235846d04e20f1c11982df074e094474482f10322031c11c8249012e049400a83fd059a0d1c17e84c5099a29ac43086211101091e142868500a60e9c1288247049509c623e846f1c1d092e26284cd053a29aa123c285078e10e411987c318ca207c237824b048e031c138835700d6271a14dc1b3011a34aa135c27d16560fa409c89c48367139c0d9413982be04e408941b380a606cc731425f818e03a20d9c2f7036508e606380e08367014c0d981f5098a133414d886083670bdc0f78439024205140a581751a5606ac26684a112b231a42628a6b110a218443888811c020be40d941ab878610e42438c650b6606ac66183810136392c0428984836b00dc0da41fd92f6059e0248d2a8107054409985888093014c02482510c0e02b2024c0ad0106059c024805104fe07cc768872b13a608e2024c0ad0106012405681fd02cd05260f68148847305cc619423388e2342a0b3c083086e08cc0568167079a09fc0fc88831c8a0ad42d18c231ac2010c0bd89570b410136051804c82cf020c11980ad079a09fc6328e4513ce059c4e44233815a020c024c99b06a610dc2e581f91ac20c8c4c680490ba907c61678e48829309fc6b840838292121c056827f079631940fc808308723b343f181f1094d020e0568149010607f6243827f079631940fe4083815a07e40a4848704fe0f2c632832301063b340f8c0430b46308a041c0ad03f20c8c2e58b6d074204740414149846602b474e868705be052434281f104fe0e9c0848b6d006208e461b8a2b118e05cc1a18c13022508e65b683590b4633c2119c1f1029202b40f983230c0e3a7413f83a716da168c0b981f306460f1c13f81130e9628cc6d841f1815a09fc0a483a71d3a0dbc74e84a5087207cc13f83c7064632942358e89046607c40238db884670f1c0358afb00e107f626281fd149e08e43664149983a02b474e84c5029208946fa41d580a61de2056c053015a131413584cb04bd072e2f78a1a815b014c0ea8d29059202b40ea80a50866129460e81cb1656005c141843d122213142668881046621c4201857485070d4c69b41cb83aa13140e541d580a61314056828305ca075421d827d015a0f2424384cb0dfa12e441e8cd9076224120eac1d5076e0b9411c8ae0876f131417281fc876303bc49d839982f6267a172c0ad1d520a0e13581d5050633a426283b105ca1bf21b8c43d08390b961008491080a3a7c15385130a1a15b41b885788473373426587c083ab131405682c9087607541e482e50e12121c424823917750b960ea82c9015a09f41f441d5859213141cc81d504d6247a0eac4c5015a0b9444b81d487631b7c1d882a70ff10e6616487b5015a34f4172c353186e1114678888d13350b261358283098a293c0a183e485073394135c97b015b))) (q (ReplayFast.packedGroup 6 0x64c04d419d8042094430386ff11f21eac4548923033a239c1ae8093074a0ddc2a4855512522c8c483419d804209440a281930d7d057e0af865483270f0c13b415f8d2e02ec76f80590ab2192a075c5d301d505160108c348273131431e40f1833a2d72075ca0501d5013621c8285011a01441a9804d03521f4a061cd4d082902fe383809311d9025e47580930e05021e5c98e36808f1cf404986ce805700cc000800b006a03540a885868043011c01580210b7900ae0108053008e0944043802b03f2181c74180bf1dbe121c1e1809704fa30cc21c847717763af44dc813900862984624826b1aa1025e1288021010e00ac3038053008e02fc76f80c302be025c10b8655028a03c20afc251193e021a0a2c6c701c3052c32540c383f23a0c64f829302be0d5c73a40bf84a2021c5a1802100a6011c05f8664812f07e4741860707860a4c029870d03f21e2c070879105a6025a05fc251010e00ac0108047017e1c640a180c3108e181c371882901e235d441940f19096026c6fe866f082e210a061c719109607e47418431193e210c14482930926057c75c8ebd06ae13c42d484b7087a0fec1e784c2817f09440438021008e02fc64f828901863b04289850d0ada147c269860700a603c407781cd0e8d03c663887028187050c32a40bf84a2021c01581f9015f3a0c64f829302be3af41ab80f08153144c28684ff0a3e069458d84d2808b03bc269402b8056021c010804704a20114303868700a63b7c05d89ad01f62ad45a180531dbe34f469f8d5f1b2e050c07780c3098e212a022c02b0042021c02382510c0e1a6c02980bb1dbe0f743ea8ad8805700ac043804704a2011203fce6b0ec901163038053168602a469e86cd1a7e357c263814b107500ae0438021008e0944022807f017e10cc1e4848701f207e4632827d0b6a07fc15b8293069e057c0158bbf015e34343f340af8faa0b045998b1d171634fc6cb83f3032501fe0438251017e011424380870042011c128814506c601fc5a18087052607e4218804700a607fc69e8d3f118a357c0af8bbf18aa129404382a1008e08c44c78401015d057e21880711352341c09e4155896a0ae203fc251008e00840438045028a397c03f414585822d0c3ea83dd00a634f469f88c51abe050c01e8b491ac62a8205fc1f91d0502be01e81431b9e077c283851d04b501fe02982a4808b021c24383cb04fe3192015c02b008a01fa04dc053013502a63ad89310e161edc0a5884a81372944197409988fe120c28d40878042011c02985a510c90086010803300120004005803500a6011c04c80870b962e8c2f385ff0b9e03540a885870406024405f8db3043a284431284610a1a0f3c0778db4810f011c04c80210066000401b800b00a618d42e481f902a2176430980870192292a04cc021008e177a043c6230c5a179c20185ff0406070c3124021815200840238251010e2e8c0a98e9d1ae607e425a8e7f1da60a4c04c897b00a6051c04d878b113622b444486eb01260d74057409b828a2e742b785710aa2145c5e6879f0dea024c04d409983f2014c3cd873d10661bc40a5809911da10f409e8d6109e225fa0a9c05314a2089a0a5c143051d051647e8df90ced0266475879b0e7a026446c409b86f211941ae8742810f02a4010804712f6051c0a2809b002e02a4128802117fa014c0438d251222142c1af8dcb0122024c5248d42810f005c21c80530366021a04dc0471bda011c0108bfd00a60b540ab8d2501ce026c2018215074a36f20a2c0531a4a0944023802101522ff40ab8def0806050c04d80c912f624440a3835f082615bc2a883790122039204dc0e7013619dc08d40e7948e21ba054c0471a52008402982511d3a07e467480a904fa10e461982891a7a34fc0498d8105aa039c48c883b01862e740a085671a2606da073c2d5098e0ebc497869d06f502a669e8d3f1abe024c0a180c3098e22d416a80a88187246441d84031b6502a626383af0b7e212a04dc8b50cee240204cc1430131020e20481d88043094401083c304ee00844bd82510042011c1e181cf013610e40f780a1010620c40b4825e81430d4456d8458810707bc05080c319860d9c04140a183de014c0be8141028a052c0d58bd11722024463382cf1a82055c69289110a16100c30d8db30cdd026e010804704a2026c0e783c302d2097c626409b839e026c1e1824881370284061809b015602346338593167a02a2061c1cf011a0f0c0298bc107f20ffc12281251bfd02a602983db059e05f422682af1a82055c6a1850b1222186c17f843f1ace00f43ad40a18786330c1c4836505c200b407540838786330c1c4836500fa02a41704021808e0944118820b1a520a8412d851d0a0e00845a181f91da6030c1e4808301420382041c43703f23b4c055809b08363a24041802f1cfe31f42d640838c9e054c21b81ff00a607e40be8aab0266020c14987c705c60d3c03f832505023602061c0ab00a607e476980c300b60cc43ea83dd1abe34f469f88c50d9a365c0a1803d05fe29dc54f877f02a1030e055843100b607e476982a106620d543ea8d5f1a7e231401e81df151500860238d290416094401080c316860f240fc8ed301c20a4c0aa80e681c310dc1a780e1155a3582073c64112c1038621b834f00e2334412740c3968608ec25a8d728043) (q (ReplayFast.packedGroup 6 0xbb4037806d0c5637dc11981fd0c5101ce04c804114f203045a883ef01362d3c0398ac70626288c03d8053059e0d2c2a185450a5e13d416c812b012603fc3068788817b0ca421c8c5e8133026c5a78099169603040398ac716a602f408083b90b22139407940c1944601cc0838b4b16aa017c00e80c10061041e5a9809b169e01cc563837314462d340838a7916aa01cc2c184d11565041e18b84da81832d344c180e4808301cc5638107008102f65838c0f15c501ee17a8b5280832d440398ac716a601045a582f506e601ea020cb5316a22d3415d809b169e0c5402084df0a560d341f58e3916a9026e19d8b4c80e7026c0398ae3017a39d465e8a22817b2d3419a80bd05da2d3205ecb4d017a01cc04d82c518ce0302097c0111c71034e02980b68183014c0d840bd804e017c511803101b22b8a039c073144502665d38b4c80e701cc6f5809a80e701cc5a584c1014e02f45a64073859e026c1e389bf13822b8c511801901b23b9c069809907010066040801901b201ca04dca23025e2d4402f809b01822d4c34380d9163e04fc19b8e2500a61e5c1d189bf13822d340ba82ed166e08241c881b103ea050c1c9413f96a61a1c1d18b4b00be2d547118e8f07da169c5f4820903fa229416a88e2825f2d4c04d80c1163e2d2c17a83f1112e131445240c1969a009c04d8580817b009c2c0409b95c62d4c05e8b5100be030417a8b4b14460df41bf80d9013503065a980bd16a22d345de8b5507d61a2c06c8a22817b02f402f85a7169902f65a68ba7054629341b18ba080f70c64298407380a602f202fca2300be01cc53c8b1f00f603fc083810301822b1a03dc07314f201ec5a8812f16962d4c58f897d09ba13d44af412f969a018c1f040c181822c1a03dc07b1445044e10181430bda06040d086150ace075c128851f14120ac2086c17f0459025e23e84710606010c5db8299046e05dc27c40879a2e2fba01fc157007e2e8c361403f8472242c08687530e06014c3d78087101608044918df912f6233404b83c3007a210c07786c3007e284447e83cf06c20ef45ee855f051213fc0e54097862223ac04b8cbf043a353428a84130aa217e201fc10d0e0603bc043880b07f224bc1e78291180e060c29388eb09da00fa086ce9d0d85021e49788f115d6210c3818113119a014c3d78203010e069c286851f0a2a13b40e0810c810f1c0c02987af022604fc0108091012e1b0c132892f098e24642398cc3010e04ba0d3c13f0ea6210c02987af040600840d38218827f09f40f98ebf0d850436477810c8227014c08984a50e06210c01087af027e09f4485872b11d6025c1af81ad16021f941f683cf1336246209fc8430f5e248c0898703004216d46fc813f02fe07045ef413f9216210c0108bc30a1a2f6408984330e0603bc4b3813f085a0bf41df84bf125d04fe01088430e0603bc4b38289022610cc24086c304ca369c705813f17922c42089c021108624ac02981130f5e089c11889230ea606043d78df91ba2298c5e14231822633c2113c92b044e0f643a94227925e210c0108181034e2f0c28684bd04f5069e0a1892282270a4c14a81a70c6a10dc1a781131ac2210c4958753030224bc3818635155a308c4c6833f049e07041e2890b01f224641e98b0a82270a2438188430042044c0a081c112ce089a0e0c0ef1215069e49588430c6a05fc09987af034e0a2414a829312f226041a78525186e15fc21e8dd11245069e0d382650d85069e61981c1056d04ce12e8e770266069c72382b6821b043401e8cf10ea5089e02987ae83d7008432841c78dba024c3fb414590e6132448940c38126030a09ec02104ae1e7c3fd825310dd02be0298d24805707e41318b4304c602bc09e80530016000400485cb016e07e40a281510bba048401585ce828b09f428c413d828a0a240298021174604f4005800102a2172c2ee81210bfe03542e786251806179a09ecba3028a0a541498263044e071c0aa8ca107fe04f419c8c2e838f089c5d18145052a0a4c25282ab03d6071c09e84ad06e907ae0a2829503d6089c5d18293046204f41a283fc8463098c0a282ab09660aca113c263044e32841ff8231028a0a4c4e34231828a0a54113826319420a4c1ff8ed512fd089e0a28295052607dc0f5897f067a0ff2023c0470e1908960928c7c842b0a4413a420b881e3b9c11241ff88a61c3a04ec0290139077e02480a4839f305c69441cd804219620e1c0210e6d06ce17584d91bee0caa0d5c353078a10dc1b8845883530e3c1ca8136818b296432a409988ea0262038c145018a0a54149826303f2055415c84b717ae01c20d2c00f000605420cec27f04c6220a0a2c263193d0316160826303f20adc14a815506aa00843538b7c813700c4658899c8043014c010809b16c2177a010c19d028a2e8c04d85cb0002002c010863102a21774062419d813600842dd409b80a6026a0c9c4e11dbd05967358af482b721ec264863d1251026e04d815b00422afa0adc19d028a09440ad8a510322054c113415b828a067404d802104a2064c0b2860703f2220c0aa84b702b60d5c27883fb087a0f3c26288e90e0223ec3d68925174a0e342a4419d813600842e8415b9d063afc73f84b7052601c6038835110aa0fea0a9c3c302b5026e0108d7d04a205140ce809b04a200840a986be8137) (ReplayFast.packedGroup 6 0x1b2c21884a500a605dc3388497040200fc34b86bf19361a0c0298da9049a0d6c1af86a3143a0f0c156406780ce072204bc7910daa00f4386408f80561ed2025c3cf142100561b38365003a012c00a408780a6132c0e0407f898a01fc010804903a901fe043809703fa01fc695882b011e2a4a03fc07f0df9025e03f8d3f098a021c0cb809704a200840d3861103a9025e5498087011e0684694408f99ca050c2f084cb040633f2043c053098a059c0108ce5028637a42cb889700f901fe26584c501fe02b4010805319ce050c67e820307c501f601084a318e6116c3004079809217d2039c2930a11015621b8638809f3b9c00b83c3090e007c4cd8c65061e013a00fc01f18823634694804f8012005c1398c2a807304e40ad4027804e0f2c00b81151d9a2f8400483630bd611c42528ec310ba129c5f881db1ce60e6c0e2898d17e9009e0f78c5d013e009c21c810f0012005c0dd8c790796121c7098a13010e129a013c1f3122d0076009843508160072011c037019d00760c480ce80130c140048173009e00241b183cb1b0e121c24d8039003a009c09b8023031a29140c589ca809f007400480390046126c1b18487060a013c068818d00a60592027c49b02e6009e010808f129d007601c896513e20d042438c9505da12a457f4009803a009c0048be1019200e424d801706c6121c6288381015612cc25481bd051609b409d8ed6803b009c00489f10192164c574808505763b5c00a801d01c5009e0ca8008803f158c6944009802e00e4004802306c610e40f781b7037e160c00f80210952253c1c38263146e129c5f68096803f126c1b18487148a04ec2068007057e1d94412805500ee38a2004c439001200e400f8a4503b200e400f80090936121c136401f8012007c1b18072803f126c1b1839d1926170a004c017037a00e4011849b00420d8c24380cb003e009c018804f057e0b8400a813b0222014c004404f809e0af43a0407389520e02027c94f1362129a00fcdd3002e008c0278005003e0792032c3c91851013e06580d28013002405b403980723144032807900e6013a03cc039041a008c00b836317c23a4c1c0820902ea12aa039c02300ca07bc146406584c600e4620404f8072083c103836315f100e623e8017090e10e40328039041a083c0278033002a0aec00b836300f201cc1e5811480e701cc01c820d041e013c019801505760b6c1b1805509362efc1cb407380720834107804f0066005415d89f105b611f41038363090e0f0c65282ac809f081c1b1804f01be2a34211404f841a008c00b8d090872081c107849b06c60e9c03e81ef057606ec1ce8e47046a073a01cc20d004600e400b83630876013c656802503c900e60038001002e0d8c49f84b3079602741c28c51128a08a2011c4a5086a014c011820d041e01cc066807f0072005416189f101ed01fe0398017090e01fc1bf8e1280ff008c21a8481084e3b9c0978965199201fc133811880ff04bc21a8023090210b401b80cd041a083c00a807317c225947738053002e2efc03f8d84825f0334011820f086a014c03984a501ef284c05b40cd80e6007c00b8eb080e70334011807309020d8c6568435073e109c4478c50819f10a407b842c819b01cc0118c51093600841b1801d073a08d451440b1886a12945094073886a1294509807280f3083c72d8e1717dd01ce011820d041e005c21a8073037a005405882bb13e21d942b18121060a033c21a8a190063160c03c80308163008c1068017086a01cc0de8af280e7008c240805300e6008c1068af30046083410780150ac61204058843509360d8c59e82bb084e0e740668c088163008c0588235047a158c00b81ce81630d8c2e140838432339a011c0b1094a2914204840b086a126c00b848718a2020c065812f037a00540118eb0825f129427d816f0a31020e2528083148902c624d8053094a29142058409025e07bc00b8363090e146476b81af016210d428c84a51cd628e444c80b6825f0d8c06585c3093604bc740406981760dfc02982a50175002606580110006003c004849b1d02324c03441098712007450340e98642109a063c41f043a09bc06383ad11b6074c20f821d1422089c091812501d20584084422791b60ccc0e940c7844e087420f88db03a6099419980c704be0a540b0422783be32e210ecb5b075a29aa0e9c4c5060d00a601481d2838700fc0108049038508562f687b4841300cc16e8bce80ff00cc5cf807f1d65025633c84c50cf501ae010809480970a14025406780ce01aa102c487102907d6010877881e71234079419184ce06420eac02103a907360108760811f006c04741cb80421f8202ec05d16d9071e01087628383008402487628363080c0a18bc30a2614342bf851f0bd212f472841ad898a20220d3c021009201ea0d0c82b009105de671866482af0d2418f861d03c1026e04d807a829b0534363413f8a16350417f891082571ed421f87b6820f071c3b340f38926126448040c18d2e3a9c325407f964e01fa04dc0210092198a04ccedf163101ee02981cc80e7002c01b80010072054421a842c80df101c21f805e80db0f141e3812080bf0604102821480832c7c5a68099008229e40398b4b00be0c4401185f680bf02640208a7900e62d2c0608b5107de0f3c02f8a23169a160c15d83fd0c2e)))) (q (q (ReplayFast.packedGroup 6 0x4406984b1095a06fc4da8055018100e60408169008100c600c8081095e121c06586871c0e0e2c36980308033004406984ad0102116404c899102f6121c00c817508d612244ec89e7136e25dc0108217135e1584154801300721e044f581df01d20b7a008c011005f05ec040401181a612c406d82b901a2036c0658081091212c406980c9057200bc016848703d6026400984af08d211b404280b7011203641ff83f913161604071839d022e04f400883a503a22b92071c4870eb9022606480db019602dc25784b1022a0fe407280891cb502de06d84b101a60ae405b897b019102de04084870132004c16f8bcf12d226ac06989d50102032c244802d090e0aa443486e712ea040c67789a2810b12c424384ad016e2d8c04285fa8193036c0698487091203242b081ca8193036c01084890192059c06f80388193036c06480df0132004c4f58a6913dd03260698081096212b44b580c902ea06fa064c0d313b2036c01080e3136e067c2b080c881c705d404040e18102121c55740db889627944f389e1111e277c17a8098810324dc04084d112a503361d280fc8027121c2448012810312bc234848708da02044ab839b07f20e8a040c0cd12ae034c4a484b1090e12b424480db071603f449a80811b7e31fc49981bf0442250206dc4871c0d033606684af090e036c4ab83f901c624d2066c95b095e12244a680cb12ae03341c580fd126a038449e83f907da071a066c94d0196256c25780f7126a03841fc80cc81ef25344d980ca81c703f41c583a281c3034c06d85608183026424380c11229037e2b080d382c605e44a140d1898a0752066c489038e122409e83d503e9032e244809b8136001a064c4890e1a031e3898724818b160c7398bfe8133213c04c80c5009229aa062c099018a1314535872f04fa07cc75f8da8818b01f42cb80530042213c6f48cae813309e445a8099018a1cb204cc82900a61e2c04c8279109e22d43c2811b036200ac45840c5860a046a060c3b319d102ee005800102a102de1e2836c815720fc0a1876c8107132c041409f8fb20f7a03ec4c5099a132c03e887900fa008404f84cd02620874251409f80fa1334262809f01560b4443540ab90fa008400485631dce1c9c04882cf1952014c3c1409f8042131403e84cd013e128a03ec3050042131405580b70176006c1318a5112f604846b18a8f00a604840a084c503fe01f436040bb84c625ec00d8a510242014c1ed820a803709944bd8e9314a204840ae801b1d162fa409a8150816f132c26280b70e9a01fc61a40b78156132c01084c5016e128c246891a816f002444b40ab8996008426280ab11ee123c0e984a281571314055827d03e63afc05b80c708ee22ca05bc02111fe128a055c0210156131405b84a3091e1d1405d80530f4102ee0a1807c816f00ac06340ab898a23ec24784a3075a213a04fc48d110100c601889e6813b266c4c680548133008413c40759746001a032c14f1721018e45089131222014c3d280750d72018c0324075804209544004065921a165c28780530f4a01945e1883880cb014c3d2890902862e8c3a4406392121ae403189130c4e0ecc1da83ad11be2414479819102a5018e4898063009221d2031c2a11221012e0cd819f167500c607e8972804f0024038401380720b540f54011866e0902003ca65013a014c0558031004e053400886550182001c76f80bb02be0264030806300b601d41858005159a2b0c0c781991591001e029809d0062009c1e18007002203040a6869701561b1c35f80c5080a35a45398a0503e1004604e8031029a1adc013864b0156326c341804b08720192003c30d00260044003836519ad01961028cd9012a03bc49d89a5179e0c3400981e280971afc35b86a306be009c0298edf00621a5c04e8d2f0d8d009e01886970d7e02dc032809d0d8e1afc2028c9b0d060f1c13f80310d2e014c35b814d0096045c01d8d69063a031429c802717b21abc1d48b8c8097027403286bf0d8e03b40258d2d0ab9012e04e8031029a1adc02583be80cb019404886bf19361a0c1e380310d2e027436386a305ae027c01d84f301da1adc72b8bdb19bd027e03280310d7e1a5c35182d701221a5c04e86b7029a14f472b4065813a1b1c35f8c9b0d060f1c13f80310d2e396408a803b01da019406486a30d6e053404f40c999361a0c13f83c7022a03b472c803b0062009c0f886af013a1b1c34b86b7029a0d8418e8c390781027e16b8c5b19bd019664d868304fe0f1c08a80ed013a1b1c35f80310d2e014c0bb865502d60252018c0ab19361a0c04e86c700a605dc018827f00ca195404f86be80cb07b43594031812a00c432a864b0d7e02743638053029605da018c0c9078a014c21d80310176326c341827d0c961adc0778065177625bc07c811d1875019666c8970806310ec64d868304fa032432580ab013a2cac66c86b701de25c449d80650061032632580ab19361a0c04e86c700a605dc0488edf0d7e02540a5865504fa10ec5cb8b2b195a1adc018836a8167014472c40ab8156050464d868300a605dc06485670ae2147c28b8095178609446198adf0512192c05984d281931afc0a0809d0bda1b1a055c0950caa1afc04e86c719361a0c02981770156038205bc2d30d1d02ae13f809f8226025204eca6512f61adc64d86830056) (q (ReplayFast.packedGroup 6 0x8a018c0150061009e00a8633004e01fe00a89ed003201fc0ce804880ff01fc01b8015003a0a9c2ad407f87660262032c01d012a2f0c0bb4049802a2afa021c0151869007600e8255006f0054011c4c50135007601081ad002b012400a8021010e023c0ef4015809201fc045804308fe120c1b2801500fa165c2b4850f004604840a0841508220b3c2318083015a10d400e80cf006e01945c880250432392467040ad802a01f42cb856900fe008c09081410822118c28780530159020e029801500fa165c2b4807f004604840a0841108c6143c0458049016211dc04140b1802a01f42cb856900fe008c0908141016502b610c82148047012421c8049008611ec509808a802b022c021836508fe01fc02481df015a10d401180148087022c03f80490162048400c80b7011601fc05881210796012414280c1087207bc76687e3094e2fb402140b1828202f4024808b0162050404580ad00fa165c2b48415059e319c056807d0b2e15a420884630a1e014c04140bd80a6077c03e85970ad202ce28780b2816f07b40da8149004d022e024808b03be059c047c0110159022e047807d0b2e152c04c808b0025023e182804880ff25ec6958049060a07f2024c4c5017a02dc024807d0b2e008402980bf00fe37a404740bf816e012403e859b0aee1d542468403083102f626280bd00fe293a05ec0b703f20124131807d0b2e15a42f6814103561b8409040b787ee014c05b8019004237a469340b78b2e01f400c40b383d2085204dc0530f59022e1118bfc8113011c2db8e430126224405f4051860a07b41918bf103da0c8c1828adf00a2052405b827f018a02cc21c87e3132e2574009812517510136128805d15be013203bc3a501310136109805d0136008414283c701660224026843903de1f8c139405d8426026c010803900ba09fc0fa80770286022c41087dd0406125c05e81c2818f0c9c72840bd811a09fc0f580a397ee0d7c009408b842613240fa40778042031a02ec07704a20084109809b14a20f1c1ff83f9023e292408b8b77104e02f4139805c80ef084c1288021013629441e383ff00ee01743918a49104e09ca03bc25101360f1c3918a4900ee0ca40518056807300e434080da8073034c41f89290dfe00e44738093002603bc1af808b01a212fc3f2408b9252004c01c88e70dfe30d441f868110f6008406f8807096e0a4465581828073001c41f86ff002603bc070874f186a1a0443d8a110cd618c44bd88c908e6022c1678ee70071022e01e8e75068e0f0c2758a5d0122164c084808a81c31a045d1887a81bf35cc35f40db90f63a7435f40d984fe0222069c0530f550346049877a819b203c42382911261032e5a0886e8023004470840c980220842014c0110051030e00881a88183004470940b780223832059c0111949029e00882f2814b00445ca40898022319203cc01108a901b600885a080c7004409b405d802212e200cc4cd0132017400c801300c62ff41d982230aa2167426281d50fbe1244251406380ba02b400c8063014e1922031c05d02ce02b404680530022026400c805d02ce02b40528e1102ce158c6d5807b0cfe128c2cb850f0ad207f403181e11911018e3e687731b921c7202ecabf0033012400c85d080631314420402f9422048c5594019803225ec03c40199d3a00c400c809900f201741d684c504d200c4090856b028200640248099005e265447d405d8242358c024826f00ba095426287010ea231b4465405d809206b2018c049186a131401840518022383413e843b0166287c0288a671c82301434481e4806300c402480111c1a249c2e581f3194a2d0c678801300ba168c04e830b11960bfc3df40318032012404c8031098a2024493825503e610e400980630242232c3f1814105fe00bc10289e302e22552031c01104fa004c3808b951082336407783991d5900c6008827d0032012404c84771c260f140368141098a00be404870111d2232c12a83b3043d006613480491ab5004e009802f00a6006401881cd0292001a018c06301322444008802f00320a140a0890703de10e40db817f037e00ec01888bf05a600fc0ab89031c1a3294191890f08f2010a031c0110032014c3d18031117e241c017809905a6051441b8203199e243c7068d968033365c3a388370022018c01783c700a61e8c4838089122206c413f80188113014c01782510c0e0732037c2d3013100c648389110022018c41b80310ffe0a4401783cd04fe319448780890e8e01bc01f4089802210dc1e6827f0972014476881f313a605d44a84031802210dc01783cd122209fc25c80310e8e01440f989d307b100c6008802f079a244413f8c65121e10dc25c8021106e060408987a3026609744e7402f9222004c017803104fa07cc75f800680631d1c02987a3005e008403188371b2e241c01581b1121d00be01780310026241c37c88dd00ea1d1c0a180858186020616a809880830b5c5af832c8063004c017890700ea365c3a381430ffe08040318497006100e60fc83c31cea09bc1b44031807e20dc2018db3141e2fda017c05300261e8a00ccc65121d004e2628062802300bc00880d3095a116401c80310132006404084870912010407080df002607ac066897501b2262a020c0390132034c02089e90ac2004a020c08102ea038c24382df0032) (ReplayFast.packedGroup 6 0x39d407b8be1001200040fc817d171e007c07589f918a5007e01c8001002b135c00a8c208013002401c401d80720024011800717c200e40088001003e00a42b18ee7132a36341678013003a1ccc04381b9003200fc21f861a803b000c01c801d0206050c16584eb01de02aa00ec4150ade15c429f8517006619744fe809711a60072019c0ad11a635ba014cc531486002c69f806f058d008e1e480390022000426b8c4f002b0b3c04880f712f6314c69e800b177201346a7400f9a7a013430a400b9a7a050c07b8c52801309a400840058032025401180430136038c02f400180a60004007800506c6011c254800907920f2c02d849b00c6004c1e180fb001500060238009000212a424d8363002a15ac0148385000d005600a80470796126c1b1866b18ed005602383c9001200e41e58015140600441318ca0801700e46298d3f006a002a00ac04707960f0c69f8047078600cc01c8015006b050c69e40338012314a00ac0470792002400983c30017002c010801514da001c1328d28801700e401080ef1606004413280068003011c1e480130796002401a800b000200cc0a880830b8a03140668857047d011e0238be1000d011e62789d7192a01a2018c03704a601aa013c363127e3352012c0071d3a0094003826f016900960928025000e09bc0fb815500c20a7c01581fa804b0094092833300a6009c0058270804f001c73a83c313ae10941378053131a26ec74d85570186061a012c053004a001c1378175013d005602e803d00c9000e02880a50006014c0c98ba3004e00c404d8047003200540fc8039143610141448041079e01646e882750afe117c2d584c280b3014c071803e808f000c02982cb014a00ac072829100820f3c0c180128063000c0298051004e02940c98ba3008e024c018820303f200e450d808102860a2406380190056039401f84970145009e0218093004d01460fc8053014a000c0c9826f02aa286c0288bf109e200ac55640518006014c05281931746011c67a80390286286c6b88ceb017a024404e80e700b20b7c06d81dd14de04740d280f4800702441e3827f022a000c0fc82b9064601440368dea80a3047c4ae4003878e0364048827f022a014472c83fb1c7a0c2400180af00f2176c25340af878e0fec0488e5900a2266c4e180d9061209fc72a806c814b0244003802f9422158c73a802f1831007e07b801e8133101407080ff01aa02e46a1407d81da02ca03dc26f000d01ce4fb807507a201f2020c07b07fa01041a3802305960d4c01c8d6f012e01bc4fe854109de042c00980ef013501061fe803900f6266c04b8d6f013233740218023059603041a3835119960d5c03789fd0a7614e42b2854d0a3e15cc5088cf505be2a4454d80730976026c04a8a9d0bd2301c323844f02022a140c2804081330a84692408d9d3a001a03dc0f71a49012e046807a807700ec0258a7f03322a1a025c04b01e101560088038809f00e40a580be809b080c100805680772cec538819b167d00460088d29009a00ec00c8c850ade14fc00982f701aa03a418d8347009e39d45fe404f809a0044642856f0a7e0c6c1a384051ad215442b38bd91a52274472b80dd079e041450b403b807601366948099059e0b54180403b80762ff4694897b1a52013c1e18ee7043606e44ca403b8026004469480531a4a005c0498d43009a10542b88517178634144c440179a9a395c209855308c6355a008cd29013200ec25280ff01c2005c0278011014a2ff46a1801301a202bc0498e570a9e171c01f403b80320504694809901fe038421c8017002607bc0db81bf02fe00ec07c80d5014a01544d38bec820735bc0a1873281ff050c05740fd8692026206ec35f01b903e620282ff0bc60b4c17340f79746001a044c07f098e02c200cc0190a15005600a8088809b00540264039802a00e2076c0151db502ae00a80aa812f005404b40e9802a04fa073c0150455039600a810681c700540954047802a011a01fc015007d038600a8dee81bf005407340db802a051a06ac0151a81034e00a866e81a3005411740cf802a3002066c01501a9031600a8618818300542f340bf802a173205ec0150c3d02de00a863a8167005447a40b1802a21da056c0150fdd02a600a885e813700543b64095802a1d9a047c0150e79022e00a8724810f00543ad4083802a176203fc015110d01f600a890080eb00544904065802a20ba02ec0150e31015e00a87c8809300544194043802a1eda01bc0150dcd00c600a86e2804f00543854023802a1c3200ec0150db9006600a8075002a211c3ab80530f6a00e40a180191786144c2b68c71007d006600a88470eae014c3da803900321b3438389310c6e0944010880f03f20adc5f88099013a2344169801301de301c291801b8aca2ee200cc6cd002a006413f80530f6a1d5c01c8143108e18dc1e3805d1786259c05480ed03ae045c5bb86e10646006c02b826317e1006e1918bd30139006600a827f0512378c0664007800e0056024804300fe39d41a9801904c6294403e85970a1e014c090814100ca00641318a5100fe04841e18015084a00740b6801b04c10076749825f0665005600c827d03da01f42cb8521004e00540a08037003a0484388817f1cfe0a244c08030803b00540a080b700fd005603e85970a1e007400a80311786))) (q (ReplayFast.packedGroup 5 0x84067801300160f5c018804d0c8900360028d2880170d84021809b059602541eb812c800b0234029803f001a00440018039000203cc00c800b000a10fc01c8417007d00160088075000a0044521803901ee014c07e8028800b001c74e800301ee003400080530072004401f80f30032101c0078021000a314c0a1804f01a6105a007c00704de000c00083c9086e06cc00881f9001e3b4c1aa8b7b00e6004a007c00d00a600e400880190016003a008c003000e284400081f914360494199400d886200444bd800300020034177801300e60f7400a802104c62dea00ac0531a7a000c009801506c200fc0008039080603cc026858d0aee106200ac003000201f2008c00703f2000c008802b1cea28440178a1b182a0d5c20d8066802300e400184a5143a00540088d60802b03dc00b40118006129450e81f901ee09bc075880300a600444d480150025004613780eb0006000450d8ed301ae05d4008401780a60d1c01440118022004a00ac5c5010602ec11f82970189003600680f70371004602980390006000403983dd0016004453b400d8006003425280530002005c0388014802f0af4001836504de319c000801307ba01cc17584a500a62dec0108015893a0322008cc531a7e00f45214003800601ec0084003802203dc00181f9000e005415c8a1b096e00941fc40158072000c0a08015002e33a40428d3e802f181c008401580a6000c00880f703f2001c69e8e9d14360a240128040800700440038e9d00a603dc01c81f9003a020400a801f000635cc50d897b096a12dc21283ff07f203ac16f8357079e004c1128e570a922f644e882fd002e0334081898d05fe10ac00c401794de005c04b401f80720204029801101ee1e5c1c981e71a7d007600880f71d3a014c01c8cf5011e33ac024814319d207e40018a1b1d820a2428680130a3e011200ac011000e3a7401c81f901ee0a840408015000635cc1bd84b712f60fe42a4815905be0f3c0098bd9165a2a645a3835f02520ef200ac011000e00e40408e9d00a61f1402980111a7a002c69f8d4d0a6d004600e801100a634945fe84c9002a07d42a485530a3e145c6828d29007239bc2eb8bc31a8602440a0814301c229ec0868504803b00440298bfd00fe33744c4805501be0d7424a8039002a152473c8403007d005602a80df00ee2f2a008cbfd010200e2004c25300ad000601c801101ee00e400880090072000400a801d0012001c0fc826f0ad63284013401d80720044003826f0046001c5f080f70ba600741a38e75001200e400f81f9005a34f45218c531a7e01bc01e838303460b840bf82bb0075008e00e8347000e) (q (ReplayFast.packedGroup 3 0x406584c70162003c661809100260d841eb87e4801f00140068037131201fc0018001019611d423d848300260d9c05383d701de03ec3228b1104ce033a004c00d00a60022006c003001600343078006801b0014044400b800a34a40068005001602a401c80030096014c66e806f001d00360298039000a002c054808b006e3374037800d02fe356400d84fc801b002c01c8005015200340458cdd00060f0c01b803d00de05640a18001002200640938a7107b62a52008c00b0072001404c80128017001417b400980160022007c0051312022c0a18ae680130084002809b00122622005c00300020014029813d03ea) (ReplayFast.packedGroup 1 0x426480b68003014c004800b08720014001807f098e02c466e81ef0142001c002800d006e01fc4c482030006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22065 : (runProg 6 (evenMask 217) (s22065,get4 s22065 0) p22065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h3 h8 h12 h15 h64 h80 h84 h93 h108 h109 h116 h120 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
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
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s22065 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5487 u109 109) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1239 57),(R Z6728 u4 4),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2507,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u65 Z415 65),(R (R Z5646 u115 115) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1544 126),Z6976,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2962 121),(R (R Z4832 u12 12) u114 114)⟩,⟨⟨Z653,(R (R Z5816 u124 124) u127 127),Z653,Z653⟩,⟨Z1898,Z7309,Z1898,Z1898⟩,Z3534,(R (R Z5046 u114 114) u127 127)⟩,⟨⟨Z1032,(R (R Z6184 u11 11) u19 19),Z1032,Z1032⟩,⟨(R Z2183 u108 108),Z7770,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3818,(R Z5350 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5519 u93 93) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1320,(R Z6795 u4 4),Z1320,Z1320⟩,(R (R Z2744 u54 54) u61 61),(R Z4588 u127 127)⟩,⟨⟨Z476,(R (R (R Z5686 u100 100) u109 109) u127 127),Z476,Z476⟩,⟨Z1606,(R Z7031 u108 108),Z1606,Z1606⟩,(R u64 Z3090 64),(R (R Z4862 u12 12) u114 114)⟩,⟨⟨(R u71 Z748 71),(R (R Z5852 u124 124) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1951,(R (R Z7430 u80 80) u108 108),Z1951,Z1951⟩,Z3591,Z5238⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6260,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2241,Z3866,(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z5576 u93 93) u114 114) u127 127),(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,⟨Z1385,(R Z6888 u19 19),Z1385,Z1385⟩,(R (R (R Z2849 u23 23) u39 39) u56 56),(R Z4735 u12 12)⟩,⟨⟨Z492,(R Z5732 u114 114),Z492,Z492⟩,⟨(R u65 Z1695 65),Z7085,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3231,(R (R (R Z4893 u12 12) u114 114) u127 127)⟩,⟨⟨Z864,(R Z5974 u4 4),Z864,Z864⟩,⟨(R u71 Z2021 71),(R Z7518 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3679,Z5278⟩,⟨⟨(R u71 Z1158 71),(R Z6412 u19 19),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2320 u46 46) u61 61),Z4064,(R Z5424 u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5607 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1423,(R Z6932 u80 80),Z1423,Z1423⟩,(R u57 Z2945 57),(R (R Z4791 u12 12) u109 109)⟩,⟨⟨(R Z593 u80 80),(R Z5768 u114 114),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z7204 u11 11),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3415,(R Z4966 u93 93)⟩,⟨⟨(R u84 Z1002 84),(R Z6036 u11 11),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2095 57),Z7643,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3739,(R Z5319 u109 109)⟩,⟨⟨(R u84 Z1209 84),(R Z6542 u35 35),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2450 u109 109) u127 127),Z4264,(R Z5444 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5498 u114 114) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1270 121),(R (R Z6748 u4 4) u11 11),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2550 121),Z4444⟩,⟨⟨(R u65 Z424 65),(R (R Z5661 u100 100) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z6988 u108 108),Z1553,Z1553⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4840 u12 12) u100 100)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5827 u109 109) u114 114) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1920,(R (R Z7328 u19 19) u108 108),Z1920,Z1920⟩,Z3548,(R Z5053 u127 127)⟩,⟨⟨Z1056,(R Z6200 u11 11),Z1056,Z1056⟩,⟨(R Z2188 u108 108),(R (R Z7778 u35 35) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3835,(R Z5356 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1337,(R (R Z6841 u4 4) u35 35),Z1337,Z1337⟩,Z2767,(R (R u3 Z4649 3) u114 114)⟩,⟨⟨Z480,(R (R (R Z5696 u100 100) u114 114) u124 124),Z480,Z480⟩,⟨Z1623,Z7056,Z1623,Z1623⟩,(R u126 Z3198 126),(R Z4869 u12 12)⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z5862 u114 114) u124 124) u127 127),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1966,(R Z7453 u80 80),Z1966,Z1966⟩,Z3596,(R Z5248 u100 100)⟩,⟨⟨Z1104,(R (R Z6300 u19 19) u80 80),Z1104,Z1104⟩,Z2247,Z3882,(R Z5402 u127 127)⟩⟩,⟨⟨⟨Z288,(R (R Z5583 u93 93) u127 127),Z288,Z288⟩,⟨Z1390,(R Z6901 u11 11),Z1390,Z1390⟩,(R u120 (R u116 Z2905 116) 120),(R (R Z4745 u12 12) u114 114)⟩,⟨⟨Z529,(R (R Z5741 u114 114) u124 124),Z529,Z529⟩,⟨(R u65 Z1703 65),Z7112,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u64 (R u62 Z3268 62) 64),(R (R Z4900 u12 12) u127 127)⟩,⟨⟨(R u84 Z901 84),(R Z5986 u4 4),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2041,(R Z7561 u108 108),Z2041,Z2041⟩,Z3707,(R (R Z5291 u109 109) u127 127)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6434 u19 19) u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2391 126),(R Z4092 u109 109),(R (R Z5429 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5615 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1431 84),(R Z6938 u80 80),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2949 121),(R (R Z4799 u12 12) u93 93)⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5778 u114 114) u127 127),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1802,(R Z7238 u11 11),Z1802,Z1802⟩,Z3454,(R Z4990 u127 127)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z6070,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u121 Z2123 121),Z7659,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3776,(R Z5326 u127 127)⟩,⟨⟨(R u120 (R u84 Z1215 84) 120),(R Z6602 u35 35),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,Z2454,(R Z4316 u93 93),Z5454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5505 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1282 u93 93),(R Z6765 u4 4),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4468 u127 127)⟩,⟨⟨Z440,(R (R Z5666 u100 100) u114 114),Z440,Z440⟩,⟨Z1566,Z7001,Z1566,Z1566⟩,(R u57 Z3022 57),(R (R (R Z4848 u12 12) u100 100) u127 127)⟩,⟨⟨(R Z699 u80 80),(R (R Z5834 u109 109) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1924,(R Z7355 u35 35),Z1924,Z1924⟩,Z3566,Z5218⟩,⟨⟨(R Z1073 u93 93),(R (R Z6218 u11 11) u108 108),(R Z1073 u93 93),(R Z1073 u93 93)⟩,Z2232,Z3841,(R Z5371 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z5545 u93 93) u114 114),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1341,(R (R Z6852 u4 4) u108 108),Z1341,Z1341⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z484,(R (R Z5703 u100 100) u124 124),Z484,Z484⟩,⟨(R Z1654 u128 128),Z7060,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u126 Z3206 126),(R (R Z4875 u12 12) u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5871 u124 124) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1976,(R (R Z7475 u80 80) u108 108),Z1976,Z1976⟩,Z3641,Z5258⟩,⟨⟨Z1116,(R Z6348 u80 80),Z1116,Z1116⟩,Z2254,(R Z3988 u12 12),(R (R Z5411 u115 115) u127 127)⟩⟩,⟨⟨⟨Z293,(R Z5589 u100 100),Z293,Z293⟩,⟨Z1394,(R (R Z6913 u11 11) u108 108),Z1394,Z1394⟩,(R u120 (R u116 Z2916 116) 120),(R Z4774 u12 12)⟩,⟨⟨(R Z541 u67 67),(R Z5748 u124 124),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1723,Z7129,Z1723,Z1723⟩,Z3318,(R Z4936 u127 127)⟩,⟨⟨(R Z915 u114 114),(R Z5996 u4 4),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u120 Z2064 120),(R Z7592 u19 19),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3713,(R (R Z5302 u114 114) u127 127)⟩,⟨⟨(R u71 Z1174 71),Z6472,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2402,(R Z4120 u127 127),Z5434⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5624 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1443 u124 124),(R Z6952 u35 35),(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R u121 Z2954 121),(R (R Z4811 u12 12) u124 124)⟩,⟨⟨(R (R (R Z620 u5 5) u9 9) u15 15),(R (R Z5794 u109 109) u124 124),(R (R (R Z620 u5 5) u9 9) u15 15),(R (R (R Z620 u5 5) u9 9) u15 15)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u115 115),(R Z7293 u80 80),(R (R (R Z1816 u67 67) u100 100) u115 115),(R (R (R Z1816 u67 67) u100 100) u115 115)⟩,Z3470,(R Z5019 u124 124)⟩,⟨⟨(R u84 Z1010 84),Z6108,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2138,(R Z7701 u108 108),Z2138,Z2138⟩,Z3783,(R Z5340 u100 100)⟩,⟨⟨Z1222,Z6664,Z1222,Z1222⟩,Z2472,Z4344,(R Z5463 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5514 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z6786 u4 4) u35 35) u80 80),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R (R Z2637 u19 19) u35 35) u52 52),(R Z4548 u124 124)⟩,⟨⟨Z469,(R (R Z5674 u100 100) u114 114),Z469,Z469⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z7012 u108 108),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u57 Z3032 57),(R (R Z4858 u12 12) u127 127)⟩,⟨⟨(R Z704 u80 80),(R (R Z5845 u115 115) u124 124),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1937,(R Z7366 u108 108),Z1937,Z1937⟩,Z3572,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨Z1077,(R Z6244 u19 19),Z1077,Z1077⟩,(R Z2237 u108 108),Z3861,(R Z5377 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1373,(R (R (R Z6865 u4 4) u35 35) u108 108),Z1373,Z1373⟩,(R u126 (R u120 Z2813 120) 126),(R Z4720 u127 127)⟩,⟨⟨Z488,(R Z5715 u124 124),Z488,Z488⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z7070 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R (R u126 Z3210 126) u128 128),(R (R (R Z4882 u12 12) u109 109) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z5964 u4 4) u11 11),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2013 71),Z7502,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3671,(R Z5271 u114 114)⟩,⟨⟨Z1125,Z6400,Z1125,Z1125⟩,Z2310,(R (R Z4020 u12 12) u109 109),(R Z5418 u93 93)⟩⟩,⟨⟨⟨Z297,(R (R Z5597 u100 100) u127 127),Z297,Z297⟩,⟨Z1407,Z6922,Z1407,Z1407⟩,(R (R u120 Z2928 120) u128 128),(R Z4784 u12 12)⟩,⟨⟨Z574,(R Z5759 u124 124),Z574,Z574⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7167 u108 108),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,Z3373,Z4953⟩,⟨⟨(R u84 Z997 84),(R (R Z6016 u4 4) u108 108),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2078 u100 100),(R (R Z7601 u19 19) u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3727,(R Z5309 u127 127)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z6518 u108 108),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,Z2432,(R Z4248 u124 124),(R Z5438 u115 115)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5637 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6961 u19 19),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2958 121),(R (R (R Z4824 u12 12) u93 93) u124 124)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5805 u114 114) u124 124),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R (R Z1842 u4 4) u35 35) u52 52),(R Z7298 u80 80),(R (R (R Z1842 u4 4) u35 35) u52 52),(R (R (R Z1842 u4 4) u35 35) u52 52)⟩,Z3517,(R (R Z5034 u109 109) u124 124)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z6168,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7737 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3801,(R Z5344 u109 109)⟩,⟨⟨(R u120 (R u84 Z1226 84) 120),(R Z6717 u4 4),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z4372 u93 93),(R Z5472 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5492 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),(R Z6732 u4 4),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2509 57),Z4428⟩,⟨⟨(R u65 Z418 65),(R Z5648 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1545 126),(R Z6978 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2963 121),(R (R Z4836 u12 12) u124 124)⟩,⟨⟨Z654,(R (R Z5821 u109 109) u124 124),Z654,Z654⟩,⟨Z1903,Z7310,Z1903,Z1903⟩,Z3545,(R (R Z5049 u115 115) u124 124)⟩,⟨⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R Z6188 u11 11),(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,⟨(R Z2185 u108 108),(R Z7772 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3823,(R Z5351 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5520 u93 93) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,(R (R Z6808 u4 4) u19 19),Z1322,Z1322⟩,Z2757,(R Z4616 u124 124)⟩,⟨⟨Z477,(R (R Z5687 u100 100) u114 114),Z477,Z477⟩,⟨Z1611,(R (R Z7049 u11 11) u108 108),Z1611,Z1611⟩,(R (R Z3095 u52 52) u58 58),(R (R Z4866 u12 12) u124 124)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1954,(R (R Z7440 u80 80) u108 108),Z1954,Z1954⟩,Z3593,Z5243⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6262,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2243,Z3868,(R (R Z5395 u109 109) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z5579 u93 93) u115 115) u124 124),(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,⟨Z1386,Z6889,Z1386,Z1386⟩,(R u120 Z2854 120),(R Z4736 u12 12)⟩,⟨⟨Z522,(R Z5733 u115 115),Z522,Z522⟩,⟨(R u65 Z1698 65),Z7089,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z3237 u61 61),(R (R (R Z4896 u12 12) u115 115) u124 124)⟩,⟨⟨Z882,(R (R Z5978 u4 4) u19 19),Z882,Z882⟩,⟨(R u71 Z2022 71),Z7522,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3691,(R Z5283 u124 124)⟩,⟨⟨(R u71 Z1161 71),(R Z6416 u19 19),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 Z2386 126),(R Z4068 u93 93),(R (R Z5425 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5608,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1425 84),(R Z6934 u80 80),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u57 Z2946 57),(R (R Z4793 u12 12) u114 114)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5772 u124 124),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z7217 u11 11) u19 19),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3443,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z6038,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u121 Z2112 121),(R Z7648 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3741,Z5320⟩,⟨⟨Z1210,Z6548,Z1210,Z1210⟩,(R (R Z2451 u109 109) u127 127),Z4276,(R Z5447 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5501 u115 115) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1271 121),(R (R Z6753 u4 4) u11 11),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2551 121),(R Z4448 u114 114)⟩,⟨⟨(R u65 Z428 65),(R (R Z5662 u100 100) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,Z6989,Z1554,Z1554⟩,(R u57 Z3019 57),(R (R Z4842 u12 12) u100 100)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5830 u109 109) u115 115) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1921 u109 109),Z7340,(R Z1921 u109 109),(R Z1921 u109 109)⟩,Z3550,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨Z1062,(R Z6202 u11 11),Z1062,Z1062⟩,⟨Z2189,(R Z7843 u108 108),Z2189,Z2189⟩,Z3837,(R (R Z5361 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1338,(R (R Z6844 u4 4) u108 108),Z1338,Z1338⟩,Z2769,(R (R u3 Z4665 3) u124 124)⟩,⟨⟨Z481,(R (R (R Z5697 u100 100) u114 114) u127 127),Z481,Z481⟩,⟨Z1634,Z7057,Z1634,Z1634⟩,(R u126 Z3199 126),(R (R Z4870 u12 12) u114 114)⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R Z5864 u115 115) u124 124),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1971,(R (R Z7457 u80 80) u108 108),Z1971,Z1971⟩,Z3613,(R Z5251 u100 100)⟩,⟨⟨Z1107,(R Z6318 u80 80),Z1107,Z1107⟩,Z2248,Z3884,(R (R Z5406 u114 114) u124 124)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5586 u93 93) u124 124) u127 127),Z290,Z290⟩,⟨Z1391,(R Z6903 u11 11),Z1391,Z1391⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4749 u12 12) u124 124)⟩,⟨⟨Z535,(R (R Z5742 u114 114) u127 127),Z535,Z535⟩,⟨(R u65 Z1704 65),(R Z7114 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u64 (R u62 Z3276 62) 64),(R (R (R Z4903 u12 12) u124 124) u127 127)⟩,⟨⟨(R u84 Z902 84),(R Z5988 u4 4),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z7589 u19 19),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3708,(R Z5296 u124 124)⟩,⟨⟨(R u71 Z1169 71),(R Z6440 u19 19),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2393 126),Z4096,(R (R Z5430 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5616 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1432,(R (R Z6942 u80 80) u108 108),Z1432,Z1432⟩,(R u121 Z2951 121),(R Z4800 u12 12)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5781 u115 115) u124 124),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z7244 u11 11) u108 108),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z3455,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u84 Z1007 84),(R Z6086 u108 108),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2125 121),Z7661,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3778,(R Z5327 u93 93)⟩,⟨⟨(R u120 Z1217 120),(R Z6614 u108 108),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2459,Z4320,Z5457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5508 u124 124) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1288,(R Z6767 u4 4),Z1288,Z1288⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨Z459,(R (R Z5670 u100 100) u124 124),Z459,Z459⟩,⟨Z1584,(R Z7005 u108 108),Z1584,Z1584⟩,(R u57 Z3029 57),(R Z4849 u12 12)⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5837 u109 109) u124 124) u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1925,(R Z7358 u108 108),Z1925,Z1925⟩,Z3568,(R Z5220 u124 124)⟩,⟨⟨(R Z1074 u93 93),(R Z6232 u11 11),(R Z1074 u93 93),(R Z1074 u93 93)⟩,Z2233,Z3854,(R Z5372 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5549 u93 93) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1364 u11 11),(R (R Z6856 u4 4) u35 35),(R Z1364 u11 11),(R Z1364 u11 11)⟩,(R u126 Z2806 126),(R (R Z4692 u114 114) u127 127)⟩,⟨⟨Z485,(R (R Z5704 u100 100) u127 127),Z485,Z485⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7061 u35 35),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u126 Z3207 126),(R (R Z4876 u12 12) u109 109)⟩,⟨⟨(R u65 Z843 65),(R Z5954 u4 4),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2007 71),(R (R Z7483 u80 80) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3653,(R Z5266 u124 124)⟩,⟨⟨Z1119,Z6370,Z1119,Z1119⟩,Z2256,(R Z3992 u12 12),(R Z5413 u124 124)⟩⟩,⟨⟨⟨Z294,(R Z5591 u100 100),Z294,Z294⟩,⟨Z1395,Z6918,Z1395,Z1395⟩,(R u120 (R u116 Z2917 116) 120),(R Z4775 u12 12)⟩,⟨⟨(R Z543 u67 67),(R (R Z5752 u124 124) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1724,(R Z7141 u108 108),Z1724,Z1724⟩,Z3320,Z4937⟩,⟨⟨(R u84 Z945 84),(R (R Z6002 u4 4) u35 35),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u120 Z2070 120),(R (R Z7593 u19 19) u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3715,(R (R Z5305 u115 115) u124 124)⟩,⟨⟨(R u71 Z1175 71),Z6492,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2404,(R u3 Z4201 3),(R Z5435 u109 109)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z5630 u109 109) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,Z6953,Z1461,Z1461⟩,(R u121 Z2955 121),(R (R Z4812 u12 12) u127 127)⟩,⟨⟨(R (R (R Z621 u5 5) u9 9) u15 15),(R (R Z5795 u109 109) u127 127),(R (R (R Z621 u5 5) u9 9) u15 15),(R (R (R Z621 u5 5) u9 9) u15 15)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7295 u80 80),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3471,(R Z5020 u127 127)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6130,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2151,(R Z7708 u108 108),Z2151,Z2151⟩,Z3784,Z5341⟩,⟨⟨(R u120 Z1223 120),Z6672,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u64 Z2474 64),(R Z4364 u124 124),Z5466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5515 u93 93) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z6789 u4 4) u80 80) u108 108),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2735,(R Z4552 u127 127)⟩,⟨⟨Z470,(R (R Z5678 u100 100) u124 124),Z470,Z470⟩,⟨(R (R Z1602 u93 93) u127 127),Z7013,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u121 Z3060 121),(R Z4859 u12 12)⟩,⟨⟨(R u71 Z742 71),(R (R Z5846 u115 115) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7379 u35 35) u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3575,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨Z1079,Z6248,Z1079,Z1079⟩,(R Z2238 u108 108),Z3862,(R Z5380 u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z5570 u93 93) u124 124),Z247,Z247⟩,⟨Z1375,(R (R Z6878 u4 4) u108 108),Z1375,Z1375⟩,(R u126 Z2818 126),(R (R (R u3 Z4729 3) u124 124) u127 127)⟩,⟨⟨Z489,(R Z5716 u127 127),Z489,Z489⟩,⟨(R u65 Z1689 65),(R Z7073 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u64 Z3219 64),(R (R Z4887 u12 12) u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z5968 u4 4),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),(R Z7505 u35 35),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3674,(R Z5272 u115 115)⟩,⟨⟨Z1126,(R Z6404 u19 19),Z1126,Z1126⟩,(R (R Z2316 u46 46) u61 61),(R (R Z4028 u12 12) u114 114),(R Z5420 u93 93)⟩⟩,⟨⟨⟨Z298,Z5598,Z298,Z298⟩,⟨(R (R Z1419 u12 12) u20 20),Z6923,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,(R u57 Z2939 57),(R (R Z4785 u12 12) u93 93)⟩,⟨⟨Z575,(R Z5760 u127 127),Z575,Z575⟩,⟨Z1743,(R (R Z7184 u11 11) u108 108),Z1743,Z1743⟩,Z3375,Z4955⟩,⟨⟨(R u84 Z998 84),(R Z6018 u4 4),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2083,Z7633,Z2083,Z2083⟩,Z3733,(R (R Z5312 u124 124) u127 127)⟩,⟨⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),Z6524,(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,Z2434,(R (R u3 Z4249 3) u127 127),Z5439⟩⟩,⟨⟨⟨(R u71 Z367 71),(R (R Z5641 u114 114) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1539 126),(R (R Z6967 u19 19) u108 108),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u121 Z2959 121),(R (R (R Z4825 u12 12) u93 93) u127 127)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5806 u114 114) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z7299 u80 80),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,Z3519,(R Z5040 u124 124)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z6172 u11 11),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7751 u35 35),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3803,Z5345⟩,⟨⟨(R u120 (R u84 Z1227 84) 120),(R Z6719 u4 4),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,(R (R Z2504 u80 80) u128 128),(R Z4396 u93 93),(R Z5479 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5493 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),(R (R Z6741 u4 4) u35 35),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2512 57),Z4432⟩,⟨⟨(R u65 Z421 65),(R Z5649 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),Z6984,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2964 121),(R (R Z4837 u12 12) u127 127)⟩,⟨⟨Z657,(R (R Z5822 u109 109) u127 127),Z657,Z657⟩,⟨Z1909,(R Z7316 u108 108),Z1909,Z1909⟩,Z3546,(R (R Z5050 u115 115) u127 127)⟩,⟨⟨(R (R (R Z1046 u5 5) u17 17) u23 23),(R Z6192 u11 11),(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,⟨(R Z2186 u108 108),Z7775,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3830,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5521 u93 93) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1331,(R Z6818 u4 4),Z1331,Z1331⟩,Z2761,(R (R Z4644 u109 109) u124 124)⟩,⟨⟨Z478,(R (R Z5691 u100 100) u124 124),Z478,Z478⟩,⟨Z1612,Z7054,Z1612,Z1612⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4867 u12 12) u127 127)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1957,(R Z7444 u80 80),Z1957,Z1957⟩,Z3594,(R Z5245 u124 124)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6272,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2244,Z3875,(R (R Z5396 u109 109) u127 127)⟩⟩,⟨⟨⟨Z286,(R (R (R Z5580 u93 93) u115 115) u127 127),Z286,Z286⟩,⟨Z1388,Z6892,Z1388,Z1388⟩,(R u120 Z2855 120),(R (R Z4737 u12 12) u93 93)⟩,⟨⟨Z523,(R Z5736 u124 124),Z523,Z523⟩,⟨(R u65 Z1700 65),(R Z7091 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u64 (R u62 Z3265 62) 64),(R (R (R Z4897 u12 12) u115 115) u127 127)⟩,⟨⟨(R u84 Z891 84),(R (R Z5980 u4 4) u19 19),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2023 71),Z7531,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3692,(R Z5284 u127 127)⟩,⟨⟨(R u71 Z1163 71),(R (R Z6424 u19 19) u35 35),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2388 126),Z4072,(R (R Z5426 u93 93) u115 115)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5610,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1426,(R Z6936 u80 80),Z1426,Z1426⟩,(R u57 Z2947 57),(R (R Z4797 u12 12) u124 124)⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5773 u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1763 u114 114),(R (R (R Z7223 u11 11) u19 19) u108 108),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z3445,(R Z4985 u114 114)⟩,⟨⟨(R u84 Z1004 84),(R Z6042 u80 80),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2117 121),Z7652,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3763,(R Z5322 u115 115)⟩,⟨⟨(R u120 Z1212 120),Z6550,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R Z2452 u127 127),Z4288,(R (R Z5452 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5502 u115 115) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z6757 u4 4) u11 11) u35 35),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2556 u114 114) u115 115),(R u3 Z4453 3)⟩,⟨⟨(R u65 Z431 65),(R Z5663 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1557,Z6992,Z1557,Z1557⟩,(R u57 Z3020 57),(R (R (R Z4843 u12 12) u100 100) u114 114)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5831 u109 109) u115 115) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1922 u109 109),(R Z7349 u108 108),(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z3563,(R Z5206 u124 124)⟩,⟨⟨(R Z1070 u93 93),(R (R Z6208 u11 11) u35 35),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R Z2210 u35 35),Z3839,(R (R Z5362 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5532 u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1339,(R Z6848 u4 4),Z1339,Z1339⟩,Z2770,(R Z4668 u124 124)⟩,⟨⟨Z482,(R (R (R Z5700 u100 100) u115 115) u124 124),Z482,Z482⟩,⟨Z1637,Z7058,Z1637,Z1637⟩,(R u126 Z3204 126),(R (R Z4871 u12 12) u115 115)⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R (R Z5865 u115 115) u127 127),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1974,(R (R Z7464 u80 80) u108 108),Z1974,Z1974⟩,Z3620,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨Z1110,(R Z6328 u80 80),Z1110,Z1110⟩,Z2250,(R Z3976 u12 12),(R (R Z5407 u114 114) u127 127)⟩⟩,⟨⟨⟨Z291,(R Z5587 u100 100),Z291,Z291⟩,⟨Z1392,(R Z6905 u11 11),Z1392,Z1392⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4750 u12 12) u127 127)⟩,⟨⟨Z538,(R (R Z5745 u115 115) u124 124),Z538,Z538⟩,⟨Z1706,Z7122,Z1706,Z1706⟩,(R u64 (R u62 Z3277 62) 64),Z4928⟩,⟨⟨(R u84 Z904 84),(R Z5990 u4 4),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R Z7590 u19 19) u35 35),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,Z3710,(R Z5297 u127 127)⟩,⟨⟨(R u71 Z1171 71),(R Z6448 u19 19),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2394 126),(R (R u3 Z4113 3) u124 124),Z5432⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5619 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1434 84),Z6949,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u121 Z2952 121),(R Z4804 u12 12)⟩,⟨⟨Z599,(R Z5784 u124 124),Z599,Z599⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R Z7253 u11 11) u108 108),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,Z3456,(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R u84 Z1008 84),Z6100,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2131 u109 109),(R Z7693 u108 108),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3780,(R (R Z5338 u93 93) u124 124)⟩,⟨⟨(R u84 Z1219 84),Z6626,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2461,Z4332,(R Z5459 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5511 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1290,(R Z6768 u4 4),Z1290,Z1290⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4512 u100 100) u127 127)⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u12 12),(R (R Z5671 u100 100) u127 127),(R (R (R Z462 u2 2) u9 9) u12 12),(R (R (R Z462 u2 2) u9 9) u12 12)⟩,⟨Z1585,(R Z7009 u35 35),Z1585,Z1585⟩,(R u57 Z3030 57),(R (R Z4853 u12 12) u114 114)⟩,⟨⟨(R Z701 u80 80),(R (R Z5841 u114 114) u124 124),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1928,Z7362,Z1928,Z1928⟩,Z3569,(R Z5221 u127 127)⟩,⟨⟨(R Z1075 u93 93),(R Z6234 u80 80),(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2234,Z3858,Z5373⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5550 u93 93) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1370,(R (R Z6859 u4 4) u108 108),Z1370,Z1370⟩,(R u126 Z2807 126),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨Z486,(R (R (R Z5707 u100 100) u124 124) u127 127),Z486,Z486⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z7064 u108 108),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u126 Z3208 126),(R (R Z4879 u12 12) u109 109)⟩,⟨⟨(R u65 Z845 65),(R Z5958 u4 4),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2010 71),(R (R Z7485 u80 80) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3656,(R Z5267 u127 127)⟩,⟨⟨Z1123,(R Z6374 u35 35),Z1123,Z1123⟩,Z2259,(R (R Z3996 u12 12) u93 93),(R Z5414 u127 127)⟩⟩,⟨⟨⟨Z295,(R (R Z5592 u100 100) u114 114),Z295,Z295⟩,⟨Z1398,Z6920,Z1398,Z1398⟩,(R u120 Z2920 120),(R (R Z4782 u12 12) u124 124)⟩,⟨⟨(R Z544 u67 67),Z5754,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1726,(R Z7148 u108 108),Z1726,Z1726⟩,Z3326,(R Z4950 u124 124)⟩,⟨⟨(R u84 Z948 84),(R Z6008 u4 4),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u120 Z2072 120),(R Z7594 u19 19),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3716,(R (R Z5306 u115 115) u127 127)⟩,⟨⟨Z1177,Z6502,Z1177,Z1177⟩,Z2407,(R (R u3 Z4221 3) u109 109),Z5436⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z5631 u109 109) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6955 u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2956 121),(R (R Z4813 u12 12) u93 93)⟩,⟨⟨(R Z646 u93 93),(R Z5800 u124 124),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1829,(R Z7296 u80 80),Z1829,Z1829⟩,Z3472,(R Z5027 u124 124)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z6138,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7714 u35 35) u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3786,Z5342⟩,⟨⟨(R u120 Z1224 120),Z6708,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2482,(R Z4368 u127 127),(R Z5468 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z5516 u93 93) u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z6793 u4 4) u19 19),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2740 u54 54) u61 61),Z4564⟩,⟨⟨Z472,(R (R Z5679 u100 100) u127 127),Z472,Z472⟩,⟨(R (R Z1603 u93 93) u127 127),Z7015,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R Z4860 u12 12) u109 109)⟩,⟨⟨(R u71 Z745 71),(R Z5848 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7392 u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3583,Z5236⟩,⟨⟨Z1082,Z6252,Z1082,Z1082⟩,(R Z2239 u108 108),Z3863,(R Z5381 u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5571 u93 93) u127 127),Z267,Z267⟩,⟨Z1379,Z6885,Z1379,Z1379⟩,Z2825,(R (R Z4732 u124 124) u127 127)⟩,⟨⟨Z490,(R Z5724 u127 127),Z490,Z490⟩,⟨(R u65 Z1692 65),(R Z7074 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u64 Z3220 64),(R (R Z4888 u12 12) u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R Z5970 u4 4) u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),(R Z7508 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3675,(R Z5275 u124 124)⟩,⟨⟨Z1127,(R Z6408 u19 19),Z1127,Z1127⟩,(R (R Z2318 u46 46) u61 61),(R (R Z4044 u12 12) u124 124),(R Z5421 u93 93)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5602 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1421,Z6924,Z1421,Z1421⟩,(R u57 Z2940 57),(R Z4786 u12 12)⟩,⟨⟨Z580,(R (R Z5766 u109 109) u124 124),Z580,Z580⟩,⟨Z1756,(R (R (R Z7198 u11 11) u80 80) u108 108),Z1756,Z1756⟩,Z3376,(R Z4964 u124 124)⟩,⟨⟨(R u84 Z999 84),(R Z6020 u4 4),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2086 57),(R Z7636 u35 35),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3737,Z5317⟩,⟨⟨(R (R (R Z1206 u8 8) u23 23) u56 56),Z6532,(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,(R (R Z2448 u109 109) u127 127),(R Z4252 u127 127),(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z5642 u114 114) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1541 126),Z6972,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2960 121),(R (R Z4826 u12 12) u100 100)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5809 u115 115) u124 124),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1871,(R (R Z7303 u80 80) u108 108),Z1871,Z1871⟩,Z3530,(R Z5041 u127 127)⟩,⟨⟨(R u84 Z1017 84),(R (R Z6176 u11 11) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2171,(R Z7763 u108 108),Z2171,Z2171⟩,Z3805,(R Z5346 u114 114)⟩,⟨⟨(R u120 Z1228 120),(R Z6720 u4 4),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R (R Z2505 u80 80) u108 108) u128 128),(R Z4408 u93 93),(R Z5480 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5497 u114 114) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1265 121),(R (R Z6744 u4 4) u108 108),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z2518 57),(R Z4440 u109 109)⟩,⟨⟨(R u65 Z422 65),(R (R Z5652 u124 124) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1547 u93 93),(R Z6985 u35 35),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4839 u12 12) u100 100)⟩,⟨⟨Z663,(R (R (R Z5826 u109 109) u114 114) u124 124),Z663,Z663⟩,⟨(R Z1919 u109 109),(R Z7322 u19 19),(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3547,(R Z5052 u124 124)⟩,⟨⟨Z1053,(R Z6196 u11 11),Z1053,Z1053⟩,⟨Z2187,(R Z7777 u35 35),Z2187,Z2187⟩,Z3833,(R Z5354 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5524 u93 93) u100 100) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1336,(R (R Z6825 u4 4) u108 108),Z1336,Z1336⟩,Z2766,(R (R Z4648 u109 109) u127 127)⟩,⟨⟨Z479,(R (R Z5692 u100 100) u127 127),Z479,Z479⟩,⟨Z1614,(R Z7055 u19 19),Z1614,Z1614⟩,(R u126 Z3197 126),(R (R Z4868 u12 12) u109 109)⟩,⟨⟨Z774,(R (R Z5859 u114 114) u127 127),Z774,Z774⟩,⟨Z1963,(R (R Z7449 u80 80) u108 108),Z1963,Z1963⟩,Z3595,(R Z5246 u127 127)⟩,⟨⟨Z1103,Z6292,Z1103,Z1103⟩,Z2245,Z3881,(R Z5401 u124 124)⟩⟩,⟨⟨⟨Z287,(R (R Z5582 u93 93) u124 124),Z287,Z287⟩,⟨Z1389,(R Z6897 u108 108),Z1389,Z1389⟩,(R (R Z2877 u115 115) u127 127),(R Z4738 u12 12)⟩,⟨⟨Z525,(R Z5737 u127 127),Z525,Z525⟩,⟨(R u65 Z1701 65),(R Z7097 u19 19),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z4899 u12 12) u124 124)⟩,⟨⟨(R u84 Z892 84),(R Z5984 u4 4),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2030,(R Z7542 u108 108),Z2030,Z2030⟩,Z3696,(R (R Z5290 u109 109) u124 124)⟩,⟨⟨(R u71 Z1165 71),(R Z6428 u19 19),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2390 126),Z4084,(R Z5427 u93 93)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5611 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1428 84),(R Z6937 u80 80),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4798 u12 12) u127 127)⟩,⟨⟨(R Z596 u108 108),(R (R Z5777 u114 114) u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7227 u11 11),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3451,(R Z4989 u124 124)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z6052 u19 19),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u121 Z2119 121),(R Z7656 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3775,(R Z5325 u124 124)⟩,⟨⟨(R u84 Z1213 84),(R Z6554 u108 108),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2453 u109 109) u127 127),(R Z4308 u124 124),(R (R Z5453 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5504 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z6760 u4 4) u11 11) u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4464 u124 124)⟩,⟨⟨Z436,(R Z5665 u100 100),Z436,Z436⟩,⟨Z1560,(R Z6997 u108 108),Z1560,Z1560⟩,(R u57 Z3021 57),(R (R (R Z4847 u12 12) u100 100) u124 124)⟩,⟨⟨Z683,(R (R Z5833 u109 109) u124 124),Z683,Z683⟩,⟨(R Z1923 u109 109),Z7353,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3564,(R Z5207 u127 127)⟩,⟨⟨Z1072,(R Z6212 u11 11),Z1072,Z1072⟩,Z2228,Z3840,Z5363⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5540 u93 93) u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1340,(R (R Z6849 u4 4) u35 35),Z1340,Z1340⟩,Z2771,(R Z4672 u127 127)⟩,⟨⟨Z483,(R (R (R Z5701 u100 100) u115 115) u127 127),Z483,Z483⟩,⟨Z1643,Z7059,Z1643,Z1643⟩,(R u126 Z3205 126),(R (R Z4874 u12 12) u124 124)⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R (R (R Z5868 u115 115) u124 124) u127 127),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1975,(R (R (R Z7470 u35 35) u80 80) u108 108),Z1975,Z1975⟩,Z3635,(R (R Z5257 u100 100) u127 127)⟩,⟨⟨Z1114,(R (R Z6334 u80 80) u108 108),Z1114,Z1114⟩,Z2253,(R Z3984 u12 12),(R (R Z5410 u115 115) u124 124)⟩⟩,⟨⟨⟨Z292,(R Z5588 u100 100),Z292,Z292⟩,⟨Z1393,(R Z6906 u11 11),Z1393,Z1393⟩,(R u120 Z2914 120),(R (R Z4772 u12 12) u100 100)⟩,⟨⟨(R Z540 u67 67),(R (R Z5746 u115 115) u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1712,(R Z7124 u108 108),Z1712,Z1712⟩,(R u64 (R u62 Z3280 62) 64),(R Z4935 u124 124)⟩,⟨⟨Z907,(R Z5992 u4 4),Z907,Z907⟩,⟨(R u120 Z2059 120),(R Z7591 u19 19),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3712,(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R u71 Z1172 71),Z6456,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2401,(R Z4116 u124 124),Z5433⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5623 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1437 84),Z6951,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u121 Z2953 121),(R (R Z4807 u12 12) u114 114)⟩,⟨⟨Z609,(R (R Z5788 u124 124) u127 127),Z609,Z609⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R Z7261 u11 11) u108 108),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,Z3458,(R Z5006 u114 114)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z6106,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2136,Z7697,Z2136,Z2136⟩,Z3782,(R (R Z5339 u93 93) u127 127)⟩,⟨⟨(R u120 (R u84 Z1221 84) 120),(R (R Z6638 u35 35) u108 108),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,Z2463,(R Z4340 u109 109),(R Z5462 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5513 u93 93) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1302,(R Z6770 u4 4),Z1302,Z1302⟩,(R (R Z2634 u35 35) u52 52),(R u3 Z4525 3)⟩,⟨⟨Z467,(R Z5673 u100 100),Z467,Z467⟩,⟨(R Z1600 u93 93),Z7010,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u57 Z3031 57),(R (R Z4857 u12 12) u124 124)⟩,⟨⟨(R Z702 u80 80),(R (R Z5842 u114 114) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1931,Z7364,Z1931,Z1931⟩,Z3570,(R Z5231 u93 93)⟩,⟨⟨Z1076,Z6240,Z1076,Z1076⟩,(R Z2236 u108 108),Z3859,Z5375⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5564 u93 93) u109 109) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1372,(R (R Z6864 u4 4) u35 35),Z1372,Z1372⟩,(R u126 (R u120 Z2812 120) 126),(R Z4716 u124 124)⟩,⟨⟨Z487,Z5710,Z487,Z487⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z7068 u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u126 Z3209 126),(R (R (R Z4881 u12 12) u109 109) u124 124)⟩,⟨⟨(R u65 Z847 65),(R (R Z5962 u4 4) u11 11),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2012 71),(R Z7491 u19 19),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3658,Z5270⟩,⟨⟨Z1124,(R Z6386 u108 108),Z1124,Z1124⟩,(R Z2265 u12 12),(R Z4000 u12 12),(R (R Z5417 u124 124) u127 127)⟩⟩,⟨⟨⟨Z296,(R (R Z5596 u100 100) u124 124),Z296,Z296⟩,⟨Z1401,Z6921,Z1401,Z1401⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4783 u12 12) u127 127)⟩,⟨⟨(R Z545 u67 67),(R Z5755 u114 114),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1729,(R (R Z7154 u35 35) u108 108),Z1729,Z1729⟩,Z3341,(R Z4951 u127 127)⟩,⟨⟨(R (R Z969 u67 67) u115 115),(R (R Z6014 u4 4) u108 108),(R (R Z969 u67 67) u115 115),(R (R Z969 u67 67) u115 115)⟩,⟨(R u120 Z2076 120),(R Z7597 u19 19),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3722,(R Z5308 u124 124)⟩,⟨⟨Z1182,Z6512,Z1182,Z1182⟩,Z2413,Z4240,(R Z5437 u114 114)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5636 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6956,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2957 121),(R (R Z4816 u12 12) u93 93)⟩,⟨⟨(R Z647 u109 109),(R Z5801 u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z7297 u80 80),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,Z3473,(R Z5028 u127 127)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z6154 u108 108),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7727 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3789,Z5343⟩,⟨⟨(R u84 Z1225 84),(R Z6713 u4 4),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2501 u108 108) u128 128),(R (R u3 Z4369 3) u93 93),(R Z5471 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z5517 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6794 u4 4),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R (R Z2741 u54 54) u61 61),(R Z4584 u124 124)⟩,⟨⟨Z473,(R (R (R Z5685 u100 100) u109 109) u124 124),Z473,Z473⟩,⟨(R (R Z1605 u93 93) u127 127),Z7024,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u64 Z3078 64),(R Z4861 u12 12)⟩,⟨⟨(R u71 Z746 71),(R Z5849 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7413 u19 19) u80 80),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3589,Z5237⟩,⟨⟨Z1088,Z6256,Z1088,Z1088⟩,(R Z2240 u108 108),Z3864,(R Z5388 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z5575 u93 93) u114 114) u124 124),(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,⟨Z1384,Z6887,Z1384,Z1384⟩,Z2836,(R Z4734 u12 12)⟩,⟨⟨Z491,(R (R Z5730 u109 109) u124 124),Z491,Z491⟩,⟨(R u65 Z1694 65),(R (R Z7078 u80 80) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u64 Z3221 64),(R (R (R Z4892 u12 12) u114 114) u124 124)⟩,⟨⟨Z859,(R (R Z5972 u4 4) u80 80),Z859,Z859⟩,⟨(R u71 Z2019 71),(R Z7515 u35 35),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3677,(R Z5276 u127 127)⟩,⟨⟨Z1128,(R Z6410 u19 19),Z1128,Z1128⟩,(R (R Z2319 u46 46) u61 61),Z4060,(R (R Z5423 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5606 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1422 84),(R Z6928 u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u57 Z2941 57),(R Z4790 u12 12)⟩,⟨⟨Z586,(R (R Z5767 u109 109) u127 127),Z586,Z586⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z7203 u11 11),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z3380,(R Z4965 u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z6028 u4 4),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u57 Z2089 57),(R Z7639 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3738,Z5318⟩,⟨⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),Z6538,(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,(R Z2449 u109 109),Z4256,(R Z5442 u127 127)⟩⟩,⟨⟨⟨(R Z386 u80 80),(R (R Z5645 u115 115) u124 124),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1542 126),(R Z6975 u35 35),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2961 121),(R Z4829 u12 12)⟩,⟨⟨Z652,(R (R Z5810 u115 115) u127 127),Z652,Z652⟩,⟨Z1879,Z7308,Z1879,Z1879⟩,Z3531,(R (R Z5045 u114 114) u124 124)⟩,⟨⟨Z1023,(R Z6180 u11 11),Z1023,Z1023⟩,⟨Z2180,(R Z7769 u35 35),Z2180,Z2180⟩,Z3806,(R Z5347 u115 115)⟩,⟨⟨Z1235,(R (R Z6727 u4 4) u108 108),Z1235,Z1235⟩,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R Z4416 u93 93) u124 124),(R (R Z5486 u109 109) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22065 ok22065)
