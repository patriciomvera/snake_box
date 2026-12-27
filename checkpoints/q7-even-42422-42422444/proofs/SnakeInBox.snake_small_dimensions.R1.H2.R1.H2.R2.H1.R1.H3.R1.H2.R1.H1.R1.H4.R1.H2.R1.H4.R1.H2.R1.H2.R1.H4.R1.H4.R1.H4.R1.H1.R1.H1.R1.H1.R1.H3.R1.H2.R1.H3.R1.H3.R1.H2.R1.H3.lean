import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s28275 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12483657867) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 136350985551926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1794259) (lf 1103486373048336416) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 828755801064947750) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 136352327729163) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 116554944118838) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 1103496271203270726) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 12013707411) (lf 12886311068) (lf 12013707411) (lf 12013707411)) (node (lf 13758931077) (lf 1008926176184107098) (lf 13758931077) (lf 13758931077)) (node (lf 6913040483) (lf 8560262102494514708488) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 1302559) (lf 1117024659453182064) (lf 1302559) (lf 1302559)) (node (lf 121509793849485) (lf 1080990361923141732) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040681643) (lf 891813891221798932) (lf 16040681643) (lf 16040681643)) (lf 3449251))) (node (node (node (lf 1204359) (lf 126455380754443) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331929636) (lf 131954281644144) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 9003002017000365523092) (lf 1103512761596231716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 118759604551728) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552966797) (lf 1080980468130512980) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816351084699) (lf 119859653853274) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 5460866824533992112136) (lf 14832738461) (lf 14832738461)) (lf 3162395)) (node (node (lf 85771907383428) (lf 136349911810102) (lf 85771907383428) (lf 85771907383428)) (node (lf 14564253893) (lf 1144046259633373296) (lf 14564253893) (lf 14564253893)) (node (lf 57731273252903) (lf 8559955859918876213260) (lf 57731273252903) (lf 57731273252903)) (lf 3539285)) (node (node (lf 12819095707) (lf 136347495350312) (lf 12819095707) (lf 12819095707)) (node (lf 5302214727) (lf 134699301601288) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143398363182) (lf 738672805482364950) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 10469310471))) (node (node (node (lf 2483134469) (lf 126453166161974) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 1144030865128407124) (lf 130303739125925) (lf 130303739125925)) (node (lf 16577519767) (lf 1103490771766001706) (lf 16577519767) (lf 16577519767)) (lf 2007261)) (node (node (lf 1433739) (lf 1144034161180262490) (lf 1433739) (lf 1433739)) (node (lf 140200551866527) (lf 1035944475010842708) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862863) (lf 675614714117668872) (lf 140202833862863) (lf 140202833862863)) (lf 3162411)) (node (node (lf 5972959253) (lf 12886179940) (lf 5972959253) (lf 5972959253)) (node (lf 14564335753) (lf 981901273710936148) (lf 14564335753) (lf 14564335753)) (node (lf 127008828350631) (lf 936825693676109836) (lf 127008828350631) (lf 127008828350631)) (lf 3375461)) (node (node (lf 1008894837821505680) (lf 981896874993221672) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1712209) (lf 134702523580428) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 6125057707475405668378) (lf 17114718383) (lf 17114718383)) (lf 10470121572))) (node (node (node (lf 188423) (lf 136351925075979) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 1144046258291196016) (lf 4228243495) (lf 4228243495)) (node (lf 16711950553) (lf 134704134553680) (lf 16711950553) (lf 16711950553)) (lf 3187075)) (node (node (lf 3288604689) (lf 1144040757645852683) (lf 3288604689) (lf 3288604689)) (node (lf 13356277955) (lf 1117019163908309094) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457250336) (lf 7674584199774221926408) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408183)) (node (node (lf 8043618172539944263818) (lf 1117009266290393172) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14698520779) (lf 9372062998708729348180) (lf 14698520779) (lf 14698520779)) (node (lf 62129454243881) (lf 7231862348601457147924) (lf 62129454243881) (lf 62129454243881)) (lf 3309935)) (node (node (lf 8338730055520019054755) (lf 1080987063388209192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16174948557) (lf 1103512760522489876) (lf 16174948557) (lf 16174948557)) (node (lf 132507124990184) (lf 7969741125347505913888) (lf 132507124990184) (lf 132507124990184)) (lf 116557561364520)))) (node (node (node (node (lf 286731) (lf 112161729380363) (lf 286731) (lf 286731)) (node (lf 126455515504774) (lf 116560716202068) (lf 126455515504774) (lf 126455515504774)) (node (lf 14698569875) (lf 1103509462792863776) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 882806693175001126) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 954875276826345483) (lf 1155085) (lf 1155085)) (node (lf 169328146415636) (lf 119853479051318) (lf 169328146415636) (lf 169328146415636)) (node (lf 999920078253801626) (lf 1103512763877933126) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260685)) (node (node (lf 14161207443) (lf 123156846313568) (lf 14161207443) (lf 14161207443)) (node (lf 1468216364241534982) (lf 1117012567241195610) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 15504007363) (lf 6051198665889813790732) (lf 15504007363) (lf 15504007363)) (lf 3391821)) (node (node (lf 6375612447) (lf 112161729380392) (lf 6375612447) (lf 6375612447)) (node (lf 130305886822541) (lf 1144046255204073572) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857723052202) (lf 7674728321559367811092) (lf 130857723052202) (lf 130857723052202)) (lf 3187075))) (node (node (node (lf 1335435) (lf 136350985551883) (lf 1335435) (lf 1335435)) (node (lf 1342097980609806346) (lf 1008918478260535372) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14564352151) (lf 1103486373450989606) (lf 14564352151) (lf 14564352151)) (node (lf 2023655) (lf 1044953873154637912) (lf 2023655) (lf 2023655))) (node (node (lf 7527046286980976582794) (lf 1144030862645379156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102816283967642) (lf 136352328269944) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825498701903) (lf 7674476113383164837896) (lf 69825498701903) (lf 69825498701903)) (lf 3293467)) (node (node (lf 116558702747780) (lf 116560716070996) (lf 116558702747780) (lf 116558702747780)) (node (lf 15638077639) (lf 8486457149184428113996) (lf 15638077639) (lf 15638077639)) (node (lf 108203214782563847118798886) (lf 7674521151578461880332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473755)) (node (node (lf 14966841503) (lf 123157785346088) (lf 14966841503) (lf 14966841503)) (node (lf 7449731143) (lf 1103490769484300296) (lf 7449731143) (lf 7449731143)) (node (lf 16175194343) (lf 7969741119849947774998) (lf 16175194343) (lf 16175194343)) (lf 11544002695))) (node (node (node (lf 4630814725) (lf 139646432886795) (lf 4630814725) (lf 4630814725)) (node (lf 129753983303844) (lf 123156845854816) (lf 129753983303844) (lf 129753983303844)) (node (lf 1108004269683425430) (lf 134703328297008) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 69826438225983)) (node (node (lf 1695879) (lf 1117015860944044043) (lf 1695879) (lf 1695879)) (node (lf 1144019871287591070) (lf 119859250495578) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14967070879) (lf 6051225685288554807304) (lf 14967070879) (lf 14967070879)) (lf 3178801)) (node (node (lf 1270031589404983306) (lf 139650862907518) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 972891882010476680) (lf 8855446078252865290324) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 135805189808295) (lf 7969903243938975268876) (lf 135805189808295) (lf 135805189808295)) (lf 3506533)) (node (node (lf 1335331) (lf 1080976068271767592) (lf 1335331) (lf 1335331)) (node (lf 62128917192721) (lf 1103509461450686476) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 8191120065332397817882) (lf 1974385) (lf 1974385)) (lf 136349911810059))) (node (node (node (lf 1237127) (lf 116561118134283) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 123157785346102) (lf 12819226795) (lf 12819226795)) (node (lf 16711950553) (lf 134706147819630) (lf 16711950553) (lf 16711950553)) (lf 3293443)) (node (node (lf 10805715085) (lf 12483526696) (lf 10805715085) (lf 10805715085)) (node (lf 15235375299) (lf 981896881838440524) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 7969741112153366380552) (lf 123710025179345) (lf 123710025179345)) (lf 3244351)) (node (node (lf 88521223397517) (lf 1080983767806247002) (lf 88521223397517) (lf 88521223397517)) (node (lf 1679437) (lf 9150621008329054142554) (lf 1679437) (lf 1679437)) (node (lf 66527500738601) (lf 747678905225494548) (lf 66527500738601) (lf 66527500738601)) (lf 3441009)) (node (node (lf 10773348921001831055364) (lf 139646433263656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16175079633) (lf 134702523662358) (lf 16175079633) (lf 16175079633)) (node (lf 974947) (lf 1044936279357980704) (lf 974947) (lf 974947)) (lf 6711214091)))) (node (node (node (node (lf 548899) (lf 119858310889483) (lf 548899) (lf 548899)) (node (lf 57727112241189) (lf 136351925502072) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531272257522515988) (lf 134702523777060) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023543) (lf 972878685722574886) (lf 2023543) (lf 2023543))) (node (node (lf 95117487743109) (lf 1080976068271767563) (lf 95117487743109) (lf 95117487743109)) (node (lf 1573049) (lf 126450683117622) (lf 1573049) (lf 1573049)) (node (lf 14832853205) (lf 1103512764146368586) (lf 14832853205) (lf 14832853205)) (lf 3244303)) (node (node (lf 1220629) (lf 136350985846904) (lf 1220629) (lf 1220629)) (node (lf 12027736546106338197510) (lf 1117015865776078944) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731139018789) (lf 828743704692031500) (lf 57731139018789) (lf 57731139018789)) (lf 3211601)) (node (node (lf 4228112407) (lf 126455380754472) (lf 4228112407) (lf 4228112407)) (node (lf 8707854109071898132620) (lf 1103458883646619656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 7969930269934786052116) (lf 1941709) (lf 1941709)) (lf 3383707))) (node (node (node (lf 1597603) (lf 12482691083) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 1117004869317623884) (lf 102815948431523) (lf 102815948431523)) (node (lf 16577667271) (lf 1103496269055787046) (lf 16577667271) (lf 16577667271)) (lf 206716307161176)) (node (node (lf 647215) (lf 119856096378970) (lf 647215) (lf 647215)) (node (lf 69823216672799) (lf 1008918479200059468) (lf 69823216672799) (lf 69823216672799)) (node (lf 12913288357382577569822) (lf 6124985639985762959368) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3162407)) (node (node (lf 86871553228934) (lf 126456320720998) (lf 86871553228934) (lf 86871553228934)) (node (lf 15637995657) (lf 9150593979034708475980) (lf 15637995657) (lf 15637995657)) (node (lf 128108608643239) (lf 6125039685380314759180) (lf 128108608643239) (lf 128108608643239)) (lf 3318163)) (node (node (lf 1297089471455674384) (lf 136351925076008) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14966989007) (lf 1103503963624030216) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735783) (lf 972878684648833046) (lf 140203907735783) (lf 140203907735783)) (lf 12483526791))) (node (node (node (lf 13221568645) (lf 119859250782298) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 126455380754532) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 134704670638128) (lf 66526963769429) (lf 66526963769429)) (lf 140204310388959)) (node (node (lf 7600842271574581133446) (lf 131948912345099) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953567416) (lf 1035951072080609376) (lf 12953567416) (lf 12953567416)) (node (lf 17114587295) (lf 828750301493461000) (lf 17114587295) (lf 17114587295)) (lf 3309873)) (node (node (lf 102814874558611) (lf 1035940074951065676) (lf 102814874558611) (lf 102814874558611)) (node (lf 1044953874766004360) (lf 1080980466318475348) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9076843046387410583718) (lf 828744804740546580) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424615)) (node (node (lf 11208532131) (lf 1035944469373550632) (lf 11208532131) (lf 11208532131)) (node (lf 12396716473473078755344) (lf 1103472078591655956) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129454063665) (lf 7231862355198526914592) (lf 62129454063665) (lf 62129454063665)) (lf 3624206347))) (node (node (node (lf 2751602697) (lf 12886007908) (lf 2751602697) (lf 2751602697)) (node (lf 16040583343) (lf 136352327729206) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275482) (lf 1103503967247908926) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3514795)) (node (node (lf 14027071633) (lf 123155772080168) (lf 14027071633) (lf 14027071633)) (node (lf 55531042086981) (lf 1144026468424073292) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 936849886690279432) (lf 123709890896033) (lf 123709890896033)) (lf 3195205)) (node (node (lf 121506572230797) (lf 1080987066341130336) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535388872717) (lf 1080987063388242016) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 7674593213570546450452) (lf 16175145191) (lf 16175145191)) (lf 3359091)) (node (node (lf 94569074278532) (lf 1117024657037197352) (lf 94569074278532) (lf 94569074278532)) (node (lf 8855446076609906966672) (lf 1103475377529241626) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811059) (lf 8560036937906308562980) (lf 811059) (lf 811059)) (lf 131948911853575)))) (node (node (node (node (lf 1204357) (lf 11543830628) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 119859653738586) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311307415701) (lf 1103496268921569316) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 7969876236634862157862) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552868493) (lf 116554944118795) (lf 112711552868493) (lf 112711552868493)) (node (lf 16644571321) (lf 1117019159478976566) (lf 16644571321) (lf 16644571321)) (node (lf 15101305037) (lf 1103509466550960216) (lf 15101305037) (lf 15101305037)) (lf 3227927)) (node (node (lf 696341) (lf 116558702215222) (lf 696341) (lf 696341)) (node (lf 1695943) (lf 1080990367291932774) (lf 1695943) (lf 1695943)) (node (lf 1603338648727093284) (lf 7453151215494289850380) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3375445)) (node (node (lf 10805829783) (lf 112155286749224) (lf 10805829783) (lf 10805829783)) (node (lf 5436465227) (lf 1103469878763061256) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 828750302432985110) (lf 15906480301) (lf 15906480301)) (lf 3506559))) (node (node (node (lf 1409359877) (lf 9060515894) (lf 1409359877) (lf 1409359877)) (node (lf 12550791339) (lf 116559776088148) (lf 12550791339) (lf 12550791339)) (node (lf 14161600663) (lf 1103512761730449446) (lf 14161600663) (lf 14161600663)) (lf 1121531563521933528)) (node (node (lf 1302673) (lf 1080983766665396314) (lf 1302673) (lf 1302673)) (node (lf 140200686117051) (lf 1144026468021420108) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025195679) (lf 8559955857719852957704) (lf 123710025195679) (lf 123710025195679)) (lf 3326247)) (node (node (lf 2214780937) (lf 112163072213068) (lf 2214780937) (lf 2214780937)) (node (lf 15638143173) (lf 1144026463994675276) (lf 15638143173) (lf 15638143173)) (node (lf 135805324288167) (lf 7969714092754625363980) (lf 135805324288167) (lf 135805324288167)) (lf 3440993)) (node (node (lf 106113677893777) (lf 12885721128) (lf 106113677893777) (lf 106113677893777)) (node (lf 16040714443) (lf 1103466580496564236) (lf 16040714443) (lf 16040714443)) (node (lf 17114718439) (lf 7674755344256643710998) (lf 17114718439) (lf 17114718439)) (lf 116558702633044))) (node (node (node (lf 11074183301) (lf 126456320548966) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1080990365949755494) (lf 7449485359) (lf 7449485359)) (node (lf 15101272277) (lf 134702926594110) (lf 15101272277) (lf 15101272277)) (lf 140204243271870)) (node (node (lf 5435957261) (lf 1080990361923141643) (lf 5435957261) (lf 5435957261)) (node (lf 1597507) (lf 126456320278628) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 828752500516749320) (lf 53332689952801) (lf 53332689952801)) (lf 3473717)) (node (node (lf 120409073901723) (lf 1008922875233304660) (lf 120409073901723) (lf 120409073901723)) (node (lf 12175256455500754599946) (lf 9150621005030519259220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129454243941) (lf 828750302298767380) (lf 62129454243941) (lf 62129454243941)) (lf 3162479)) (node (node (lf 11476983971) (lf 1008926169741606952) (lf 11476983971) (lf 11476983971)) (node (lf 15101206735) (lf 1103490770289606676) (lf 15101206735) (lf 15101206735)) (node (lf 132507192107241) (lf 828753601639006240) (lf 132507192107241) (lf 132507192107241)) (lf 112159514787880))) (node (node (node (lf 106507) (lf 126456722931723) (lf 106507) (lf 106507)) (node (lf 11216124826914795094032) (lf 112156897542198) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610379350171) (lf 1103503967650562116) (lf 122610379350171) (lf 122610379350171)) (lf 3211529)) (node (node (lf 1812111379) (lf 136349911810088) (lf 1812111379) (lf 1812111379)) (node (lf 11953940565910645915652) (lf 1035944475413495892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1013431976714698912) (lf 7674728314962298044424) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227975)) (node (node (lf 990879889489084564) (lf 136349911810148) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 114912724082885) (lf 9150621011627589025888) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960203) (lf 101165002260500) (lf 16040960203) (lf 16040960203)) (lf 3252619)) (node (node (lf 88858040197222780681601030) (lf 116559775957046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1745107) (lf 1103472079396962336) (lf 1745107) (lf 1745107)) (node (lf 2007267) (lf 972878685588357156) (lf 2007267) (lf 2007267)) (lf 136348502523944))))) (node (node (node (node (node (lf 286725) (lf 12886310919) (lf 286725) (lf 286725)) (node (lf 95668720124038) (lf 139649520484406) (lf 95668720124038) (lf 95668720124038)) (node (lf 1728707) (lf 1103489671583268896) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 101166210220070) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 139650862735486) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 1035944469373550646) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 1103500669249847366) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 14161191059) (lf 112161730035788) (lf 14161191059) (lf 14161191059)) (node (lf 14295801989) (lf 119859653148762) (lf 14295801989) (lf 14295801989)) (node (lf 6778806339) (lf 5534689831825006821388) (lf 6778806339) (lf 6778806339)) (lf 3244363)) (node (node (lf 2214846491) (lf 1144050655263965304) (lf 2214846491) (lf 2214846491)) (node (lf 114912724033677) (lf 1117019159478976612) (lf 114912724033677) (lf 114912724033677)) (node (lf 15235375275) (lf 936849887495585812) (lf 15235375275) (lf 15235375275)) (lf 3473785))) (node (node (node (lf 1335431) (lf 131952938975243) (lf 1335431) (lf 1335431)) (node (lf 10920940888539839889416) (lf 136352328155256) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 9003002018649834291348) (lf 1103475378334548006) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2040055) (lf 127555697705008) (lf 2040055) (lf 2040055))) (node (node (lf 6346382602072256233604) (lf 1117009264881107028) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 104466155454634) (lf 123158188736608) (lf 104466155454634) (lf 104466155454634)) (node (lf 8265136760400524181660) (lf 6051162634893771505672) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195163)) (node (node (lf 116558702747794) (lf 139648446742582) (lf 116558702747794) (lf 116558702747794)) (node (lf 15637995717) (lf 1144050657679884408) (lf 15637995717) (lf 15637995717)) (node (lf 56631493189671) (lf 8781316788803793485836) (lf 56631493189671) (lf 56631493189671)) (lf 3359067)) (node (node (lf 14966579355) (lf 12886425640) (lf 14966579355) (lf 14966579355)) (node (lf 6375989323) (lf 134702523547656) (lf 6375989323) (lf 6375989323)) (node (lf 13503584177088541343790) (lf 7969732112650693017622) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 10470088744))) (node (node (node (lf 4630618117) (lf 131950455947318) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 119858310971482) (lf 130303739125901) (lf 130303739125901)) (node (lf 1108007568621060294) (lf 1103509463463952426) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 1941725)) (node (node (lf 1695883) (lf 123152013983755) (lf 1695883) (lf 1695883)) (node (lf 864796144299262110) (lf 1080980471284629588) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140202833862815) (lf 828744803935240200) (lf 140202833862815) (lf 140202833862815)) (lf 3195179)) (node (node (lf 5972860937) (lf 126456723374182) (lf 5972860937) (lf 5972860937)) (node (lf 15638077577) (lf 8855419056655101018196) (lf 15638077577) (lf 15638077577)) (node (lf 135805726941383) (lf 936849886958714892) (lf 135805726941383) (lf 135805726941383)) (lf 3391845)) (node (node (lf 1008911880453079196) (lf 1008918473160097832) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 53331750412365) (lf 1103490769752735756) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 738675004505620506) (lf 140203773452495) (lf 140203773452495)) (lf 126454307283046))) (node (node (node (lf 319495) (lf 136351925231736) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1144050656337707128) (lf 7449468967) (lf 7449468967)) (node (lf 2040025) (lf 134704671424600) (lf 2040025) (lf 2040025)) (lf 3195139)) (node (node (lf 5436088337) (lf 1144050653854679160) (lf 5436088337) (lf 5436088337)) (node (lf 13624713411) (lf 1117024661466447984) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 7969732104954111623176) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424567)) (node (node (lf 8043618171440365453450) (lf 1144030864054665300) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14698537163) (lf 1035947767908565082) (lf 14698537163) (lf 14698537163)) (node (lf 66527500754985) (lf 7305649324896429572116) (lf 66527500754985) (lf 66527500754985)) (lf 3342703)) (node (node (lf 1351717) (lf 126450683117608) (lf 1351717) (lf 1351717)) (node (lf 14027432081) (lf 1103472078725873686) (lf 14027432081) (lf 14027432081)) (node (lf 132507124990160) (lf 7969759139746015428640) (lf 132507124990160) (lf 132507124990160)) (lf 123154362794024)))) (node (node (node (node (lf 548875) (lf 116559775956999) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 119859251085402) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734814781461) (lf 1103473179177041956) (lf 46734814781461) (lf 46734814781461)) (node (lf 1108019663920054450) (lf 891813892429758502) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1206973497100812292) (lf 981896878013235276) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34638307581975) (lf 123152013983798) (lf 34638307581975) (lf 34638307581975)) (node (lf 990912328639266970) (lf 1103496271471706186) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326221)) (node (node (lf 12013756563) (lf 11544002660) (lf 12013756563) (lf 12013756563)) (node (lf 12027736546106338197510) (lf 1144034165005467738) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007331) (lf 6124985642184786214924) (lf 15504007331) (lf 15504007331)) (lf 3440973)) (node (node (lf 2080595991) (lf 116559775957032) (lf 2080595991) (lf 2080595991)) (node (lf 8707854109071898132676) (lf 1144050653250650212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 129757540335786) (lf 7969885233938512265236) (lf 129757540335786) (lf 129757540335786)) (lf 3219847))) (node (node (node (lf 1597579) (lf 136350985707640) (lf 1597579) (lf 1597579)) (node (lf 1342097980609806346) (lf 112161729577036) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14967054535) (lf 1103489671985922086) (lf 14967054535) (lf 14967054535)) (node (lf 2039929) (lf 1044957171689521246) (lf 2039929) (lf 2039929))) (node (node (lf 253969) (lf 1008926169741606923) (lf 253969) (lf 253969)) (node (lf 855786745484361882) (lf 139650863153278) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701855) (lf 5534689829625983565832) (lf 69825498701855) (lf 69825498701855)) (lf 3178785)) (node (node (lf 1237015) (lf 119859250954330) (lf 1237015) (lf 1237015)) (node (lf 14027382921) (lf 9150539935839179931724) (lf 14027382921) (lf 14027382921)) (node (lf 108203214755541699262988326) (lf 7969669056758351577100) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211615)) (node (node (lf 1318945) (lf 12483067944) (lf 1318945) (lf 1318945)) (node (lf 7449862223) (lf 1103492968507588616) (lf 7449862223) (lf 7449862223)) (node (lf 17114734831) (lf 972859988790083606) (lf 17114734831) (lf 17114734831)) (lf 11544002571))) (node (node (node (lf 9463472261) (lf 12886425611) (lf 9463472261) (lf 9463472261)) (node (lf 129753983303820) (lf 1035951071141085280) (lf 129753983303820) (lf 129753983303820)) (node (lf 1108007568620961942) (lf 134703462531120) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1720444884563640414)) (node (node (lf 1433759) (lf 126452897726564) (lf 1433759) (lf 1433759)) (node (lf 1144019321196232862) (lf 1080983769819512922) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699612367) (lf 6051252706886319079432) (lf 140202699612367) (lf 140202699612367)) (lf 3211569)) (node (node (lf 10404368998033136959498) (lf 954875281658249292) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1044949476048404616) (lf 9150593983432754987092) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870068535266394310) (lf 5903633724897170210836) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539301)) (node (node (lf 2617548835) (lf 1117004865827602472) (lf 2617548835) (lf 2617548835)) (node (lf 12396644407632502292496) (lf 1103512759985618956) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856913489) (lf 7969876230037792391194) (lf 62129856913489) (lf 62129856913489)) (lf 139648446816382))) (node (node (node (lf 1368199) (lf 116561118584916) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 12483067958) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 1103489673596534846) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 14026940557) (lf 112160655638568) (lf 14026940557) (lf 14026940557)) (node (lf 8338874188302428700867) (lf 1008918479602712652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 101164196954120) (lf 123710025179297) (lf 123710025179297)) (lf 3350935)) (node (node (lf 121506840682651) (lf 1117012564825276506) (lf 121506840682651) (lf 121506840682651)) (node (lf 44535388921925) (lf 9150666044325327929434) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 828753600833699860) (lf 66528037642281) (lf 66528037642281)) (lf 3457393)) (node (node (lf 94569074278532) (lf 1080990361923141672) (lf 94569074278532) (lf 94569074278532)) (node (lf 15101206673) (lf 1103489670912180246) (lf 15101206673) (lf 15101206673)) (node (lf 974931) (lf 8560262115688654241824) (lf 974931) (lf 974931)) (lf 9328951336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123156846141536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 139650460385406) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531270608053633044) (lf 1103489671851704356) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523817079) (lf 999900283486847014) (lf 8523817079) (lf 8523817079))) (node (node (lf 112709673787525) (lf 981901276059746388) (lf 112709673787525) (lf 112709673787525)) (node (lf 16644571321) (lf 131948912345142) (lf 16644571321) (lf 16644571321)) (node (lf 14832853197) (lf 1103500669920936016) (lf 14832853197) (lf 14832853197)) (lf 3260687)) (node (node (lf 172051) (lf 139649520730238) (lf 172051) (lf 172051)) (node (lf 13893165251) (lf 1144037463540351072) (lf 13893165251) (lf 13893165251)) (node (lf 1603338648727339076) (lf 7010429357724455305228) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3244369)) (node (node (lf 6375596055) (lf 131952938975272) (lf 6375596055) (lf 6375596055)) (node (lf 8707854107422429315212) (lf 1103463281693196296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941677) (lf 8560262109091584475156) (lf 1941677) (lf 1941677)) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 12885344267) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 1144026467081896012) (lf 11611234467) (lf 11611234467)) (node (lf 14564253847) (lf 1103500667102363686) (lf 14564253847) (lf 14564253847)) (lf 206716307046488)) (node (node (lf 81605370723245044590002182) (lf 1035947770123173978) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1432179319744348190) (lf 112162669101132) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101321435) (lf 666607514862911496) (lf 15101321435) (lf 15101321435)) (lf 3227943)) (node (node (lf 2214780949) (lf 131953878859888) (lf 2214780949) (lf 2214780949)) (node (lf 14564335813) (lf 1035940071327170636) (lf 14564335813) (lf 14564335813)) (node (lf 135805726957799) (lf 7231844329804901122060) (lf 135805726957799) (lf 135805726957799)) (lf 3342687)) (node (node (lf 106113677910173) (lf 112163071557672) (lf 106113677910173) (lf 106113677910173)) (node (lf 16040730831) (lf 1103509461182251016) (lf 16040730831) (lf 16040730831)) (node (lf 132507192058031) (lf 1044936278686892054) (lf 132507192058031) (lf 132507192058031)) (lf 12483526667))) (node (node (node (lf 10000375941) (lf 123157785665632) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 131952938975332) (lf 3288719403) (lf 3288719403)) (node (lf 6510288981) (lf 134705073340464) (lf 6510288981) (lf 6510288981)) (lf 140204310388927)) (node (node (lf 1187857) (lf 131950724382820) (lf 1187857) (lf 1187857)) (node (lf 106115624272032) (lf 1080987068354396256) (lf 106115624272032) (lf 106115624272032)) (node (lf 9371954918371161129118) (lf 7969714090555602108424) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326257)) (node (node (lf 120407060603027) (lf 1080976071224852556) (lf 120407060603027) (lf 120407060603027)) (node (lf 1663051) (lf 1117009263874310228) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 7969669061156398088212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457383)) (node (node (lf 11476967587) (lf 1080980466318344232) (lf 11476967587) (lf 11476967587)) (node (lf 14027448525) (lf 1103473178103300116) (lf 14027448525) (lf 14027448525)) (node (lf 1657386792662138960) (lf 7674584212968361459744) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 12886007848))) (node (node (node (lf 9740061023700435124228) (lf 12885721099) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695688745) (lf 954875276826345526) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558297154224209946) (lf 1103509464806129726) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3547567)) (node (node (lf 936836693155217544) (lf 10469802024) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 46734412128261) (lf 981901279884951636) (lf 46734412128261) (lf 46734412128261)) (node (lf 123709622460577) (lf 972878683709308936) (lf 123709622460577) (lf 123709622460577)) (lf 3227973)) (node (node (lf 88521223348365) (lf 1144037461124431968) (lf 88521223348365) (lf 88521223348365)) (node (lf 1495239061920104516) (lf 1117015860944076896) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712016103) (lf 7969741118750436147220) (lf 16712016103) (lf 16712016103)) (lf 3391859)) (node (node (lf 11544076420) (lf 1144046255204073512) (lf 11544076420) (lf 11544076420)) (node (lf 1728595) (lf 134700509560858) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 101166076002340) (lf 679987) (lf 679987)) (lf 131950455947304)))) (node (node (node (node (lf 1335429) (lf 11543543819) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 123158188621920) (lf 57727649128485) (lf 57727649128485)) (node (lf 9003002018649834406084) (lf 1103500666968145956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 7969885243834116915238) (lf 8523800631) (lf 8523800631))) (node (node (lf 95118293049477) (lf 116557561495636) (lf 95118293049477) (lf 95118293049477)) (node (lf 16644571321) (lf 1144040757645852726) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 1103512765085892696) (lf 15101304989) (lf 15101304989)) (lf 3277079)) (node (node (lf 5704425477) (lf 123155772080182) (lf 5704425477) (lf 5704425477)) (node (lf 15503843527) (lf 1117019164310962278) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 7674512144379207122956) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 12819112095) (lf 116553870131240) (lf 12819112095) (lf 12819112095)) (node (lf 5436465223) (lf 1103472077786349576) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 7969714098252183502870) (lf 1957999) (lf 1957999)) (lf 3539327))) (node (node (node (lf 2483101701) (lf 6711328779) (lf 2483101701) (lf 2483101701)) (node (lf 12550758563) (lf 1035944474071318612) (lf 12550758563) (lf 12550758563)) (node (lf 16577716423) (lf 134701583302698) (lf 16577716423) (lf 16577716423)) (lf 1121531563521802424)) (node (node (lf 1433745) (lf 1117012563415990362) (lf 1433745) (lf 1433745)) (node (lf 140200686117039) (lf 981901279482298452) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321423) (lf 5903633718300100444168) (lf 15101321423) (lf 15101321423)) (lf 3408169)) (node (node (lf 5972959255) (lf 116561118724180) (lf 5972959255) (lf 5972959255)) (node (lf 14564237449) (lf 8855473095452583051340) (lf 14564237449) (lf 14564237449)) (node (lf 128108608413863) (lf 828753600296828940) (lf 128108608413863) (lf 128108608413863)) (lf 3473761)) (node (node (lf 123705863938193) (lf 131954281152552) (lf 123705863938193) (lf 123705863938193)) (node (lf 14966972615) (lf 1103472078054785036) (lf 14966972615) (lf 14966972615)) (node (lf 16040911055) (lf 7969930271034297679894) (lf 16040911055) (lf 16040911055)) (lf 119857237549146))) (node (node (node (lf 13221666949) (lf 126456320278539) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 1117019162968784998) (lf 3154468903) (lf 3154468903)) (node (lf 1777877) (lf 134703329247300) (lf 1777877) (lf 1777877)) (lf 140204243140798)) (node (node (lf 2214731785) (lf 1117019160485757030) (lf 2214731785) (lf 2214731785)) (node (lf 4765294659) (lf 131953878499428) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 7010501413119470108680) (lf 53332287299617) (lf 53332287299617)) (lf 3506485)) (node (node (lf 120409073868947) (lf 116558702346324) (lf 120409073868947) (lf 120409073868947)) (node (lf 13893214411) (lf 9371981933915436531796) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755045) (lf 7969714097152671875092) (lf 66527500755045) (lf 66527500755045)) (lf 3244399)) (node (node (lf 12013854883) (lf 119853479051304) (lf 12013854883) (lf 12013854883)) (node (lf 16174948559) (lf 1103496267847827476) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107217) (lf 7231871362397781671968) (lf 132507192107217) (lf 132507192107217)) (lf 116553870016519))) (node (node (node (lf 221195) (lf 131954281341040) (lf 221195) (lf 221195)) (node (lf 1369155862660497424) (lf 1035940071326974006) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 121510733373595) (lf 1103509465208782916) (lf 121510733373595) (lf 121510733373595)) (lf 3227913)) (node (node (lf 1812127763) (lf 139648446742568) (lf 1812127763) (lf 1812127763)) (node (lf 13758931139) (lf 1080980471687282772) (lf 13758931139) (lf 13758931139)) (node (lf 1013431976446263456) (lf 7674737322161552801800) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293511)) (node (node (lf 990879889489084556) (lf 139648446742628) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 114912724082829) (lf 9371981940512506298464) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906463915) (lf 972858889278455828) (lf 15906463915) (lf 15906463915)) (lf 3375481)) (node (node (lf 88859811084653856798556166) (lf 123156845822006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698586323) (lf 1103473178908606496) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 1044936279626416164) (lf 2007251) (lf 2007251)) (lf 139647037456424))))) (node (node (node (node (node (lf 548869) (lf 12886310923) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 12886425772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728659) (lf 1103490771094913056) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 972868784883105830) (lf 1859795) (lf 1859795))) (node (node (lf 1400971) (lf 139650862661643) (lf 1400971) (lf 1400971)) (node (lf 102266595197074) (lf 1080980466318344246) (lf 102266595197074) (lf 102266595197074)) (node (lf 999920078253867210) (lf 1103503967784779846) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195149)) (node (node (lf 10403111059) (lf 116559776546900) (lf 10403111059) (lf 10403111059)) (node (lf 954875284410613892) (lf 1035947773948379226) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778806307) (lf 5682263784414951669772) (lf 6778806307) (lf 6778806307)) (lf 3342667)) (node (node (lf 2214846487) (lf 12483657768) (lf 2214846487) (lf 2214846487)) (node (lf 130306155323533) (lf 1144040757645852772) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857723248842) (lf 972878684514615316) (lf 130857723248842) (lf 130857723248842)) (lf 3506553))) (node (node (node (lf 1597575) (lf 131952939196528) (lf 1597575) (lf 1597575)) (node (lf 10920940892388331929608) (lf 954875282731991116) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14967054547) (lf 134701314867238) (lf 14967054547) (lf 14967054547)) (node (lf 17114783975) (lf 1071965575314260038) (lf 17114783975) (lf 17114783975))) (node (node (lf 7526974222789667537028) (lf 1117009263874179083) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 104466155454618) (lf 12886425700) (lf 104466155454618) (lf 104466155454618)) (node (lf 1826911) (lf 7231754255613330292744) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 116558232961156) (lf 12886425756) (lf 116558232961156) (lf 116558232961156)) (node (lf 13356277897) (lf 8265096220299510841420) (lf 13356277897) (lf 13356277897)) (node (lf 61029808136231) (lf 7231799293808627335180) (lf 61029808136231) (lf 61029808136231)) (lf 3391835)) (node (node (lf 12819095703) (lf 112162668904488) (lf 12819095703) (lf 12819095703)) (node (lf 7449731147) (lf 1103486371437723656) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332299202606) (lf 828753600967917590) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 10469310475))) (node (node (node (lf 2483200005) (lf 136348502523958) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 1080983768879988826) (lf 130303739076749) (lf 130303739076749)) (node (lf 999917878626533526) (lf 16443179056) (lf 999917878626533526) (lf 999917878626533526)) (lf 16376496348)) (node (node (lf 1302663) (lf 1035951068658057312) (lf 1302663) (lf 1302663)) (node (lf 1144019871287689390) (lf 1117009268303659092) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 14967070927) (lf 7969669054559328321544) (lf 14967070927) (lf 14967070927)) (lf 3244331)) (node (node (lf 5972959241) (lf 131954281513072) (lf 5972959241) (lf 5972959241)) (node (lf 15638143113) (lf 1008922871475208276) (lf 15638143113) (lf 15638143113)) (node (lf 135805726941351) (lf 7969849200743446724620) (lf 135805726941351) (lf 135805726941351)) (lf 3424613)) (node (node (lf 1008911880453079184) (lf 112156897542184) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 62128917192781) (lf 1103492968776024076) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 828753601236353050) (lf 140203773452463) (lf 140203773452463)) (lf 126454307012619))) (node (node (node (lf 581639) (lf 139650460082302) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 112162668904502) (lf 7449600047) (lf 7449600047)) (node (lf 15101272277) (lf 134705074077790) (lf 15101272277) (lf 15101272277)) (lf 3252619)) (node (node (lf 5436219409) (lf 11544002600) (lf 5436219409) (lf 5436219409)) (node (lf 13624729795) (lf 1144050657277231224) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 828753600028393480) (lf 123710025212113) (lf 123710025212113)) (lf 3473719)) (node (node (lf 8043618172539877081226) (lf 119857237229658) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14698504387) (lf 1080983764853358682) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642341) (lf 7674584206371291693076) (lf 66528037642341) (lf 66528037642341)) (lf 3375473)) (node (node (lf 2751766563) (lf 131948912345128) (lf 2751766563) (lf 2751766563)) (node (lf 123709085556881) (lf 1103473178237517846) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507124957392) (lf 891813892027105312) (lf 132507124957392) (lf 132507124957392)) (lf 6711214087)))) (node (node (node (node (lf 286739) (lf 116559775957003) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 123157785968736) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933972254741) (lf 1103475378200330276) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040053) (lf 909828290939273254) (lf 2040053) (lf 2040053))) (node (node (lf 9887797105876965343236) (lf 112156897542155) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512784544503578662) (lf 1035951066443415606) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 1103500669518282826) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162383)) (node (node (lf 14161240211) (lf 126455381196902) (lf 14161240211) (lf 14161240211)) (node (lf 1468229558381068294) (lf 1035951072483262560) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1859779) (lf 6272559594774731063308) (lf 1859779) (lf 1859779)) (lf 3457357)) (node (node (lf 4228112411) (lf 123156845821992) (lf 4228112411) (lf 4228112411)) (node (lf 8117504253868195217548) (lf 9150666050922397696102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857051963562) (lf 8191246162823429537812) (lf 130857051963562) (lf 130857051963562)) (lf 3416479))) (node (node (node (lf 1335443) (lf 139649520558206) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 1035940076024807500) (lf 102816082665643) (lf 102816082665643)) (node (lf 16577716441) (lf 1103490771497566246) (lf 16577716441) (lf 16577716441)) (node (lf 1693419988264484952) (lf 7969903274725300846660) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 385055) (lf 119855827943514) (lf 385055) (lf 385055)) (node (lf 1564735) (lf 954875283671515212) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 5903624711100845686792) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277089)) (node (node (lf 3691241495) (lf 123157785837664) (lf 3691241495) (lf 3691241495)) (node (lf 15638143175) (lf 8486511192379956658252) (lf 15638143175) (lf 15638143175)) (node (lf 108203214782563847118569510) (lf 6272586616372495335436) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3277151)) (node (node (lf 6509830175) (lf 126456320278568) (lf 6509830175) (lf 6509830175)) (node (lf 14027448523) (lf 1103496267042521096) (lf 14027448523) (lf 14027448523)) (node (lf 16175194319) (lf 891813891356016662) (lf 16175194319) (lf 16175194319)) (lf 11544002699))) (node (node (node (lf 10000343173) (lf 112162669387852) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 1117015864433901664) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108007568218308758) (lf 134703730999344) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1720444884563640382)) (node (node (lf 1695903) (lf 126450683117579) (lf 1695903) (lf 1695903)) (node (lf 106115691389089) (lf 1117012566838542426) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699612319) (lf 6125039683181291503624) (lf 140202699612319) (lf 140202699612319)) (lf 3244337)) (node (node (lf 102815008792731) (lf 1008918477186793548) (lf 102815008792731) (lf 102815008792731)) (node (lf 1044953874094915720) (lf 9371954912317672259668) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9076870068535266394278) (lf 6051207677487115059220) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359079)) (node (node (lf 2885984291) (lf 1008922871206674472) (lf 2885984291) (lf 2885984291)) (node (lf 12396716465226540220432) (lf 1103464382010146836) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856913457) (lf 6125057710773940551712) (lf 62129856913457) (lf 62129856913457)) (lf 11543830568))) (node (node (node (lf 1630343) (lf 119859653066763) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 112163071557686) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 1103490773108179006) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 10805715081) (lf 116558702215208) (lf 10805715081) (lf 10805715081)) (node (lf 1613893) (lf 1035940077366984780) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 972852292208689160) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 86322065875085) (lf 1144034162589548634) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535388921869) (lf 9372063002007264231514) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960349040680) (lf 7231871355800711905300) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3482023)) (node (node (lf 11544076450) (lf 1117019159478976552) (lf 11544076450) (lf 11544076450)) (node (lf 16174948497) (lf 1103496267982045206) (lf 16174948497) (lf 16174948497)) (node (lf 974899) (lf 828753601907441700) (lf 974899) (lf 974899)) (lf 126452897726504)))) (node (node (node (node (lf 1106053) (lf 123156845821963) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 112163072344140) (lf 57727649128487) (lf 57727649128487)) (node (lf 1531272257522401300) (lf 1103490771363348516) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147495) (lf 1044936279760633894) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 1008922874092453972) (lf 95118293082253) (lf 95118293082253)) (node (lf 16644571321) (lf 139646433263670) (lf 16644571321) (lf 16644571321)) (node (lf 14832853149) (lf 1103509466014089296) (lf 14832853149) (lf 14832853149)) (lf 3293455)) (node (node (lf 5704425491) (lf 12483526710) (lf 5704425491) (lf 5704425491)) (node (lf 1630403) (lf 131954281152612) (lf 1630403) (lf 1630403)) (node (lf 1603338648727339044) (lf 7231790286609372577804) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3293521)) (node (node (lf 6375858207) (lf 136350985551912) (lf 6375858207) (lf 6375858207)) (node (lf 8707854109071898083468) (lf 1103464381204840456) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 8781623037976501747732) (lf 16175177933) (lf 16175177933)) (lf 3441023))) (node (node (node (lf 1089541) (lf 116557292929078) (lf 1089541) (lf 1089541)) (node (lf 12550774955) (lf 981901278542774356) (lf 12550774955) (lf 12550774955)) (node (lf 16577667223) (lf 1103503965637296166) (lf 16577667223) (lf 16577667223)) (lf 136905775456441)) (node (node (lf 1187979) (lf 1035947767908483083) (lf 1187979) (lf 1187979)) (node (lf 106115691405487) (lf 1080976073238118476) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195727) (lf 828743704423596040) (lf 123710025195727) (lf 123710025195727)) (lf 3260711)) (node (node (lf 1543675913) (lf 136351925371000) (lf 1543675913) (lf 1543675913)) (node (lf 15638077637) (lf 1080976068271964236) (lf 15638077637) (lf 15638077637)) (node (lf 131407277777095) (lf 7453205258689818394636) (lf 131407277777095) (lf 131407277777095)) (lf 3375457)) (node (node (lf 123705863954589) (lf 116561118134312) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893198023) (lf 1103512759717183496) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735759) (lf 7453367393773962166294) (lf 140203907735759) (lf 140203907735759)) (lf 12886179851))) (node (node (node (lf 11074117765) (lf 12483354724) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 136350985551972) (lf 3288719399) (lf 3288719399)) (node (lf 8120901717) (lf 134705744511024) (lf 8120901717) (lf 8120901717)) (lf 140203773386943)) (node (node (lf 1140957193) (lf 136348770959460) (lf 1140957193) (lf 1140957193)) (node (lf 12953567392) (lf 1117015865373425760) (lf 12953567392) (lf 12953567392)) (node (lf 1843297) (lf 8560009900915381501960) (lf 1843297) (lf 1843297)) (lf 3375413)) (node (node (lf 120409073885339) (lf 1117004868243882060) (lf 120409073885339) (lf 120409073885339)) (node (lf 99739700883462732043010058) (lf 1144030862041186388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 6051252713483388846100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309929)) (node (node (lf 12013838499) (lf 1117009263874179112) (lf 12013838499) (lf 12013838499)) (node (lf 123709085573325) (lf 134700106907668) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792662138928) (lf 7969732118148251156512) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 12886040616))) (node (node (node (lf 79174032212100) (lf 12886040676) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695639569) (lf 981896874993221686) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558295504352788506) (lf 1103490773510832196) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3383707)) (node (node (lf 1204243) (lf 126454307012648) (lf 1204243) (lf 1204243)) (node (lf 11953868503918561476612) (lf 1008922877649223764) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1013431976714764496) (lf 1044936277747367944) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162439)) (node (node (lf 121506840682637) (lf 126454307012708) (lf 121506840682637) (lf 121506840682637)) (node (lf 1495239061920104460) (lf 1144037459110953056) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712081641) (lf 8191102047635353419796) (lf 16712081641) (lf 16712081641)) (lf 3424627)) (node (node (lf 1368103) (lf 12886310966) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 1103486372645683226) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 972867685371478052) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 131948911853579)))) (node (node (node (node (lf 1597573) (lf 11543863396) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 12886311012) (lf 57727112224777) (lf 57727112224777)) (node (lf 9003002018649834406036) (lf 1103503965503078436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798647) (lf 7969930279830390702118) (lf 7986798647) (lf 7986798647))) (node (node (lf 112710479093893) (lf 1035944471588290644) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015911276699) (lf 112163072458828) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 1103509466953613406) (lf 14832804045) (lf 14832804045)) (lf 3293463)) (node (node (lf 117108525670547) (lf 10469802038) (lf 117108525670547) (lf 117108525670547)) (node (lf 1892551) (lf 1144040762075234406) (lf 1892551) (lf 1892551)) (node (lf 61029942616135) (lf 7969660049559096819724) (lf 61029942616135) (lf 61029942616135)) (lf 3424597)) (node (node (lf 14966595743) (lf 123151745204264) (lf 14966595743) (lf 14966595743)) (node (lf 6376005711) (lf 1103473177297993736) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 8560009908611962896406) (lf 69826572574823) (lf 69826572574823)) (lf 9060024331))) (node (node (node (lf 4630585349) (lf 9328951350) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 1080980470345105492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966907031) (lf 134702523826218) (lf 14966907031) (lf 14966907031)) (lf 1121530463204868280)) (node (node (lf 1695889) (lf 1117012562409111563) (lf 1695889) (lf 1695889)) (node (lf 140200686117023) (lf 1008922877246570580) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114603743) (lf 6051207670890045292552) (lf 17114603743) (lf 17114603743)) (lf 3457321)) (node (node (lf 5972877321) (lf 119859653607514) (lf 5972877321) (lf 5972877321)) (node (lf 15637979273) (lf 9150621000632472748108) (lf 15637979273) (lf 15637979273)) (node (lf 131407143526599) (lf 7969741114352389636108) (lf 131407143526599) (lf 131407143526599)) (lf 3490145)) (node (node (lf 123708011454621) (lf 136352327729192) (lf 123708011454621) (lf 123708011454621)) (node (lf 16040714439) (lf 1103473177566429196) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 8560262110191096102934) (lf 16040911023) (lf 16040911023)) (lf 10470088804))) (node (node (node (lf 13221798021) (lf 131953878687856) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 1144040760733057126) (lf 4228243499) (lf 4228243499)) (node (lf 16711885013) (lf 134703463465030) (lf 16711885013) (lf 16711885013)) (lf 140203706269886)) (node (node (lf 3288473609) (lf 1117019159478976523) (lf 3288473609) (lf 3288473609)) (node (lf 5033730115) (lf 136351925076068) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 7305649318299359805448) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522869)) (node (node (lf 6862900449933387776138) (lf 1035944472997576788) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 120410282221763) (lf 9150666041026793046100) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273498665) (lf 6125057704176870785044) (lf 57731273498665) (lf 57731273498665)) (lf 3260783)) (node (node (lf 15235080355) (lf 1035947767908483112) (lf 15235080355) (lf 15235080355)) (node (lf 132506252353743) (lf 1103500665894404116) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 7453232291282698944544) (lf 132507192074449) (lf 132507192074449)) (lf 116557292929064))) (node (node (node (lf 352267) (lf 131954281152523) (lf 352267) (lf 352267)) (node (lf 11216124826914795094032) (lf 1080976068271767606) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610245066955) (lf 1103512763743715396) (lf 122610245066955) (lf 122610245066955)) (lf 3260681)) (node (node (lf 10134659219) (lf 11544002614) (lf 10134659219) (lf 10134659219)) (node (lf 14295802051) (lf 1117009268706312276) (lf 14295802051) (lf 14295802051)) (node (lf 1013430876934635680) (lf 7674755336560062316552) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3342663)) (node (node (lf 990878240020267148) (lf 1080990364876013670) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121509793849541) (lf 9150666047623862812768) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040878283) (lf 1044916484390125588) (lf 16040878283) (lf 16040878283)) (lf 3408249)) (node (node (lf 88859811120682653817520134) (lf 11543543862) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295916739) (lf 134700912214048) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 7969876235535350530084) (lf 2007219) (lf 2007219)) (lf 11543166987))))) (node (node (node (node (node (lf 155659) (lf 112161729380359) (lf 155659) (lf 155659)) (node (lf 126455045701766) (lf 112162669690956) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698569923) (lf 1103492970118201376) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 855785095410728998) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 954875276826345479) (lf 1663115) (lf 1663115)) (node (lf 303125) (lf 1144030862041055286) (lf 303125) (lf 303125)) (node (lf 999920078253867162) (lf 1103509465343000646) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244301)) (node (node (lf 12013723795) (lf 119858311430234) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 1080983770222166106) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 5903624713299868942348) (lf 1892579) (lf 1892579)) (lf 3375437)) (node (node (lf 4228128799) (lf 12886310952) (lf 4228128799) (lf 4228128799)) (node (lf 121509793800333) (lf 1117024657037197412) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857723248810) (lf 7453367392674450538516) (lf 130857723248810) (lf 130857723248810)) (lf 3539321))) (node (node (node (lf 1204363) (lf 136350985674872) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 981896880496263244) (lf 1400875) (lf 1400875)) (node (lf 14564352199) (lf 134702523793446) (lf 14564352199) (lf 14564352199)) (node (lf 2089207) (lf 1044949475108126800) (lf 2089207) (lf 2089207))) (node (node (lf 7527046280383705464964) (lf 1117009265149542484) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 104466155389082) (lf 126456723619942) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825498701915) (lf 7453115184498247565320) (lf 69825498701915) (lf 69825498701915)) (lf 3277083)) (node (node (lf 954848892909928580) (lf 112162669559884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14564335815) (lf 954875277900152908) (lf 14564335815) (lf 14564335815)) (node (lf 108203214782563847118798918) (lf 7453160222693544607756) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440987)) (node (node (lf 14966579351) (lf 116560715481128) (lf 14966579351) (lf 14966579351)) (node (lf 6375989319) (lf 1103489669972656136) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 7674593214670058078230) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 10470121512))) (node (node (node (lf 4630683653) (lf 139647037456438) (lf 4630683653) (lf 4630683653)) (node (lf 95119165653132) (lf 1117012565899018330) (lf 95119165653132) (lf 95119165653132)) (node (lf 1108007568621060246) (lf 134702925594672) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 2089087)) (node (node (lf 1433735) (lf 1035951066443415563) (lf 1433735) (lf 1433735)) (node (lf 1144019871287689374) (lf 1144030866067931220) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 17114587355) (lf 8559964864919107715080) (lf 17114587355) (lf 17114587355)) (lf 3309867)) (node (node (lf 1269787) (lf 136352328024184) (lf 1269787) (lf 1269787)) (node (lf 1044953874766020804) (lf 8486511196778003169364) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 131407143297191) (lf 7969876222341210996748) (lf 131407143297191) (lf 131407143297191)) (lf 3457381)) (node (node (lf 1008911880453062800) (lf 1035940071326973992) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 53331750395921) (lf 1103496267310956556) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372026984762097385646) (lf 7674611231267590848538) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 136349911933048))) (node (node (node (lf 1122439) (lf 112163071557643) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 116560715481142) (lf 11745452199) (lf 11745452199)) (node (lf 16711885013) (lf 134705745166440) (lf 16711885013) (lf 16711885013)) (lf 3260675)) (node (node (lf 9731940489) (lf 10469425192) (lf 9731940489) (lf 9731940489)) (node (lf 14161633475) (lf 954875284074168396) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 7674593206973476683784) (lf 123710025212065) (lf 123710025212065)) (lf 3522871)) (node (node (lf 88521223397525) (lf 1035947771532460122) (lf 88521223397525) (lf 88521223397525)) (node (lf 8043708269824413548682) (lf 1144034160576069722) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454227497) (lf 7969732111551181389844) (lf 62129454227497) (lf 62129454227497)) (lf 3408241)) (node (node (lf 6778331173) (lf 136347495727144) (lf 6778331173) (lf 6778331173)) (node (lf 132505178579089) (lf 134700241125398) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506990739664) (lf 972878685319921696) (lf 132506990739664) (lf 132506990739664)) (lf 9060515880)))) (node (node (node (node (lf 548883) (lf 119858311258202) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 12483657828) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531272257522516036) (lf 134701180649508) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007253) (lf 936849888703545382) (lf 2007253) (lf 2007253))) (node (node (lf 9887797105876965343236) (lf 1035940071326973963) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512780695877238806) (lf 1144037459110920246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 1103509465611436106) (lf 15101305051) (lf 15101305051)) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 131952939335792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1468229558850871302) (lf 1080987068757049440) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1859747) (lf 666609713886167052) (lf 1859747) (lf 1859747)) (lf 3178833)) (node (node (lf 6375596059) (lf 11543543848) (lf 6375596059) (lf 6375596059)) (node (lf 8707800064226900869260) (lf 9372063008604333998182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974509) (lf 7674755343157132083220) (lf 1974509) (lf 1974509)) (lf 3359103))) (node (node (node (lf 1597587) (lf 139649520484363) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 1080976072298594380) (lf 11745468587) (lf 11745468587)) (node (lf 14967054487) (lf 1103492970520854566) (lf 14967054487) (lf 14967054487)) (node (lf 206716307161192) (lf 7969930297422576746566) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 647199) (lf 119853479051275) (lf 647199) (lf 647199)) (node (lf 69823216672815) (lf 981896881435787340) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913288357932668928030) (lf 6051198663690790535176) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227941)) (node (node (lf 10256632915856606773254) (lf 12483526756) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14564253833) (lf 8855446073854818779212) (lf 14564253833) (lf 14564253833)) (node (lf 131407277777123) (lf 7453178237092054122508) (lf 131407277777123) (lf 131407277777123)) (lf 3293535)) (node (node (lf 6509830161) (lf 131953878499368) (lf 6509830161) (lf 6509830161)) (node (lf 14027448519) (lf 1103500665089097736) (lf 14027448519) (lf 14027448519)) (node (lf 16175194287) (lf 936849887629803542) (lf 16175194287) (lf 16175194287)) (lf 12483526663))) (node (node (node (lf 11074084997) (lf 116560715898964) (lf 11074084997) (lf 11074084997)) (node (lf 129753983254668) (lf 1144037462198173792) (lf 129753983254668) (lf 129753983254668)) (node (lf 1777753) (lf 134704133701680) (lf 1777753) (lf 1777753)) (lf 1720444884563509310)) (node (node (lf 1695919) (lf 126453166162020) (lf 1695919) (lf 1695919)) (node (lf 106115624272032) (lf 123157785378912) (lf 106115624272032) (lf 106115624272032)) (node (lf 17114587343) (lf 720650710391455752) (lf 17114587343) (lf 17114587343)) (lf 3260721)) (node (node (lf 120407194837147) (lf 112160655835212) (lf 120407194837147) (lf 120407194837147)) (node (lf 1044953874766020744) (lf 1035944469373681748) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 8781695141208057757862) (lf 6124994653782087483412) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408231)) (node (node (lf 2886000675) (lf 116554944118824) (lf 2886000675) (lf 2886000675)) (node (lf 12396716473473078771728) (lf 1103469879568367636) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856716849) (lf 738678303040503840) (lf 62129856716849) (lf 62129856716849)) (lf 9060139048))) (node (node (node (lf 1122313) (lf 123158187999243) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 116561118134326) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275530) (lf 1103500668712976446) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3482023)) (node (node (lf 14026940553) (lf 119857237147688) (lf 14026940553) (lf 14026940553)) (node (lf 46734412128323) (lf 1117004870659801164) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890961569) (lf 891813890416492552) (lf 123709890961569) (lf 123709890961569)) (lf 3178821)) (node (node (lf 121506572230805) (lf 123155772112992) (lf 121506572230805) (lf 121506572230805)) (node (lf 42336231399437) (lf 1035951066443448416) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860028456) (lf 7305658332095684329492) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3506545)) (node (node (lf 11074289796) (lf 1144040757645852712) (lf 11074289796) (lf 11074289796)) (node (lf 132506252353681) (lf 1103509462121775126) (lf 132506252353681) (lf 132506252353681)) (node (lf 811091) (lf 7969741127546529169444) (lf 811091) (lf 811091)) (lf 126450682626059)))) (node (node (node (node (lf 1138821) (lf 11543543815) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 116561118855252) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510599237781) (lf 1103492970386636836) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147447) (lf 1071957877524906022) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479126669) (lf 116557293060180) (lf 112710479126669) (lf 112710479126669)) (node (lf 2031801) (lf 1080990361923141686) (lf 2031801) (lf 2031801)) (node (lf 15101305045) (lf 1103512764549021776) (lf 15101305045) (lf 15101305045)) (lf 3326223)) (node (node (lf 172037) (lf 112160655638582) (lf 172037) (lf 172037)) (node (lf 15503777987) (lf 136352327729252) (lf 15503777987) (lf 15503777987)) (node (lf 1603336999258325028) (lf 7305577262904345001996) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342673)) (node (node (lf 10805829787) (lf 139649520484392) (lf 10805829787) (lf 10805829787)) (node (lf 1695823) (lf 1103466580228128776) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 6125039690877872898070) (lf 16175177901) (lf 16175177901)) (lf 3473791))) (node (node (node (lf 872488965) (lf 123154362794038) (lf 872488965) (lf 872488965)) (node (lf 11745452195) (lf 1008922876307046484) (lf 11745452195) (lf 11745452195)) (node (lf 14967005383) (lf 1103509463195516966) (lf 14967005383) (lf 14967005383)) (lf 136904835801273)) (node (node (lf 1187975) (lf 1080983766396960858) (lf 1187975) (lf 1187975)) (node (lf 106115691405471) (lf 1117004870257147980) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862875) (lf 7969660047360073564168) (lf 140202833862875) (lf 140202833862875)) (lf 3309863)) (node (node (lf 5972877333) (lf 139650460254334) (lf 5972877333) (lf 5972877333)) (node (lf 14027366537) (lf 1117004865827799116) (lf 14027366537) (lf 14027366537)) (node (lf 131407277777063) (lf 7674566187574735667212) (lf 131407277777063) (lf 131407277777063)) (lf 3408225)) (node (node (lf 123708011454623) (lf 123158187999272) (lf 123708011454623) (lf 123708011454623)) (node (lf 14966972619) (lf 1103463281961631756) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735727) (lf 7674728322658879438870) (lf 140203907735727) (lf 140203907735727)) (lf 112160655638539))) (node (node (node (lf 13221601413) (lf 12483067915) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 139649520484452) (lf 4228259887) (lf 4228259887)) (node (lf 8120967257) (lf 134706147213360) (lf 8120967257) (lf 8120967257)) (lf 140204243271902)) (node (node (lf 3288473613) (lf 139646433263627) (lf 3288473613) (lf 3288473613)) (node (lf 12953518240) (lf 1144037463137697888) (lf 12953518240) (lf 12953518240)) (node (lf 53332690018385) (lf 6125057697579801018376) (lf 53332690018385) (lf 53332690018385)) (lf 3391797)) (node (node (lf 120407194820755) (lf 1144026466008154188) (lf 120407194820755) (lf 120407194820755)) (node (lf 12175202411205714526218) (lf 8855473099850629562452) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1908841) (lf 6125039689778361270292) (lf 1908841) (lf 1908841)) (lf 3342697)) (node (node (lf 15235063971) (lf 1144030862041055272) (lf 15235063971) (lf 15235063971)) (node (lf 132505178595533) (lf 134702523645972) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792259289136) (lf 747685502295261216) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 112159246352424))) (node (node (node (lf 1138699) (lf 126456723202150) (lf 1138699) (lf 1138699)) (node (lf 1369121227842846736) (lf 1008918473160097846) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610379350219) (lf 1103500669115629636) (lf 122610379350219) (lf 122610379350219)) (lf 3178761)) (node (node (lf 1543675923) (lf 131951865233448) (lf 1543675923) (lf 1543675923)) (node (lf 11953940561512599404548) (lf 116561118265428) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1013431976714764448) (lf 7453367386077380771848) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211591)) (node (node (lf 720662262378037388) (lf 131951865233508) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1495237412451287052) (lf 8855473106447699329120) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136355549880550) (lf 8560036929110215540756) (lf 136355549880550) (lf 136355549880550)) (lf 3506547)) (node (node (lf 56628540153895) (lf 112161729380406) (lf 56628540153895) (lf 56628540153895)) (node (lf 5704933395) (lf 1103492969715548186) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 936849888569327652) (lf 2023669) (lf 2023669)) (lf 131950724382760)))) (node (node (node (node (lf 1138823) (lf 126455381024870) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 126456723505254) (lf 57727649128457) (lf 57727649128457)) (node (lf 9002984002601856041108) (lf 1103509463061299236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114800375) (lf 7969876238833885413418) (lf 17114800375) (lf 17114800375))) (node (node (lf 112711552835717) (lf 1035944469373550603) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015911211163) (lf 116561118969940) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 1103512766159634536) (lf 14832803997) (lf 14832803997)) (lf 3326231)) (node (node (lf 117108525670533) (lf 126454307012662) (lf 117108525670533) (lf 117108525670533)) (node (lf 14027382981) (lf 1117024661869101168) (lf 14027382981) (lf 14027382981)) (node (lf 61029942616103) (lf 8191020978444014092300) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)) (node (node (lf 10671579287) (lf 131948911968296) (lf 10671579287) (lf 10671579287)) (node (lf 7449747535) (lf 1103475376321282056) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574799) (lf 6125057705276382412822) (lf 69826572574799) (lf 69826572574799)) (lf 126452897726475))) (node (node (node (lf 1409392645) (lf 126450682740747) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1117009267364134996) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577716375) (lf 1103489672254357546) (lf 16577716375) (lf 16577716375)) (lf 2007277)) (node (node (lf 1302667) (lf 1117012563684425818) (lf 1302667) (lf 1302667)) (node (lf 140200551866543) (lf 116560715612244) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321375) (lf 6124994647185017716744) (lf 15101321375) (lf 15101321375)) (lf 3522857)) (node (node (lf 2214764553) (lf 123158188490848) (lf 2214764553) (lf 2214764553)) (node (lf 15638143185) (lf 9150666036628746534988) (lf 15638143185) (lf 15638143185)) (node (lf 131407143526567) (lf 7969759128750899150860) (lf 131407143526567) (lf 131407143526567)) (lf 3514795)) (node (node (lf 123708011454609) (lf 954875276826345512) (lf 123708011454609) (lf 123708011454609)) (node (lf 16040845519) (lf 134699570036748) (lf 16040845519) (lf 16040845519)) (node (lf 17114718415) (lf 6272613645666841002010) (lf 17114718415) (lf 17114718415)) (lf 10469801995))) (node (node (node (lf 73735) (lf 136351925198968) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1117024660526923888) (lf 7449468971) (lf 7449468971)) (node (lf 1843417) (lf 134703731900490) (lf 1843417) (lf 1843417)) (lf 3162371)) (node (node (lf 5435957257) (lf 1117019160754192486) (lf 5435957257) (lf 5435957257)) (node (lf 5033746499) (lf 139650460008548) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 7453223270889304653832) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359031)) (node (node (lf 8043492070650799079562) (lf 1080980469271363668) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13758980291) (lf 9372026969911710318676) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642343) (lf 738671705970737172) (lf 66528037642343) (lf 66528037642343)) (lf 3285391)) (node (node (lf 12013887651) (lf 123152013983784) (lf 12013887651) (lf 12013887651)) (node (lf 15101206733) (lf 1103509461987557396) (lf 15101206733) (lf 15101206733)) (node (lf 1085498367919587536) (lf 7674593220167616217120) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 116553870016523))) (node (node (node (lf 614411) (lf 136352327852152) (lf 614411) (lf 614411)) (node (lf 450611) (lf 1008922871206674486) (lf 450611) (lf 450611)) (node (lf 122610245066907) (lf 1103492972668338246) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 10403094675) (lf 12483657884) (lf 10403094675) (lf 10403094675)) (node (lf 14295867589) (lf 1144030866470584404) (lf 14295867589) (lf 14295867589)) (node (lf 1859683) (lf 7969930263337716285448) (lf 1859683) (lf 1859683)) (lf 3162443)) (node (node (lf 990879889489035404) (lf 1117019161895043174) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 112713566560397) (lf 9372063005305799114848) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040878251) (lf 882806691967041556) (lf 16040878251) (lf 16040878251)) (lf 3424633)) (node (node (lf 88859811120685952419553286) (lf 131952938975286) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14295916691) (lf 134702523744288) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 7969930278730879074340) (lf 2023651) (lf 2023651)) (lf 12483657739))))))
set_option maxRecDepth 524288 in
private def p28275 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1e3b687468cd31e44334474d8f221d32375c6eb0ec51d5e37587568e671bac39947178dd61c5a398c7310ec11d5639887548e5b1d7c39646ad8ebe1ab2331c78b0cc51bc63c586f08beb1ddc2fa46698ee217d2009c6690025199e33380128cc7198c0094ea580c63a927abc1831ea13a5e3108e9686cf021c1b340a78102029a103c06b040d08160358204841301ac104423d810a08f2720c0851c8118e63068638883b183c20e413180d204c2052c0810149028e04080a28153020405444238c1e108a20fc60f083d106e307841a8843183c210463b8c1a18ea1ffc08307fd057e041815e82bb020c0ae41638106058a105c06b04153d561388ee49ea70664756c0691d593d4603d80f902913d3e28680329e7701a479d4f4d8b320922730c4631cc13b2e12b80e104ed3a6e03481991d353abe02580691d5d1b0e76586c29e9716641c54f49882e04a27a3c4d30802122a7a2c59304951c1637587048d431e243504f4380f2035c020808a9e8300bc1824f3f83ce38fa79ec06b1e7706640984edf83320342349c31d089108ae76f822a81671a4c0594f398096019c7574f37809e395a79ac45f09f93cce1d880d080eb008c00d80749e630fa427e4e9b8262006474d4f2f8b9e0f32796c07d1d853cae37a86769e531dcc3a7468f81661c043474f2785be0d6237cc6f901653a9612d8ea49e4b1bdc380c78b0e011a3602f80b30d1a1e2433b8073000607ca791c64909613c862e483ce9e3f063403d80fb1e3b0a2c7614f1b87c60342047c037011d3c5606e83a11e290c2e1cc805f05be0c2a78cc05f06151a5e34b80b29e0313647804f178cf61c4a78ac21f0ccb017c3324f138cd60c3a788c68d01653c3e059868d0f1219dc03941f383e607ea3b9c78d0ee617d2786c67b0d993c2e26c83ce8df31be40ff4eb1802602cc75886628d8f1cc436346f38ef21bca784c1d304951bf637586fc9e0f05cc59b4f0580aa07ae11f81d303d53c0e34780b29d6702cc75981489ca302cc72883ca9e0302cc1e78e519ca21a3277fc0fd1dc13bf633d86869df70fd4207422980fa08a277cc067009a3a6a77bc63705353bd638b86eb0d151af63b686bc9de702e40628ec89de30c742264e9587ea115474a4eef8c2618ba776c7930e4b1e34392477f8f021dfa34ac69501651c6e3c6871a9dd706f416a4ee983420b2a773c55b1c7d3aee0748eba8f1f1e443c78e909dcb0ecc0684ee3877e134a336c0e70cd93a7e05c80bf1d3d3b8603481a502613b7e0598eb10d851b063c486c09dbb13a42244edb83520342359c7790d6519ee3bc867a9d8701840598ec3025d3b6606682ca9daf1b0c76582788d0b1e2c3424ecf9c621d02760c5151d5317d475487409d7b1e2c36146f99d821aca35bc1bd05ad1ac60318ece8cdb020402580a28cd71bf4059866d0d2d198635886b70cc219ac33b86fb1d791a4634880b28ccb02cc34686910cc2199433b86f91d7b3af40394ed581660c2c3488ed38ef21be2768c6b70e621bea767c1cf03f53afe75f80b29d9b022c13b86851d971e2c3654ec9809a01d2763c0871d8b0eb406846998ef21a62761c6991d831de43484ebf8d2a09ee13d86d18cd61b4275ec00506153aee04081731d3d3ae6136820380d6080a353c75f0d4d3aae75586b09d6f1e2435846a38f161a8a37ac7890de93ad60598eb38d463ac63c5868e82c3020c0b04eaf81ce01d2756c0fd02611a6e34d875f0d693aae3c486769d531e443b84ea78cd61ada0f9c6b7016619ac34a41ed83da006c0f9416581060592752c1cf03f1059608281649d4709dc750c0b30d921e243464e9f80a6028a74ec0b901760b2a3b5c06b04da0744101466f8cde1daa719ce330c593a6e07680749c6f020c0b242c78c2638da162c2c701960b12373c60f05fe127420d46738ce61b9a74cc1db03ba182a73bc4a11ced3a5e30684670ae618e274ac4110ce31c7c31886710f0919d633a878e9d27025c1ca4e918c26193a747c77d0daf1e3436b46758cea1dec3184e8d8c2618c2745ce6300653a2638e84109d0f186c32746df8f221b7a742c4dd1d071c6c3c687369d030fd42084e7f84fe07dc14647758eea17d238ec7810e3939f630f86588e471e443914e7b8c1a15d431c4e79837a13f273bc1b9012e05ea73ac5f91c85197e17a80130dde1e2432f4e738b22124c1b0838a9ce3192c2e9878f0f221d92737c4dd0efe1e0439c4e6d83aa074c1544b3f85720a9259ec43d086e043a225c2e508952cde07e8120966b2cd459b85590aca2cf259bcb3f0ab62cea59acb37166a157c5994e6b824200b40f74e698d621e243644e67817a03340e04e658ebe1a6a731c1d503ae182a730c6230c71397e1df80d09cbb12641c84e5b81da39660cc81c09caf03b472ac06700e9071e24c83948387071c05c81c29ca71664322463d8c1a18f2728c7890e1d112e04383b506cd11162258601088913c6278864489cb13943224e4f833a070427386449c97021c1718e4a9c9b067427683b109a5392e1bc83ad06cd392630b84570c61391e2cc8e458bf6390e25086449c83076411e4e3f8c5e145471ec77d0e871e343a14e3b8b32126432243d987b20fac0684e398c2615442aa85570b3638de3178e358c9a38ce3bd8e318f221e3a1ffc10d02bd0ff61fe83ff0065082e0ec82670415) (q (ReplayFast.packedGroup 6 0x183c44f88cd1ff60fd48148727089e1c7427e841307be0bc4447479fa002100411888c7091e1914241c85b091e1e7c03b807b00f221e43e28821090605545fa848717720adc15a84b5012a034241fc2350551120e156848f02aa0a9420bc5fd0c8908c620b889f08a2044439c81110462105c44f8451090640a445a807f00f21374252883f0efa1c241ba888f1a73124c80a4d2b892a0d4241fd00311c2105c44f84511d19120e81484011169105e1fc87c50462400c4708613093e115c31887850e7a137442d84a5094e22d41a8c155090d08c622b9009113e400c47086130f3e01dc03d807f046218b43be877b0e4a38c480d835108e6193c45a82ad0f8a124408e811f10b60554245902505490d46804889f0e4a406c80188e1094a129c45a8491090e40843e24231a012227c3cf807700f201f41a88483116a351c25284d9046212441fd8487090a016c20c82e301fe00cc20b8d3f1a7207647e38d3d053e351441f8f53051634aa20bc0ff00b605b41bf80a5017203a40ae823b1bc508c63cf807700f601fc03c807d082e116c1184d478aae0f0480188e10c2640ac3184483a0062384309807b00fe129c7fe84728463387c7168d471b96106c02980ff02da120c1fe83ff02c608c474f441780f601e420b8491093a127c6a38dcb00a6029407f80b902bd0d462ab9009113e0f0403f807905da40b41a88347009a0fe420d86e70922127c2258d4901ce0292816d00908b6227a815c77b1c62192c2cd85cb11b2163c2ef5027916a408e2538472a03701ec03f83f307f6406a804c3c10222114481488b520461cdc38d841505da4022811c11108a240a445a9023204e1f12814c07b00fe3fec1fa8e899d121c9a813d02710b540268048e73111d409e24a84d90356114480188e10c2605540bd80530c62044480188e10c261e7c03b877d0ef61c6c71884110c9e0fcc156848b054a0404812c28106ca00ca811c45109be400c47084a7116a100425287c5092a121c810c15510b51ce639b87390e361dfc20885eb0c61407e1e084dca03b05fc1ca81ab0782138a80dc475116940662db80d0a02f06ec0da80d0a02b0d84242501380f601fc2478497202322d47fd889ea01b08d42c3500b80fe01e42488493113e402c4475003a01a400480186450bfa216c410900f846a0a8a806c07b00fe01e43e2849f092a128444f88b5111e3fec394870d20170ddc804c2f11199401e2d585e2a00b01fc03c8ffea007216c15c8878a003164c4104fff878a0dd27fec7270efe18c27fdc3f508e93ba6134829f1dd13fe603186fb1da63a9c348800903f53fde04080e901a13fd6249848a9e533ca42944ff380ae02927f8c05903dd3fbe34286f69a83037c06a80dd1a813fb610f8feb85be3fa61888fe79e5601ca7f2c19d01e23cca7f1c03d01ba087c0394fe18a0e16127efc49b02fd3f7602580a49fb7041479d4fd98106130425b80d10042057a7ebc4c5080212127eac59907253f4e23f83fe9fa302f42838f729f9f172c28e85a09f9b189c32c4fcb833e04c27e4c401091e12cc2424fc781fe065c0b3815c9eff03640218f7e9f8b05740b0810d09093b5e0e68ed68d8b096c0e7828b0d893f0e01d80729e9f143c7a74fc18a7a150c3054fbf893a3ef630786449f77127c3224eb380fa0974759422b80fa09741154fb99d5607ea362c6c504513ede2da86569da33b440fe4fb5873a1cfa7d9c069034a03427d8c627097a196a7d7c1a702613eb62c8858a9f5716fc32b4fa9803239527d3c58f1f4b16ac2c44edf80d23b7a7d1c1a905853e862ca86449f3f06340a44f9d856e034272fc1a91cbd3e6e2e38f998a0e162a7cbc45b07f21b9a7cac4db07953e4e16d83089f2316b40684f8f8b2609327c6c5a11f171bac35c4f55834a01a47aa4f8983f600441884f81877e3e027c3c5cd0b41397e1388e5e9da33b441874f858a0e15427c1c58f0b153e0632a8f729eff0dc40464f7d8e7e1a5c33b86fd00e63dee00283089ef318343224f7783f63dd635c86fd06193dce13885c69ee31cc42d14f6f839e1b041144245848a19127b6ce6303e13dae33d80729ed3183414a4ecd809e3952362cecd0d893d9e2908f6585b60c427b1c2cd05213d8631386569ebf164c1244f5d8a0238fa7adc3e90bcd3d661f085e69daf094c76b82289e5f16443224f278caa09c41644f2381e2070278fc1750c893c6602a82450712029a78ac18f0e7d3c460268e549e17049424f817a9cc3035c0208e609d9b1acc7524ec983fe39ae76883109cc301e476641f380c607ca37cc0630df11e460728f2e8f1b01fc78a466180ca19823c5c0df07951e261ce8f0a8f03095c13e477980fe3c9a3bbc3ab1e451dd61308f1e8ee30164735476d87363c62047c079011d01ce02f8072829301ec0a441f980c607e20a5c07b02950c36032830c811701e4045435780fe0d5a184c06506110c460328310861f019418741fd80c607f2100c063040107ee03181fa83ff018c0ff412f80c204ba1aac07f06a9023603c808c8ec70f141b9435980fe0d623b0c60d1cc11d7e0348ec88eb31e043ba47518f021d42371c7810dc51d163c087448e131e3438446af8ef21aba39fc7891e211bfe3c487588ddb1e2437f46dd8dda1b7235fc6ed0d7d1cf639f873c8e3f1cfc38f47538eda1d4a386c76d0e19) (ReplayFast.packedGroup 6 0x5486bc8c5024a4076035806900ce407465f81431a9d40760358067027a04dc6584ea98a0222d430e8ea899ff118c311863919fe20dc462c06d00d20fe422448378ae636ec41b8453106b22740fb8834906f20dc0fb88c49b771f8c22987dc99ff34a486b846300ce36ec80e8cfea1b733b410681ef19c540760348067198a032406280b700da008400a8623089218e41fc8401024a134c65b90a30266334c1668e7d0bba0fc42c88e449b77118c03680690042005480e8dbb0c4611241fc8125026a364280ecd2908c6436c036806900420054311844907f204946a98069203a084c08c87dca1b71d8406480c5016e01b40348021002a008c31a857503de0fc409a813908923e5c0928d5b1ace07041078e470f994366109820f1be9435e2319014a1ab1884869c5730c714346679813b198543366ac90cd196a01a403390cf8266330a866c0691ab2019c6684d599ab204e409f8d509ab3356409a8d988d37080434d812ea197008400a81249bcb12540aa81789b5b12543224d7d9afa32cc10b8d6899df01b403480671b5a33bc09c8de4a193084c1078df2a18f005401181ee88f711ec1b350c58036080a861c25503e5198633081faa183072c85fc26303f542f60928121093e106a85dc311016207ea85cc3cb1ed73dac38950b78a0e163285ac2e306cd42ce12c80d70d2142c674c8202a15f11b40a550ad80c2064c34a50ab859a0a8a174c2e90c1542a6240844aa0df41bc2d050a788be13d480a83d8a12f405c84b50a58b7219624adc11912b5428e08c87b8a14301ac102802901a1427e3be87430a2542763128656a137185431650998be20a2284bc49b09f13a3e2b290970e8e14542f485f10c5e3a3c14450978db21e0c14485ed0c5d42560cd8ffca127079c14486d90db61d1c38f85150bde1042205c5ef0816145a848c64302f605e402980a6a11f0d841c9508d894e11ba845c5990142092a7a0c0191e813e6604380851f3142263a287689f731b5c1444db79f7201ca694c4630c7534966db8d2906d634926dbc36d06de36da843c4610c7542161ef84fca10738c43265077810e02042c890769f4b163c7d250818e3e103a83fc081004e005c041812502f917d638f85f4a0fb12841c8507b8b1616342c785c6a0f3166c326506d891e41b283bc3df072141d62cd8658a0e71d1c36c50578102021482b50718c86092a834c081010641a2349c6290d25116624b84590fdd41be39886949083185c30a8840a0db021c04184b7091141ae2b5862ea0d3126c0de817aa0cf200482fc017005207bc82f50658ace1452831c4531d013c2e0408027002e020c7858176a0c30fec245505f81020214123505d8c8605ea297c52f0c15416e0408017010a00a482cc1ef0499415e2cb824a9fd70e847f55055802e00a40f747878f0e18ba7d2c087010a3e923fbc5690aca1fda3c3c6730f0d414e2538470a0a3009c05f81308c77188c31d504f80ae029a826c07d04a61a52825c1d1040941261d082df06223c967928358a08f0e94822c2df0a4a0c42821c525061d410610f8e14a07f09840ca8690a07b135c257503b8c32193281cc19b01a140de0ce80d08f1f1e3c3bd50358aca40ce28c8e3d9c7a18ba80ac06920290d462008350a0633ff40688083055140be1b6836b1a2940868108298a05b1754815c66f0f054086311819b2041409e68e813d1a0540962c6859106cd408680d81c4a03b04d40a18daaa0371184148863aa02b01b4222501381e203a468d501187363f9c187500b86da02321aac46d06a9402602c8124a007151c1024f179e2e0f32800cefd01153ff6042826901a13f262258fc78b22161a07bc0f701f63412760c6630cf13a7e02e81ee9b97166404c824a8d87094c13b86c30451238612981cd839a08a246ec3a90a3a0c4246cc5cf04f923360d0829f04d20b0a463c4a1014205fa45ac5010a29227e294888f8e9a1d023e2c5011d811e6639e87988253125c20d41238252006409142318f8a4004118482189363de2118c821118e126c1184821919a3a7c45a807f00f6400c47090230e521c3446c8821113e01e411884a11b96223a46cc58f0b222364802888e846308c47bc88dc904308c446e860d093e208274fc23111ba125430688209c5b09a41644e1f87f6106a6f1c58f0c89351607583f0904320845fac5930c89216e07580a68f3f1c341bb4763894e137a241c49107f61072118c2310efa400c4708eef0f3e2332118c2310b1e1c9403d807f0ec6231c80986450bf6183c24190108ec708c42c787630e4a400c470807b00fe408c45a88210c8a01ec03e87c510b608d40aa8bf08ec71c94384900311c201ec03f876284631c94384900311c201ec03f82312026231c3b1d00b204d08c646c87250e1208c403f8d45118e2fd444f901b08420bb43b182ff111d2fd646685650e1208c480188e10c261144802862d111e1e1441085910e7a351c1768bf50f89351e38d87430a2617bc2074d45919a1c24118807f00f235144478d47113e372e17883769a8f1c946a34d458e4a08c46a2889f1a8f406c22c841c9a8b1c9403d807f1ff622d41b0807f0e4a01ec7fd8fc9116934fe1fd842097eb028480e487982aa05f220fc3f9083d1fbe1fc841c8f3f15a43f742318f8a40043cf88b50462231c088807b00fe126c43c81bd0c8a))) (q (q (ReplayFast.packedGroup 6 0x46143a4519983ce265a8cbc1590582121c8cac6010cb53b9e28086151dcd464e13f861d0cd146461f085710bbd463e30f8656a30318548c0518d8782462e2cd85e285d30b9c17451898bf6121a8c3c0550149461638f84148e731ce42715149875a4522205c40b081d460e3018b3ea303156c317517f8c120a928bec49502aa45042435143a286196a8bdc2a30342057a8bcc09f049545de1c08644a2eb18a42aa517381fe04828b8c27f05113a5608c8e94a2df00bc00e8124a2db12647bc516b8c46110a8b4c41322cf1c7c3a451658c4a15528b1c55f22b21dfe3bf8794a137157c84d5161833e04140af515f8be6104232ec2b90cb945763be8632a2b70ab40a382a4a2b318642ce864aa2af20442ea820d0a5145561fa908ca2a700cc1419151880a182a8a7c2a5055a43ba8a6cd470ef93cfe2b48f3ea29700740f751498772178a338c6710829451e2288414a28b2b4c4088ad08f1f1e3c31851418bf6191289ec05d07291dfe3bf8eeea077167481d4e338a4238ca89cc6131c7d448e3be862c8cbb160432e511b852e0b4a886c61f0cb543f61f190f586020e5286fc29318c542e606f90b89fdb0e847f64eb3831a3aca115c18d0455227e2ac889e8cd70e9c335509f8ab6427a82cc63f20b1433630c90f4a16701e485948d981ca236281fc063207d40f61ce903ca023037c8084fcf87523f3a7ecc1a31fb11e461cf8790a15f164c886509180820232847c18f215d41de249908ea087064c09750058752410a7acc5951eb1400e12e82288f13038c3c44fd381c21e027e5c3a506b11dde0ca877687ff12541ff4f278922448a720c1db040d34be0d1911a905f068c87e48238942433240ac49920ed20462ac88b48fff09bc80147fd83523c9a1a8c49506a11eae0828fca811f0354047474588ba437a39dc1a31fa51c2e1338e40825304a42c78593104511ce292866087ff055424443fb877e09ac0684375878a1372094c70b0b2644f4252864300f601fc3d587ff02521c1c3868e310e461cec239881102aa0dd440683fb091615ec15387fd055a0ae4743882e86eb44fc89c83690e8a0dd440a83c508a613721bac643037a13f40bd80eb212104a689f8593227201fc03c837702520bc4406412980fe01e489c837507820ddc1769005102a164c321807b00fa119427e84230252067475d83fb07fe34bc2bd8d2c8e171c2c89ec59310091c2e89c9141102a401438587070efe1c8c3d591450b2645248a382b9227a196a8a4c64302aa121c24486090af60aa28a3c07b00fe20bc8118810a28b164c3ff51438c060a8a8a0c64308be13dc0de87ab8b261eaa89fc59310351d16227913900fe01e417883770e161d1438e8415081e0a1c20548158b26205289ec6110c4a187c11888290abe18ba891c155224544ee0e88202a273164c2c88808a0cb079c832513788b6106a89ac02d003207ba899c1d1040d40968128586a26303743305021859a4082897c2db061919866fa8660a25b0efc0d4865509a544ae02c8126a2531c6c208512789b60f3a7eec0e71fb94496481890b05e22412891c3fb090d448628580329c67184c719864aa23f0aa416543ff82ce0ffa88ec0490a220bda88dc3b70902134a88cc1051dc1445e2c8850d06be161288ac8e503ce242a889c49b21d94446314854aa21f0694164510d846a0922885c59d0c9a1e543718751051a17c4294489f8a0222d42ce889ea213015c051510786e2010c06c839b05b63e4c37b8ed30de21c4c17a84530795441603d80fb03163ac2335c07b00ca063c3358f92a2073b4c184509f8c2a140484f862ea17f149485f46af894205fa0f4c6870d5e07a2880c5fb0bee113287fc169014919d633a864aa1d7072c87550fd8902057a851c1bd214543ee2498390893b12741fc8420a1f301b403586290aa143de314844ca1c31e0c3194387870e438287ac59d0a4d43ce3048603089943c60e781f28d63096c35850ef8f1e3bba876c5970c8943ae10690c2a1d3008400a860f024933f667e836f1951439e36c86bd0445154e30285ff0891153e2a985ff0a9d439624e87eea1c7061468150e18712191286dc6130c9543661b08584a19b166405083949fd31e140d5873d09bd3e8606280b7038a20da6fac01100063fa267fc4a11f4120de0348067219920d641a87dc8fc719dc37a830885ff118c17f90db106e01ac00a802303de43646f782191c091f5e1098df485ff20dc67f83c100da019c3f1834f069215d42b9855705da1fcc3f387ed078a14043eb851305fe1d243ee871f21bb046420a50db906e188c0338021002a436c46281250fba046465b50db80d6019c67480150046436a41bccff078201b40338837069e18d431d48378c72437486f88369d5309fc7544839907207dc46550d7841a083c6764dbb9e1a09e267fccff018a02dc0e2862308c6019c00a802303de435c6dd90e121c61f4c1068ceca1c7083c3e950e180d2019c6d18ce3027237526ddc623018a02dc0e290d7002a008c0f7806900ce00846dd90e121be04948718caf026e32f2871c2130286357a6ddc8c51b754386034806700420054107820d21be049466081371965437e31188c4a1af005401090d700d601a40338ce91b5204e46f04cff8c46118c035806900ce008400a8cff21ba33a46d481351ae6231409250dd8042) (ReplayFast.packedGroup 6 0x20643de80c782aa20fa012c813018e009480a84a50c2201a40338021002a115c09286311fd232da063c0c90c4e0314012901509a6188c3018813016e01a403388a3219604642298cb710be3614810915b0381009631386290c461844216802511b6211413f881311c6228c036806b00420054092885f018e22ec1a887c6818f046425391e507ea35d46c685230e310096308844f102618c421686230c4e18a406380250f521ec43dc877d0e363a448f288a88f73184422786310efa1c6c2fb8893116e04648a38cff115a0bc444547b1885a17dc1a884951bc621723d4c021002a049c06280b703820a5c41b40c7913a3a54459885906a21f0a012c611089e204c318877b1c6210b4313802511524564253884f11260d443dc40258c22204c2168627004a21943e583511d2a2302012c6270c52032406385c90b8e184422786310ef638c421685ff0c02456481584a7078a009440787b1201a1ea2407c35124760d84426402581920094428880f046a4092760cec100e5214e2cb85e09027008c00a81ef102642bc4295157855a0b423cbc5010f261e543cb87430ea219bc8ab524fa01a08d48d8500d8b26403244fc619113d236612c88d8a447188c93850918b1e493a7eac0a11fa941de24a92229edf035c8484e1f8b2241da0a9c49502a50e3e2488e1e871b096c7b742f9871e190c1c64045808a0b6c288840d05f139ae2928e6b217d49c62308638a4df1d0c28c526d9da60c4280cc6250b8a1962772c0f11dc916d62da9018a4d70b44934c2bd05760342933c1bf05a93a1e2538e86a4cb025412752639b6233cc09a8d84a39f020c04091cea4c302040438392a4bf020c043848aa4bb1804301810e803f02fc06082c9003d029e07380a69faf12547eb525b8a8a182a92cc1bd1fbd3f5e91d848b1fae068c068411da3a2127c08e8032a4af065c71b525582fe05ec07f9008a4a7066c0bb51ed806605448ea5155a3da4552592c457164949462d785e2a19f16bc2c34d599ab233448678cb4a49f16a42c351518c524542926c083010a0aa28e7c0b5017e473a6a9c0871aa548d60d482a482a7054c91a524b9e8e12227dcc27f1f71356e0d08e369aa70b8c0194cb7998a356c65b81391aa5366e4e681f7168d33169248cc5027e366a924c133026a334a864c29705ad0b9e173836699d709b4102414f829e121a08ec11d02a2476266ccceb19b243246f65245880248ea675d24519d5491e13782049c6b184c71a46758c2619d2207c5eb081d491610c820d19c933d667a8e23042638526d9cde919ea04e46d95243893e0ff4019811d08394906252877ea0fb028483e4ceb9c064324675523f80b60492588cb09094e2c4291ec5931ef119a63348e03042e33aa7eac4a11fa948ee24a8484a47309fc534422b839e08aa91bc09502f548d620484868cd3085410f8ce48a47148c3344fb99f7219323bfc77f21b548ce2c98e429f3b0ad47ce5231829a0a9a917c593245b126c322522b812a092a914c015004a019c03683050691489e2b48992a44b11247d78442a44705542455221817602e4164521f8ad226ea842c45f2109421e25e90871f613cc622f8f30a1a70ae47d84f35837a126c79a50878936118484384f703764082310c62108d2434a8e4c2bf0b6e19621f2c2bf23920a8a1eac3e507aa034290ec49f0839486e314860b22431424890515b82aa0a92748c4a71d21446e1fa877d0ef61c94718915b08e13a463bd87851c621cf474884df055a06ac88d478f8c261e3a870d0e10a2948660aa8351099238b23f7c45b0fdd1d6613f861b0eb1485e1568e86a32316548c8521587c2484e2ca83949ddb129c8298eed1d0d484677a83ca8b6316c42f0520f8dda1a0a870c74721c1420e8df80d08ecb420c3b2520d81661cb425650938ace424a905c45d0fdd48262b98760a40f188c2318e7aa40b127c8dd5203826a36aa900c1f70a5147fe73e83bf22193c6e1e98f1aa0c3127c0aa90609a530a4469451fda2ce14623cfc79f0e5147ee0bc817b23f3014c09251f784de42c271ace350c6147d62cd84a5231d47ce3128658a3e303341f851ef9d0a3bea8f6c7270e3a3bea8f5c05702f938b61548e2d05493ee67dc8792a3730ab481d509b894a0d42815d1b92056426a8f4c7830ea614a28f3c59b0cad479608c9062a3c318a48f051e3863a44428f0c31d0aa1052607c8148a307189c8e1447588de460c23a414982921a9c3334e6f9cde18c2829c3f520a5477e2638350a3bb115c5a6510b8c36442a00fc083003e47528edd1d105452a6e30986170c2a2a6a8c1c147230547668e582a523af066c0bc51d5854a0a9c04291d0a30712948c151d38106021415351d185020a0c01951cf838a05ea8c1d1832385473615c82d2a39705e40be80e9038947261358658a38f0a8c8e2c57f0c15470e15c865aa26f0fe424f9136a3830fe489b51bf83720b528ded02d1ddd46ee1fc845d083546e62ce855f0ba5466e0a38474a2d70fe48b5465d8cba466a8dbc59b0bc146d60f3898ca2d711748b551b383ce26528d8c607054546be314860aa35b017402c8420a2b7456c74851ab8b2e178a8d4c1e7182142068408748a34f079c4c34e9389423a4a8d2c1190821468e1788d46814703a405151a1889e0d3a8cfc5f70bf2152a8cec1310899466e15c9142a30b)) (q (ReplayFast.packedGroup 6 0x21c041924aa59f085c10f8d68a59b164c7cc50b7810e021485b52cb8c06181c2a552c99f361622963cd090a22345283dc0c30182021c042907aa58b100424650e7a1ce0a22961c031005e0a128abc02f080e3fd48ab8484a583131c7b052bf87723dca95dc35b0b094ae682b8800a54307443ff51b5a0564a7a82cc5fd0052021400b8081249a416440051a981be037462741fd8396083c0fe4b9fa36a29222d9c60d028216cc14b8bfe8b6716cc5cf845508ae050c0a081110c7e46a479c8f3725424aec95c92bd849e445295ccf390c1a06f495c829b18ce2f041a1833118c2441c62e52bb8c1e2d140f389cca54303b495f92baa353050c711c60d052e2e8a5cfc143028204dc088860d0c1e4a848d4811913aa2d4c0f392bd1c4606e45cf92bb174e2e6c0f6805d03de00c40e9908b06094aee72a8f3700a2304a711c641257605fa5cfc60f0c1a2d4c4ea81e7257e2e8c5cd82cd258205a47828b971c462e7a960c60f0c1a2d4c4ea81e7173607b431f824b046a2b1295fcf391e6e2eec60f8343066230648838c14a57b183414d8be917fe42245d151a98222183430792bd25720a6c2068bff174627545a98f3723514a8608c92a0a573183495e829b25714af60de925925773ce45cc52b998ce316c19e8ba2a14f0a1c76248a391464aa40dd90a6a56f06f427b50a78c82429c06852b584c6095462b52b383961f8612a81fa86ff0dfc182434f869a0d3c3f092b187063fca957cc670646316a44bc02b112d4ab625f84f6a19f17e431f90ce9f6f133c7db52ab8c7e0ec42f352a98bee17ec0ce8199088d429e25d90a69147228c32084f709fa12fc1ec52a788ae2d1a952c60d052a316a950c60d0c1e2582453c11912c1228e2fb85fb00d201b422448978c82183c31f8017010e0e4418245b3889e04642d947e181d6039c1a745b38aae17e42fb860d0c1e18fc2fd87e11146226c5a988970ac615ac5a792a10b662d42451c5570bf217dc306860f0c7e17ec2ae85690ace2d6445188a7254a2d723f0c5570bf217dc306860f0c7e17ec3ee89cf0fc227542b2855b13a62744952c31d0b6711242a58443034e0efc2d980d125470fb42f352a18c1e0c745a74ea181ca3a8294fc31d22e94a762c9929b8a0e161a900c61d24011ee62c787b8a5333b3c2f052978a0e16e42c34fbb8c1e3eea94ac2b905a14a4e6a39122a5233a6475c528f8062080a946c0ed03810ffe1b083fea517189c268865aa46b068c91a52898c4a16e42a6528788020b9a86dc05f01ba094c0594e6184ae3982858c42921613fc60e88ff087fb129c86d40a7893e0ff2025c04b014d4a1602d841a905f164c11a82a70546181c085882f0b1542462839090a50703fc0818486a503127c210527f8ab2167430c8e70a4fb16a47f0527b810a09ac7724ec98a4209847644473875211ca93cc0d500e5388e1138147054e2b126f9cdf31bf6388c1068e149be737cc10d82111c0537ce6f982151bd949de934865a9f0b3e142e34e6b8752072c16d8e6a83d343440f489e713e215644f650d1a1a249dc4f2855f13c549de2ad856513d543462b185690ad62e020f4c1e9170e15845c141e98aba159c5c64041808207a47b746ad83621ab43674db1a1a2051409c8db09b5749dc0a281391b5549de93c8cc08f5349dc0a287a8a4f304ec676527799c604ec65e5275805a04827dec4971f7949ce07d814a846f16f411b85869f8b068414f8fc4a4e30edc85a4cab827632aa922c1d90a6e081291dc46b02bd3c367868276a39714c4305517f85be0e841885157834605728a4c6d11fa534b603e807b1a593a8612c8ea111b11b166898d031a161b14686513180fa094c751511d809e07ba865c593104142260768199038940ae0ec826704053bce07e8ef302613fe689d804f017639527f4d1cb033205e27d0c04d02491d5e28f90c10d721d5c2b641f39ff20c44005801103e53d761d5839f09b93cce1d585a69e1f0184031828e9db7165c124464b86c23fd22cfc59f0952192a767c26f04113b1630a8f5c9d2303746dd80729c670e641e64da38aae1d826c6c45d0c7135d63d5844c9aa712547bc4d45876e0d9a677ca3f08a62932471c45708aa28da46dc5911ef123062e990890a2522ee8ab82c687fb0ff420d48b7a29216b42c248b387ce3b6a456c195055e222a454c59b235522762028448912740ec7678810911703941ce8ea290cb01746a9485f86f6351242ec4c72489216612a913090ab1d0c38d8519050e104a428c5911c85213e0cb808301e23b12426c05f1e1d211674c8206903f0dac88e4819874e3e4a407c39b1f251f2e077806703523cca3e3c08504ce03423e1c3a105be0c223dec105105d1ee62d585e08f6316ac2c347a98272368a379c0dd00e50bde37982f68c23141c80640c582aa45fa012c813018a115c01280c6818b009406280c785fe21fa062c0250042005431580c5094a405422d8295024a3e82062c611004a02dc06281c50c5601ac0108015052a33bc41b81250c5221dc22d80c71c21184631380251105148e1a985848193197424240c78a4a38ca012c0250a46188c31386030192031422d901509a6209c42f80c70f8d148e01286270c52180c06480c50a46116c80a84d3103e216406387c28a47009431380c9018a116c80a84d3071e0bb484f860310aa) (ReplayFast.packedGroup 6 0x1d5e1958d1a8d3b1a7468b81cd1a42173410a8f37064a3424963875681ef342c0e68d211a1e1a7468b80f71e6e0c947bbd2c711991a760e68d21042a15b468e93151a360cdc68a82db0a42095479b8d0903963dda2b6c1cd1a420d0479b8d1b065e34242b68d16839b0cc468b8d0f039a3a6c681456d8ada4c54987420184da431472b40f7877a03b40338085212a09ac68980d11dbe09840ce81971a06347c14580f720861a747538201039607e41068d0e8d370cbc68e42019e6e3422006c2671a1a01f4687826f1a46018412880e5073e173c83740078322018414580070d223b0c359800d0401001e00380090d354cf62e780e504a209b41348d0b1a1a4b549808d090d6239a4984533b8a360c7468b80651e254ce609c8d029d573aac03953378272328299ac1391a0d4cce09c93318262340a7edc193031e06246818d051fb6341a997cd210ba2034c1e081ab01e64c9c681911920563414685807b0306018c12a8f01265b10f468f4f01873a3c02995cd1b202603bc1938d071942051468e5329873e346a993c0ed264b341c861c32f027634727efc18704ae1cfa12ec07d04ba1a42381c0e303560b7c032839900fe343c86192450e061c4c3488187031206140c18d131a3e340c6828fdf224e4c8e2178d1c9fbf0e642e78d2306b211ac8b08fdf2259491676987c2a1870944129825504b2343468592451a4540be10681cb04aa0e6c03280e5077e0ee468f8d1900fe4c8c683818909b2430c39f85210e1e34841cd83cb067a40ba991c07f073601943e18ed30d22064c0c78d031fb63412990cd0f01ca086401d80730cfe1b4433b86f511b2348c1dc87c31a312366687821911b14c6601d931ea20b07447358d08919b34246878247119939ae0ec81e31a1e091c19883251a424b1c466c21b131d1f2e1d387cb1a3d07367358d0b04aa019419e8d1505b6344479b8e571a1200d41a181cb041a346c1cd80e5101e441437b86fb1a0a3af475381f90516344c0e682cd119a3432735ce6b1a4609bc29b82050036395a735cd0f01da3954076833d1a2a0ea4033804f1a1239ac68583451a3a0d0c7c98d1b0dee3b4c2e780e51d7a1c4c1e683cf1b1e135c68f819d076e1f1c4708d0c9cd70834735530d85b6345240fc3451a3915b616d839b0612144416d86f70de2207c68c86fb0eaa4c641dc8d0f0ba24c342b6531f81be01ca986c51d1a461484685826f00d61bf43408ed303e20e6c03280e51fc64c3465080ed01a206040cd869104ae344a98ecd192637160468653199a464c5e7e78d0ea62b155c18383c1089e0d1c0288e56a62703942e883cea6230d14690530f9a3a0cec68a530d80fe346403e8d0d1f9e4c2e2c08d22a613083413c475ba5aa342c0e8875b1da64c1c28d8206a60f0ea41875305a2763422878c07d21e14c0e1a18d210b9a098c1d4852526024bfc3ad85a0a603085410682131a42342465092d50686346a96ac2630a4a0ea407285cf1f9e348497d8ca1068a3cdc68e8d07224e4b5438a52ff8a4a0ea476986b325fb0c4400890bea5f70394131821308e54be607081891f151f2e1d0839b1a32346c04387ca9f1b4be46868f8d0d614be61dd81a900ce3ff40768d07030a4bca97bc6d104f93e2e2e6851f042a095497a80091f154bd612a806320dd4b5639885a09b6f147c96a8001800200246db52f3887a340a978cbb70c893e2e2d08f8b03f54bbe7b88d109f9f0964072839b00ca4bbc46c821f042a086c6508d0b1a123cdc3b58d071a26061c97888dd00161a5c3758fcea5e3096437d87311f9d4bbe12c86c90dfe3f3a8ecc2710caa3a227b8c18125de341c79d802f020e04146828d0f031e063468f8d13167a0b348108d170ffa02ec05e90132442348c16185cf0c8e12f426381c323b212841b38d190f863dc437d52ef83061eac6824ed78b9a343a356c52505b60ea418845339d96061c356452f8a6614ba6ccc21b1dad10ee22a8457168910c6562845315a9109e21884270c1510de21b843b1d3133466f38cd1027a36626a5c13d028605146a552ed8a8e3b3a677c8e319dd4bae220860aa5d30464482414f892a053a973c4a1071536268178d889b1f4b9c6c7836f1a354b9e1b8836b1a313dae06f8f6b1c654b9616d88dca5c72e9c1bf8baaa24f0e6c89352df82e64b7a970c05d06094b7e0298126a5bb4b641e6437f80ae183c1bf52db86d638cc96cc7110e020d5a1bfc2e306fd2f4601c923f17a138ce1b58e32a5af082c2c352d584c6085c34650df8c1a437a969cc83259f16cc5ec52b99dea0f32926c60d05362e8a8d7c2a903420a8a67ac11912b919a63348cf49d13181c2bf911e9afb078c8574d7787ea3a242374cb989a6492c06848759afa21d465c82131aed368e085815c90eb4b3c10a8cb0903b469c4dc47f786fa11dc93847c187f246ba3d6c087010a3e0a271c3c509c507c63e081f10102020c3fb81770f591fde0f88027002e20723d6d0570f591f066d187f70aca07c478587c0903b3c2c09047f78fee234a0f8d05f103a02fc05a81f1038a209682b88010fab021492691d30572181c848907a83e307c43ea8da30ad221d20f8c0170052415c0de81f12572474c16680c1016a005c0148e55040633643d3481d9b4620942b2881c8fef1fdc6d152d18a9a07a26d1d05f1b4620aa925c0c3017e)))) (q (q (q (ReplayFast.packedGroup 6 0x40868478d188a7f14fc92d4f719a163d9e12a8d0e9e03194c8e2476b80be0e741558d1d204e051488c8d111a0e34141668ee100f603d481092211a1e191c81e872b0e5a1a8c05990db211e0964686930b1a3111060568f70884f017c26b839d05561cfc387878b095e0da4225846b2419076e5db84371a3e076c0ee84271a3a135c69181d906460cc468a8ca10ed63f242008e990882409a3b5c39f078234646c784af05ba4b62399c1891e011be61cf82650d211a6e0a28d068b4b084c37942118e661bf468a8211101e345a108c4db0556084468f839d03120f2c1b4844b08d612b2257c2ab078234646c783990795084609d92f2819b033468580f7a602343a066c2db0752146c1888ed300ca113c68780dd0432096468490270ed6344c8158f7104ba3432058c2591a1d01d60588d1b00ea0e7468f80cd0b4a3282066c0cd1a2e1a6c0588d1b00ea0e7468f81a71a06067409d8d0680eb03dc68380751942084468981a5095e340a108c075194203dc68380cd1a2e12bc681832f034e084468f44af819a430c68b407581ee341c03a807b1a0a067c99c40758162346c15584af00ea342c0c086f91a42085c858868c8df3033468b832d0df13c4e1918d1481ef02c468d82ab095e01d4685818101ee065c0cd8ca11a0a344c03d82610d1a3b461098d0e8557037c07182aa895f033468b80b11a3601d468584af194207346838331064a0cbc6908d151a3a147c26d8d2304c6033468b80b11a3601d4685806303023b4478980b30e7e1cb438783cb06d2112c23584c9095a347a789c0752686342a768c0b11a3634646c782dd25b20f2a257c4af00ea42c468544af8df2033468b80751a16060419683211a42345410b8db7007a348c426826380fa01fc98e41ff807a3452066c0751a1607fc68181a51a2609840c0819f1a0a01ec0588d1b0332341c07181a71a3e018c78085c9073602cc39686911da6136406680cb095e0c3c80286470a36171c691425b868a0cec6908f671a2907fe0588d1b03fe341c071839b00ea342c03181812622344c0d08d0500f64c34789930d0162346c0ff8d072622344c0d48d1f09b20e6c071813919423b4468e80751a16098c12d8d231a1a0cec1878d151da61c4c1e585811b1d4c360ff8d07027232847688d1d00ea4c3468553118162346c0ff8d070736038c09c8ca11da2347403a8d0b04c2001c986c521262107fe0588d1b073601d40ff8d0a9da302c468d839b00ea342c09d8d0703ff03dc0cb819b1942341468980df0ee902c66878ed11a4207fc65081cd1a0e01d46858181042a0954070832b066e345c68a852105b607cc7ba80b09da307fc1a18ca09d930cfc68e41ff83fe348419f86f883ff01d4685933703fe036c68381991a06066c689930d0516085c2908ec900223b420ffd33700ea342c10b818103fe345c29081f3216309848588d12a687096c98d4db7842e098c6db53378b4a347c1d3930d9a2e07fe19386f8816302c403a8d0b0a420e9c0ff8d1f034e06a4681828b1a2516960d3819d0b4942c60cd81a50b4b4ce4683454581c20374155cd07039a328203ac2ab00ea3282155c2ab01962edc2d286f91a4608242a290b0a58f14ec10242ab8196080c05c801b1caa0aac99b8d02855707440ec81db258e341c0cb819b05564c329a0c39d10994c36123898480eb032c10180b900e94b1e05c80cb0406006c0e88e551942342410c8d0e842302e406586f91942395400d82110cd7080c68542119a3a1be465081cd1a0e04ec681819f1a0a05dc05c8e55009e342402882610cd63484963821111e519ae0a28ca1067a345419883431a2e346c071866a8b4b169437ccd1d204e05140cc8d068b4b1be42d28d068df31be469080cb176e04e4681930d1a160824101853908523a62986d3410df2348409c8d03065a345c06d818100be06946898265033e341403d86911da64d0c19c930d06214d0e29293428b4b4d040cc81970336340c6828d130b4a342c3758774a6870cb468b46f9a686341c0cc86f9204d4d0e0a286f91a394d061d5933f1a3e069c81346f9a67e155c2cd80cb0df2342c2d28d03040608240ee843322214cfe1d4839f1a2e410e1938d1a8df3147c10b826303021be468181991a0e036c6db46f984c6060409c8d07032e066c6828d1300f60a2c37586f88b4b04e4683812b204e01842d286eb81ba343a2d2c19b1a2609940ce8d1f0c920eac0cb8d0500f6060406586970dd64cfc6909341208616929a0cd0f0b9e0cfc68d533f8336344c132819d1a3e19241d5933f1dae169299fc0cb20853e3e1058f8ea62b40ac03e8d0ca61f037c426512784a6343a862c25320df40ac68650438a360822466c39905ba0d5a397c3311a4115b60e68d0701c60d1419e8d1d1a2a15b489385cf1a1d15b61cd82018e263b4c7c941cd839a34841008d170e5e15b468e93151a360cdc79b92c701ee40ac466472f839a1cbc6904201839a3484100872f9e6e342410d8d0e84033a6c0e68d2101ee019c07682011a3e06740f883bb01a209bc6918d0f0b9a1f1c79b8247065617944c942019a0641bc07b82011a26348c32481910ada3474862872f2085431639880f720de348c1d582011a26192413281cd1a42343c2e685a2a0df03dc88287fea08740f43ab469d8d721bf489740f79a1603dc691869d1a1d) (ReplayFast.packedGroup 6 0xd64691826f1a1e342c2a2806303fe345c21e8d1f0eee346484783a31d6907fe07b83591a4609bc685826b1a1a073c0828d0504e2344c11580f503fe052c35486c7200507fe00c80f701760d64691826f1a16343c7b88e551942018c2a2822b020a341403d846b091a19e478183a10736346468d85a51c9607fa246c0f706b2348c1358d0d04de12321acc3591a1d123668581cf1ee219221acc109020e00b45db83591a16123468b8541040d12361ac8d0b0a8a1234650802d020e042425881051a0a041c0848f71005a14fc10344b1976e087c69082070a72472a246c0f701763ea21acc35904264c0410a8ca10e5e345a1acc545045603dc0828d0500f63dc41ac8d1f0756123465084b11a2e152428f872e8a9312c468b81cd1a0e018c2a286950da243c468682691a263f4c2e6872e8963151429290eb1a124b549818d1a891b08ac03181051a0a01ec7b886911da61a54753848d1a2e149497e448d84560414682807b1ee221346db803d1e2634821acc5451ee20d641cf83a91a36345c18f832b065234546508d210b9a11b66dd8fe286b315141158063020a341403d8f710d2210f497f8d16845703dc05d81051a0a3dc401080270156063c0c1818d1a3e341c6898e5f039a09b46918ca11a1e342c109843d08e6345a07bc1051a0a123468b80f7031e4cb207bc027004201d41ac80d101ee341c809822b1a46343c2e7839f01a642c468581051a0a01ec23692f481ef08ac6918549020a34140c1846d0456348c013802100ea0d6406880d32162342c031807b1ee21a5439880f70b4d11b62468d170456348c8588d0b020a341403d81071ee2147c6908433167a0c8c19483311a3a347c68a8d1b084e328207bc1051a0a060c03d8f71004e008403a835901a2034c8588d0b00c61a5c38b848d1a2e08ac691810701ee147c2ce8d21167a0ca468f87891a3503de8588d0b1ee2009c010807506b20344069848d1a2e11b468c80f70212041c5db90f11a1a160c975448d8456348c07b8027004201d41ac80d101a642c468581051a0a3dc429283a9091a341c0c181f2891b034c0e68473194111b61158d23074a009c010807506b2034406990b11a16018c0828d0500f6041c7b880f508da345c59e84b11a3d11b61158d232162342c2928652845701d41158d13020a04240838bb708da1234744860a891b11b41ac86b50b8e17245db8075020a041c084822b1a26123468c80f7004e008406880d31a0a3dc407a8d0f04fa1b2c351908f087e347a35acbb700ea041408381090456344c2468d190a363f043298d16891b15f42c0848d0c15194e07b8027004201d41ac80d101a642c468581051a0a3dc41d081f30306341c0e68661194112c60c780b30d4e423a236c027004201d41ac80d101a608ac68990b11a16018c0828d0500f604240838f71176e191c32986550c16347c0c7857d1a320e8c23680b30e5a12c207bd0b11a1615fc69080f71a2e0cc4297ced1194103de8588d0b0a5e03dc691452fa162342c1ac857f1a4208ac6898109020e2edc29786b51a1a1b3c2e385dd0b02343c68d8d19042632840e687031a0d1b3e08381091e011ad6082810702120d64013802100ea03445db90b11a161b3c069822b1a26018c682807b1ee203d4113848d0c161ad432a8d1f031e02cc353908f0afa346235ac075223d1236329911e86b30d648588d0b020a0424155875d1a36348c1d783b1075a345c24680f70d6a1bac65046b59a0a0aac68d83ad1a320ec468f846d075e348c35a83430a9d1ad668582ab1a360ebc68b852513b90d661cb8f7125de0e5c8588d0b00c60414682807b1ee21a5434886971d4e3b4c38286b51a460d641da8d170a4a1dac00880f7217d1dae1cb831086b30414682807b1ee20e5c8588d0b00c61a5c38286b50456344c68c8d23072e01ec7b880630d2e1c143488ed306b211b468f83bb208a345a1acc39706b20b7c16e8d171a2a0eec1d78d1f1a360c94190876b19411ad61cb83bd077e0ee468b8d1f1a3211b43bc46499d7a08a22bfc2151a1d08ae32486b50eba041468290b11a16041c08486cf00c62edc21f860b0afe08aa35ac6490eba041468290b11a16041c08486cf0d6a1a9c07a8d1f204234140318581045708ac68646cf976e1b3c68f83a70746345c68c87778afa4baa367cbb7087a345c36783a11a311b3e2be843f0c151ad6324875d020a34140c690b11a16018c03d8f710042009c03a80b3072e03443bb8d1f0d6a0e6c21e8d168d6b041c0848649020a34140c6807b1ee242c468580630eba02cc013802100ea0e5c06887771a3e1b3c35a8bb71a3603bc6878ca1042609f42e4932b1a2e0e8468c8f330a361ac498d4f338b8e15f4328860a8eef0e741d3932b1a2d1d76010802700ea034c15580d10766346a324c1051a0a06348588d0b1ee203d4010802700ea348c3bb80d30556034468d83af0762345c68f85250c9240143ae8f32a00b0aac68d83b11a3e0eb468c846d0d4e052a3bbcd23020a34140c690b11a16018c03d8f710a9202cc348872d1da61ddc8028d168eef0414682818d0042009c03a843d0866347c68e86490eee40f4235846d1a36346478d844a8a93041c08283ab0752347c59e8d168a8315042a4860a8a7f2edc29f8d230752146c03d92ef0cc93dc6128802d04063dc2858c02d0405)) (q (ReplayFast.packedGroup 6 0xdf681793211941098e69183b91a320efc68f807f00ca0aac1cb81d103b2342468682531fb61a5436388e084b7343c2e88545040a07440ec8d091b3234320edc1db258d08ae5db8437040d0846155826d04ce09bc6898d0d1a46064403e86f8825f001c7709026821b001c03a8131204d042e12c85452266342c9808472821300ec12c854508e601cc685867700d61b0403a825911c211cc68687c71a1503de6908ec91a42343c1a18ca10d360ecc03a81cd01e2328407b82131a1609bc29b90a081ef03c42a283b30212042c68686770d820e34685826f01ed042e0e68ca100e600f419a8d148213073465080f1076602141358edf067e409a07bc07500d614dc3e3904b1a1a2384684400d800e01d40984007976e00bc0068d1702123414085810d000e0e5c1d483a707420e6c6918d1f1a32346c24083670afa182c32883df1a5d001e003825b1a0d001e25780070456348c131812f1a3e08441d28d0b001a345c07b8d0300c23dc40e68ca11a1e3df41be86fb0dfa3a9c340812d00050df60068d17074a342c1158d23025e347c68784af039a328442c85211a42146c07b8d031ee20184003821104c63df40c88d131f0217641df81091a0a00bc3e183091a320b6c24083671a2a0df497844af874a342c12d8d07039a14ba12dc0070456348c131812f1a3e08441d28d0b001a345c07b8d0300c23dc40c281390d22328409d8ed304b508ae687800d1a2e0e946858525025e347c003821101ee340c7b88021004e4c040f981851a0e07347f28ca125f6346a003c3a51a16003468b80f71a063dc4257822b0962348c29280071a2609a46878d0d26024cf43588d1b0d721bf482386ad1a32392c68a44b1874a342c07b8d031ee203d4138826b1a2634340c8828b1e5912be1d28d0b025e347c0848d0501ee340c7b880f50902346403f822b095e348c1388d1303223c72257c1091a0a04bc68f84811a3211ac1d28d0b001a345c2929048874b42c41d282671a1a01f47b88d0f0a8a03dc681826d1a26064499d42118042009c03a80d3055603441d88d1a825f04bc68580f7001a12940848d05021a00b487b8206825f343c07b8d030326003468b80611ee215140978ca1039a341c1088d2304c61a5c09d86fd04b7096c68e42118a8a03dc6818193001a345c7b881ff8a4a4c040f9412f8a8a03dc6818193001a345c7b8821303e614942908d231a42098c07b8d031ee2064c68880f51d8604e4813828b1a0e344c1668ef68213343c2a280f71a06062c7b8807b00c212bc7818ebd021234340978d0b039e3dc4114410981ee340c5db8075028e49740ff8d231a1e0424108812f1a160a2c68984b11a3e15140c58f7100f601842578f030d4603d42c090208963009c010802f003200b432a91d922a60b2a257c0f71a0604bc68582110516344c687810903fe348c0a3800d1a2e00bc00c8021004e01d41d383a11a3e346432a85810596474488f42119a1e04240068d1701ee340c010802700ea084468984af072e0e6c3e582b301a112be687854501ee340c0c5807b1ee203d4761421182121514108800d1a2e03dc6818021004e01d41cb839b01a2346c07782b3a026089a084c54503fe348c0978d0b01ee051c92e8d030316003468b80f500ea09c41358d131a1a0424108814b074e0e6c2358d1f1a36170477184051db907fe0ff822b8a8a343a0ffc00d1a2e0ea40978d0b0a4a03dc681818b00f601847b886950d2e3a9c37e8d0f26024bf2097c3a5025e348429b853103fd084607b8d0300f6062c07a8f7100c23c0c3518f9e83ff003468b8d23075203dc681818b00f601847b880f5005e00b46878545040640ac78180cf0d46052c2359024825f03dc00681470aae04bc13790b0825f4974965854b0c0a043a006c12f01ee340c09681ff1a16343c1158ca1001a084428d8f710a8a084c000868c83ff00b481582031a1e3434136854503fe344a006c00d095e344a006c2b3194202bc108851b025e03dc681802d0516342c101800d0ead12be1598ca1072e03dc6818021004e01d499380d104e2348c246c32b26510ace108812f01ee340c01780190042009c0168075176e409c09c933f1a22341c69187ff0a8614f4685828b1a2609c41669153058508ae07b82b31a05084607b8d0304220acc6504211825e03dc68181391a22341c1d28d0b05163d8c689412f81ee04bc732867d04223284687902706420cb41158d14842304bc34f8717039a0cac192832f1a0e346c68a8d1d09b6084425740038426169400181f8825f03dc681812f0326061468f8d07039a328407b83598856409a097c0f71a0603d409742b3839a4c92113d335194107fe68780f71a0606447b880f503fe342c14582270dd20aca0ffcbb703fe3414085810d0a820e92113c699025d07fe07b8d0303220ab411380f503fe052c23583591a161b1410982150e5e32821accf7101ee340c0c88061044e051c1ac904d0e6200b43ff8d23074a146c29d8f871a410e96016820686b300b43ff8d2307560e9468f8d191f92181c59e41ff81ee340c0c8807d00c23dc435286a70cf602cc0848d0b03fe09bc691839f1a360c7c19583291a2a3284115cfe31a4107fe1cb8021004e00b403a80d1040a151c691839f2655042635486c7039e400a07bcf7101ea2edc08281070212341403d80f70456) (ReplayFast.packedGroup 6 0x173c1cf82671a1a01f41368d1304a2030403585450162328412d8d0903a2042c1028d170422347c18e822a842302c4650805f000e06549a0873f006a1c3c1704205840a146c89942058b9e098c213410b81623284687810904a2099c68680cd1a3601f410f8d210422345c102810a842314ec12f822b1a3d042e68a80b11942343c2a2810904ce343412d8d09019a346c16d91330162328402f800700ea146c3b681311da6084468140cd8212099c686826f1a46343c2a280b11942096c684831b043e34846888329067e0cd468b8d1d1a2a0334085431b84de348c2a280b119420c6c2e68d2106520cd468b8d1507520b6c01e87e300e50c6e128826f1a46099c686826d1a26033c2a2831b0a1201f42a280b11942017c03a86c10dda1bfc39f8fdf0b4606540c68d070c8e347c68284ed09a608a4697846b00223f2c68c431b84a209bc69180b1194215141d48d1706520c7c690846d1a29096e01d821900e619dc36088e0840b02c465082191a12076e0e88e9e821301ac68780b1194201d40ed8d1b1d8e34641028d1702120864982420583b6346c0358075075e03440f883291a4104260ed8d1b00d6343c0588ca100ea081468f83b101a207c407b8d230212342485b904a840b0e8403f81db1a3601ac68785450162328410280f71a4609647ed8665109a146c01d904b1a1108161d08d0f0162328403a81f101a20ecc691851d04b21e341c68d1083b701ac03a81db1a4207c4068825b1a42081418d8d16840b343c7e785bb1a45076e68780b11942076c68b839b040a146c29b8d2304b2173c1318427043234243ad85a0884f15140588ca1263e00143b692f70df5098e33b86f5260d08160ed8d171a1e02c465080752096342401d8219263e19fc36888d9040a098c85041db83b614ec03a83bd21410e96689828b26610e3622081931a050c3e01e8f6a84f34ccc683425f864634541968d1d016232847ed842683fb07f40e6c03b1d5502c668781cd04f2146c12f8d170162348c21b8d2103e2019c03a830f1a360ecc19b80d11a2a09bc13582db1a16343410a8f750d610c3e0e682790a36097c68b80b11a4610dc69081f100ce01d41cd85d1096209bc06883b9071a346438982df24d9073621b8d210176343c2468d0b039a086c98241cd84f210dc6908d0f01de346c12f8d170736146c0e68d03074a4c4c3898ed3061d073613c848d1a1603bc68d8d0f01a6146c12f8d17086e34840e68d07218a06141cd80650a5e1bd439f800b062114be2e885098d9209f2246c25f1a2e10dc69080ef1a360e6c68780d304f2146c0e68d070afe095428484ae84f3097c68b84371a42073468382791a16148424680d301de15fc6878d1b095e09541cd8509874a438c0f9448d84f2123468784b19a16097c0588d23086e34840f8806700ea12c406883b306fa346a258c4371a42085412f8d170a4202c469181cd1a0e09ac1388d0d1a261ac47348fd2891b097c68b84371a4209e468585210162348c0f8806700ea343c2e882151a360ecc19b80d11a2a09ac686869d0d610aae0288e5484f302c47678d2284bf02c469182ab04f2342412f8d0b1cd6491a12fc4371a42343c12f80ef1a36174413c8d09091a1c54368854504aa4c2213cc2ab086e3484687825f01de346c2e880bb2096342c10a848d0e2a1b4413c448d886e3484687825f01de346c2e881cd1a0e4c9c3c48246855710dc69080b11a46343c12f80ef1a3617442a281f100ce001c28d85471a16095410a82ab0d9a1b4c359871703f607240e58d09009e0b8601982e105ca123468a42ab855634340588d231a1e10dc69085471a16085412f80ef1a3617440e68d071fa64cbc68942ab8162348c68784371a42151c68582150a36097c0778d1b0ba21ac435986cd04f312c49938d0284bf02c469183bd086e34840f8806700ea03440e68d070162348c1388d13030e09ac686807d1a1e10dc690826f1a16085403182510a8a0cac68d85d11fa61b3436486b30e7e3a941ce828b048f4bcc68f40b1886e34840f88067000e02c428f851d1a16345c1958d1b05560e7c2e582471a12013c0e8803305b20b841728d1525b63462123c4371a4202c428d851d1a2e0cac68d85cb073e0aac28f8d0b0416343412f81cd1a0e0cbc68e84db079e1c543688d0f043609e2058c52f1a3602c468b82471a164c0c68742478a12082c21b8d212266343c1238d0904362642284c0b1086e34842cd81f100ce001c2a78531009e07440198509222114c62cd84370162153c81585308a7309643484531886e34842978d1b066e3dda297c0b11a2e10dc98b8d20891b38cc68c40b1886e34840588d0f042a086c6858ff91a1102c668780b11a1644140e68d071d72344c0c3832b1a360e7c21b8d210b9a166c68d85e50fea1fc475040b18162347c1d584371a42073468392f91a1d02c621b8d2101620734683848d015e061c6898ed71f19123621b8d211a1e15142468f8a8963073468380071fa63b8468944af84aa0e6c29093130e263b4c3598f88886f0734683800d1a0604ec40f43a5839a341c26c84db2646347a1cbc39b1ec90e360e68d0707360ee41df8d191a3e1c0c26c93131a410df668b8d0b071a34241be8d2325f63f3c650856d1a410e3612a806505560e5c96a8d2307720efc68c8d1f00fe0b7c7ed91030d21))) (q (q (ReplayFast.packedGroup 6 0x16743cb91588d5340b431746a5893639e234fc59d058d1a6e24d92b68d3314049004695876602ba346c68d01a2133493b468d89963eaa33ecfd706c603440a7c4c9029d19ae2dc8fe10b1a164c3854285820e0a12332c58b0b0a198613585c68ca71d942e946518b3a05aa324c44901fa48922f2c20904da0a8a0f0c23b03c1176e6ec8da5027233922ecc1e31dcd172e90489908b07114c2c145c3880234e22d3c7690ea248022d1c6dd0511160e4c585830ae628e451d89f90a0218740fb81e720ca09fc3a0874b0dbe1b7414781370511160e26a8cee8aff0c1c22443cd87360f322b6c4ff0bd241e42c34549819a1814325442583da07bc2cb8f0887d73d3c7c1404d8ada05ec0bf85830a9201341f5860f01fe3e841f680f287d70134307863f0caa15b40bd817f01fe0fac8428d2f247e0e4a1f5c04d0c7e09c432a856d02f605fc1df83eb1a5e3ba47cd43eb8c1e18fc07f8655035209c41df84b31c6e0a7c2bf8f9a809b160c2a48271035219542b6817b02fe03fc04182cb02aa0a7489684250c8a18a402683eb0c15160e2b6817f21d219542b6817b0c8a05fc2d185930b4e155c156859b0b05169e2b6860d05fe188421245a38caa06a413885a30b4e3b8a2d1c56d21d2109432a8271077e168a2d3c1550595168e036806b0c523cc47c24583904e0b1c41644259bc63e02026d1211fa201342ed80f287d710941f584fc8aff45bc1b3456d892a126c89645498caa06a41388e5f01060b240bd9069092a3b8a2a2d269251616d2260c6250982170c32b416382ba058c0d184848a8733e41b68cf68a8334946da453f84da3e8a054c0e9015114f622583490a730eb41b3435587460d52298d31f07361f8a297cfe70f85142607f819702bd12c6074849d80a60292246c5ab1f9911e625c814e88e7164486c444186c23e9a21bc50f0199109e2b282c6876b0ed42138ccf041e375a213c219041a33321dacdcf1996084c6e643af8b2608d412643a5878a174a1c6c7430dae426428a437d8b5619621acc5a90c210c6e2cb85e685c316bc7c842b385e2144a13cc1110939098e2cc824e84bf00bc00e8120848f04644af422b94be29341e28a30844f11549534205810e0edc81b41ff87be071a0fccdaf1b0604d467841f3a4c607cc6a88143198507ce09e8137196905ae2ac8501118104be6d88cd0821b15c442940f78b2608d42c540cd86c23eb205bc59920f902c61ce81950e7d02be138903880eb038429c400d8342494a004c0e31f69001e2e383b90b15000e2c88fe08003000c6858001224e41ba001cf670003003400080b11942000c0038d170012404c1ce80cc801302c400682271a05001e0068d03000202c41cd82b28007000c0068d030162328409c8d111ec6341a001cd0f0002034c0588ca100be00346818d130322001c34886b30e7e19dc0048d0b0516000a004c0b11942002401d8d0903a2000405d8202801300346818d13032202c4650805f0002034c003873f0cee02ec89d80af1a11001e689800d1a06000405d80b7000e01f403f80091a1a346407b8d0903a6219468a810d00ea19dc75b812f2276342a097c28b03f1043600080bb01623284109866a80eb00040588ca1000e01d4084901304f103de0068d031a2602c46508219262a342c14587d0815f02c465082190002034c039400588c60a6a000c001000a345c0588ca1015e340c0c980cd86b2347a057c0af1a26001468b80b1194210cc09740af8002001468b8191032a091a000c0f71a3602bc0028d1700da343c0668d0b04aa02c465082130a8a001c03a816b1a1a000468a803d0212213433b807f00123adc68c81f9076a3ff41d2400182d6343404280af000a345c0368d0f019a342c12a80b11942084c2a2805f00ea0434348807f1a320ed4068826b1a4607cc28d800083e7001468b80cd1a160c8c118851f1a4105ae0578d0f019a342c12a80b11942151402f807d0d2204360588ca11a1e0334685821301ee346c33d81091a2a001468b83210219042601e931e81ef001468b80b119420c9c08640af816232840069027000a345c0578d1f073a410a057c0050856345a002c0f7015e001207bc1091a3602c46508d0f0a8a033468582550426198429280f6800b05ac03481f30742001468c41f38212346c68780cd1a1609540588ca1042615140f981ff01ef148407b8d22800b042468d80751d8e042468d8d0f019a342c12a80b11942084c2a284731a4603dc13585211a1a1ac435c8eb70dfa19dc18680050b4905ae68780cd1a1609542a2816b1a460ea40ff416b8212346c68780cd1a1609540588ca1042603dc290878d1a32160468686b11d6e19dc7f1902706663452084c3071a1e0334685825501623284109854500ea4bec1be839b1a46198428d85211a420424686808504d603440348d0302d61e74085416b832205ac6894109819a342c0588ca11a1e084c12a839b0a8a19842908d210a364bec691830706fa04246898271040a05ac6818fb3010634140c78d1f085e04320b5c00700ea2edc0c58193030a341468f8d071f021764322816b042311e40af4205819a342c03e839b01623284687825504261514085c05f1ef904260668d0b00fa0e6c0588ca11a1e0954109854500be3df41cd81911a06343c0668d0b04aa4bba066c10904de348c68780cd1a36) (ReplayFast.packedGroup 6 0x1465c48a3800a228a6a6c00524ed029e00280a69a8f001493d4cc5800a476a65ac00524d132960028ee4909f001442745b5800a16d246dc00523d90476002811c919700147ce48b3800a490a1eac00507a9220e0028f1a90bb00148e84847800a4252421c0051ff920e60029030906f00147fb4835800a405a409c0051fc91fee0028e5e81a3001406843d9800a0f62019c00500651fe62d5823500da195a3f9c49b1bc51fb617f900c8fcf12dc69c4579898e463c24a885d0af23de23eec5ef05651f3e2cc8f788bd70bc46a387370ece0dd48fa83a48a270bc437585e90bd6420428947cda346448a3a2c4550e891e8e0f3855d1d511e76002923320ae422c2fc85f70b2a16ac1be87f1045e178c45986568f2b02847ea817d06a6466a3acc4a111b501b67d3806d00551d168d1915c8b1b141c2dc858c8e731894852464b800a192c0ad8d3906c2163c14f83eb0b12397c1f3809321f51b9e11a91b101ed1b16002815520c20d948ea40c5818a41da2a9c553053e192a310c3bf1e8d154e2c88361019a16242838f808a8734e41ff860508c3124c1b080cd1f8a12220f9c48f096e18142ff84850afa07ca204c60b05ff00147a741f98b7218420f9c4b70cad0576894876680db14346a2406989263cba033c49306c2164469c84891c8a10240ae40258b724272011d25702fd008625881730242048c08186e6802b150c6524005804a008c0368069244611843118553202a112425283f3000a15cc3e787ed0ff6481c3f987e722b214043ac8794800b07cc0028015004600843a28125004a1184863806900ce188441a88cb0232079c6578d4d027a359a0f9c005004600942309015094a488c2ab85530a3607dc42392070c32210c3568838800b0054002802300421d14092802508c201a40338883203a428c662402585fe008e01183c10d8a001403480670042005414b87f903f207cc0978121024a06f401241f9800a008400a844f08b604943d187dd106e1adc08c81ab0e72204a035c2970d6d008e01186c50f9d008e362806b0f46005401181ef0f9a098c2c98fbb245101ae22d86c50ff2185c6af877d0e361b5c036806b00d2019c01080150f3a1f746b48125052e04640fc8d811aa235fc6bc8cb51ad645c41cd812d0092039412a884c9ad3113c17690dc9abf01b4033862f0c62155c8d047f98d8a1fe269fc375074a12948f34d2d841a2e72693c1f70ac2442a692c5930b0d1b1686382970d89348e307849717e932ce6b48cb3041e357a441c06b203a35ca43fc4911a7d21ee9018d7a8f530ed46d5814502761ea41068cbe90ef3adc33b85a48fa711ac1b342638142098a20cc419247d001600a80230fa607bc00286c580d6019c66c46b58a0247a2002c29b000a220c17f84690aa712f480a40c78a0e16e48b2400590f61ad4002806d00d240542a984a50d8a031a35ac87b0d6a0a6a438c21919d11ad6234806d00d240542a984a50d8a21fc91192090aae1f4c43b86b510e11b16362916310ed1b16036806b21f245d42ab86c49a4314042ac851290f721ec90382949a3f06e491b4d1d84760aa268dc05b23d5105e2c98417107d346630386030c1215448fb92ca8847127c21145458a8a49a47e64d1786da023a087c5fb0bfa043a68ac0ed05ad11f623e83b705cd344e1cc836d0796344677a808c9a1f165c7ad4d0d85b601941d48ed49a17102420380328a8334942a08d2706e236e258acb15243e2c7a01fc03f201534261cf85cf079d341e27e819d09e9341632d84f70d2a13d2681c0f70772403267cc05503dd33de2ad8d7d1d890fbe1f785e299e3164c28782330b0d334609e8de0999f01cc3e380390001330e11a8f449943203c7f78f7e87f702141fd4bb780f63c5214ec1a1053a368a5bfc5750f712df65be88f90ab623d25bec55d0ad225fa5b0c2d5120126865b0845316fd0b1616291d11c5905de0bb817f092a356a4cec07d04a61a424cdc99d134211444cd4b5d85e24614159438b872244241c54161834605822ebc3c50bad2cf62d491908b6315c42d84b2588a23a024eec5b91fc1257e30a85630c5d23666fc8e21041a3842466c3b906cd116608884588eeb0e643ba48c58232258a093c02f003a049a460c5bd1fc122de38d8e80912f16741d2485f955a1144558482d88aa2c92413cb7d08a62d72012c0251189207e2f087ff8686178a3fac5ab2581058e0b1848a8cd7141c335469581e21a52257c215095d1f0630787c086bb0d748ab47f18b1e22da3e8c21320811f2e1b588cc8a17141c94442378a1608da3e3c03724f11ec61d6885e8057163c3d840178056005a3cbc597049d12c60b984b08a13059c284478d8c4e3eda3c4c58f24f91de603c8d2c8eef020444b4165833e05923b6c0eb25611dae8ef92188ecb03747f6401f826e492200bc017003d1d762c79250899b13348cb475b812643f23abc1ed03de074c838472f81d23fca396c0e921fd1c1602c8e8a8e070484091805b071d084624c84fc82df068c07f816f04211bfe1a1833d10451be613682088dd70bc4228929288df137423783c106a64b9a374d14d0c651b4e3118d8c8c03165c7dd447f8c1218048e1847f167d1b3e0dc82d685431664150917923a11b2e2cb8425049d194e2ce8652844b158c0fb82248d8b166c3bf46c18e76112235ac6190d5b)) (q (ReplayFast.packedGroup 6 0x462a6c2c62b052e1adc7e4845f024618ac14b92e91b090ba696182e89faf232c1684fd198ce19127d5cfab1491344e06c8d128a47166c291467da4ca19f411782489a7f189469f4fcf898e460a45dc29711753f2e74a892a9c430ae42464cf39bf233cc10c8e20837f06dc0df4fc988aa24127e2c1a301a13f062b885de8a9f16a484887892056112c2a749f38ad215944f94fb7817247c27dac88307293eae2288a388b1b009423e858c9f530cf41ca4fa79e72092a7d1c5ab1bc2178a7cfc5570a1643427cec35b01a13e0e4c48993074a26323fcc2351f061fe27cdca5f0ace29527cac5c10b7e03426f5c9af134e26ac4d48deb134926de39b87671a7d26ce4dc89b3136e144c4da4f918b1e401a598c2bb20312cae5988453165519ae28385b90cd64a7a55acad3156a2b6c2898ac288ef18942c985b908ee27727c6c9b115c6159c56e4f8b83560b5a23bc4770c893e266f091aa83bb081c81581dd00553e1e1ef85389cbb2d2c1788b3082a718a418e8152898716e494e802523e608bc26143d587aa3972778c5ab1de20df27c1c5ff00553d765a9845316e5130e26182c29e273ebc7894f238b0e162428683669e273b8432d4ef19f46195a5bbc2e10b0d14fe29f87ac8fcf00cc1b283ea88ef11dc32b453f8c0a497a25bc5b90c4a009429f865888c3115c5bb41f3896e07cc3f38461232919d67ae84a90ce939e62d48e258a0e478a702c2f122d20aca23cc47901a10b2615191af0591223e17d859106be0f7c973440782aa125420383650915149e2808527111e14526f7c0bb017a171a189c2e5062619926f5c5650a25071e1ef8591038d2cee28c88b505e22cea329c6190ca536f61af8fac9b531c6c8314d9396b2114c5bc4d8f8c0618247784d89888e0cb42264d87953618ba680cd931e2634026b4c50722a235a40194d439b1e36246c347c18a0e1f02657ccaf041a32c20bbc17705a9341668283e787ce0b5a671ce7905ad1486708813d1b49147e987884d01aa350a28ec51d0a3e1484712451d9c16147470b4007800e161a438c5870b12021c17f47d79bd6340409c8dbc8b6b16d486b87d719c516d670288711bdd06fe0df85b490f736a4109887a9b5335cc09a8da889e313c47914e79a0ae39e276cc0bb01960702067c0cf1db13df671892168b4f169c1d24f79892e11a491183f90fde188c8dd83230c913dde2ac850116b93dd657582f115e935261b583711a913dc622b845515e93dae5338a6914d6144c5324f678bde104a3eec7dd10a91e567408efb02221e52126c08501020932162c8db058a00ca7b2c2ed0222108a7b1cb27078a2d12767cecf0bc50b160a881a105893b561098ed4994f126c77b44d189a2329a7abc03d21713bde3138ef6896b189c25a4d7f857235fa289c4510a2500fe06c803e9a13039468446ad8c321ab2796c0e31e5921e624a887886bb124c1ae4ec180be3b0233ec4010cf91ab62b386ac9e9f00f42974f3381c23f7a004c189001107f610781fc8a6703842994f3184a64c22451c45f11453cb61cd8f949e3b084c42c4cc5a3a6331278dc05b06093c56314831d07f2116c9124f13826a36f241cc2c1057e20e2267cfcd099e32d2780c62b00d51e5617687949af33a043b18f5720a51716260909d0b8a35e277bc45f096913ee22f84fa9deb2d442b489d289f712f47d882cd09f535d62008d749dcb15a447b4edd952615a44cf4d75863a18a46ba92c48807125c2014ed788b6107a76ac2551d2134662688f608913056468c84890c1248d268cc15909152dee2fe8d188d9f1b3c23f45638ac626ac2ad89ac8ac715a42b18ad896b72d6c2288b7a9da3127c201c629063a116c1fc86490fdd054e0a7840102a64672017c02f08064892764ca8f08a22a1a763c0bb017206e416582d49d173a2c1244ec581d2092a0afc1a302bd342e075918682af342c0ab8ff49d8702641c84eb580aa01640bf4eab88aa115c5a446318c621df438d86d722be0a22754c0bb019e0fc2753c1a909a53a9605d80a49d4316a44294e8ba30e092a744c2ad236e38d273cc85306360f9e34a82d087af0f9c1eb80d091670bf44594e6b891e1912734cb7d121527be4f78e6896fb18ac5be4e6993d2158c5c24e658ad2158c52849ef8ab615a44f7414f8802053a72fc2270ab610ea725c0b9017a134a722ced304b937861ed83ed01a1375e2d48507201a24022efc58f0b52177a6e7c63f0bcd37361248cf9049536ee00c809b02ed36e6942841c9b6f184c2538e6e9a0b190c2f043fb87b20fec0684b158aca2c5225ac4bd1a090d8e25a8363090936d624f87ee9b5f095c0584d69880635a26d5c6110b7616f4465923101a11e5625087949b4716ec2de80d09b33092c7318cf89b1b183c24f8de29a0b341432b4d81a5061c0a67ec20b0b15329e26780d0802b005467e836b06e2329a6bfc8011969008e011817c882f055420b41a18342475a2a2c2b923a646fc23fc78d0a89032623f80c887f706fc27e415f8e76057c14191c6800b00141fd4d7b800a49aa685c0051a1534160028d048e0b001438242c5800a0b1233ec0050cf91a5600286948d1b001434642a1800a0a821f5c00507d5081600282049af3001484b4d69800a486a170c00505c1151600285449abf00147634865800a2192057c005015d354600290829973) (ReplayFast.packedGroup 6 0x36042414013802611e40a9858d20be168435e82b9057a19f43628f948cfb0aec33e46bd802611e40a9858d0d7a1682362c1b924ca0254321905d02fe03fc6ad46bd8c56417c2c99265049e32d436283b70b0a17e435e46c58b2618ac32b85f70d7b3c7c864467d892a164c932864520b617dc346458d802619f42c6862b0b72168415c86c48cfb19f42c680130c563f9415d82b90dd60a5c335862b0d7919ae283866b253e4a3c6a246eb8c56004c2c68fe505720094362c2970d7b261437c85771be519f696080128b4318ac7f2458d802618ac7d2858f092f3f9415e82bb1f4511e631585570f7207a47cf86250b72141c81586590b1a161c31f929082a7054c00985a1092e2454009815308f2079c24b86171dce38fc27f89310b7246d47af45a1880623a225ec4bd0049158e30b8914892f054c201801288f324bc201c2b906c708d44179142837f415c1b181bf21910d8e1f491aa82a7054c47f41ad87d23e420a9c62b0026022614b92948027004c0448153044a06b42b28569080642bc1b189ae880702240d68565002642bc49990af0aae214c2d48562835b004c044822502a606b48578363135615ac56d43638b26155c31588531f763f942d48e5f1d11054e04480130c5601ac0a981ad04eb159477241ad8b4224ba0a9c5571a1d0226044815304ea004c0d690af08e20ac655c8ad70a262b1a13ac62b00d606b62d08089126d054e0448013215e2b7a044c013035a11c400985a106c609d41588089155a054c6f540898b263bbc3c1866f0efa1c24309866707ba2b0c6f583a51e7e166c27f824f01121612158c0130b420d8c13a8acf1566164c77787830cde1df43848adb074a166c2ce8ad90562093a0a9ceef02a61df21b1cf0103590bce834849b06c611e213ac1ad0026180400981ad0b2e09d42d08eef0ef638c424b867d05e62ab42288403155d0bce777877b1c621df433382f3157519f62cb90570cf9175e14b8c62892f06b478082750b422ac41eeceef0efa199c55e4275835a363400985a1035a165c78090571dde1dec718843b159e100c33e8ac884e72ebc6288219183506b677787850e7a1dec71887830cde1df43a1861307ba125c2d0892f125a24cc3d987af11d2249c2eb859f20ca079c13982750a06141428c838d008e044c7588457035a138a33ac0f71a060d9a24bc3dd002618ac76d8797052e0b5c1688e6701d2211a1eec01307ba168469184968ccf1d0c35e4497925e249c777877d0e8624cc49488e920ca0bc424b43dd80263b6c3cb83dd0cce19d46918613155a115408c863103ce269233ac66700263b6c3cb83dd1a461d14494466780263b6c3cb892f07bb18ac116829705ae0b440db8837055a0f7445482c6844b155c4f78ea113e608922d0d0af002511c6307840f893e2fd2201c3fd231a36da1fbc59b249d0bce1fe859b0bc6115c1e08db685df166c45d42b19fc2022604483531ffd07962c9867c835f0bc420787cc802706bc0f28012844b2e242b589e883cb155c73c811b823605262b292268237263c2b58a528027004c0d7811b1da2239208dc1af0806004c08d81e503ce280c30b862f12261df41c6926f02220bb40a441e5835e100c009811b03ca18ac14b845703ce116c6fc41e59dde1df436b8743173e27ec28c917105da0444484814988b6108a08dca5714563bbc3c2873d1492283c485845702360dd40a48a52823712942538f271485004e00989971dde263c362877c8027100c0098a57149e28cc2898a408027100c0d7811b002505262b8858f1fbe153a08dceef0efa1e1439e87430c2618ac08d81ab052e33bc0a48a2502a7079c08c838c8293079451b84e303ce28f42b88dfa8237054c777877d0f0a1cf4392871b0e86184c0a481e51452202440381e71e7e1144503838d0a061414088811b022a37943338a270d4e35e20a4ceef0ef638c43be87250e86184c51b89f9101a202c0f38f3f14120e3428c85ef0a06141408880471bca28d42538e8708e20ac40a441e58dd60bc45cf851882a73bbc3be87430449004e21d890b1dde1e1439e877d0e361b5c28d8a49147227f440d8a2b102e19d48f2811921ba4694521917105e60bbc1fb815303ca004c252873106ea43bc3bf82af0b411b163a1898913161af617887dc892f17bc42a44039e02244c0d784031e02125a316c62b2191125e777877d0e86242c112d115224a14620d7c62b0c5a06bc0f4858f1f7639a20d7c62d092e06bc4cb8eef11ca1e0c3378d8d1f0506be52e84970c5a2a6c307862b052e06bc112862b16b5089624f8d84835f38f44858eef0f0a1cf43bd86df0f061af452489fd14a2206c40b845704fe283c0fb8675051e0a3409682ad055e1fbc08f86c51486129c3b19163035e04e475f822494bb295c0f38ee714b938f624f890a9b0b079c46ccee71219125e24b862b00d6239224bc62b0c5a0a5c46c84970c1e2d6e6f1857703ce37ea46cc62b00d6242a316c62d1cca263c3eac55b132118b66c28a9b0c5a38f47d587d5173e079c228898a8fab146445a8b5b1dde1df41c6840d147518b66c28a9b0c5a1e0c33788d9130a265c3ea8f83932626442ce8f828fab18ac3ea858f1f923f9614b82d09fbf05548be8dad094a17f48a74fdb8df20b5246cc62b052e0b4437c88d91be60d1466c4fc9855a0adc15a8e351bc2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44dc22d8db905fa006600c88da857f055424a82be85931eac098828305490afe152828323f50ac6122925484f318ac13c801304ea41542cb849684f3000c13c860104e909e6001827520ae18ac0098fe5055a09e415082bf0b3616b416388cb05610afe89a90570b2e46ac67883db03de3734465809b00b2211c0bb42a18b2e3b1c11a922a84f344d482b849b037a444c75a85fb0bf207bc36587f1006233c411980950b5e0fac179836684eb07b400941f38b223e5495d40cf819e02bc4238fc681631ccc94f4069a52e40ac285400380d209d416480031bae2df4034c003016201a4480892503f207cc2ec894283e7164411a83af013e0264286808110ba33148d788391f2a0d6c2c440698162000c03482c9129224044a282350a1a07cc21382ad054107ce480859b0b3a18444a140698162164403481f31f4a0b241b182c1057e3e8a0f9c06903e609e4058800305920c6c17782ad129243bc253893c8637000c49f42ef846a1434150d00f05420a9a164c003124909e600181f3016201a4266892483e702c400180690932249411a90ed219e17f416440c9846a0b22034c0031201006611d8cc4800701a42ab80b11eb2000c0f9831a800718ac05880690aca03242ab81f11eb209e418d85070006006411a83ef1a06372c465882f054e45846c740198aca24ca001c5070b22124c26682ef06c20d744608003019a08cc01980191b46220c761431b8ab615944be42798b22126469183c90c8907ce2dc8e24819301a42b2890f00d202c41f085690aae177c3ea40698636032413c84030ac607cc13c80b10b3218bc3be871b00d224b448a892908a209fc4958e8107ea192c3b9893109fe0f92034c77d0e8601a4176851903ce23a20f9c0b104f207cc48a89290c2e3f2a13cc279016211e426584cd1246185c317877d0e36258c4b691e512e51336249924b0971132e2cc8499102a19142fe85f907dd11e613c893688eb141c1f2c5b9252e0c74815916480d316641b080691c3e416c2fb85f90132162c117868c8193032418dcf970161032613c80b10636244c47f8591120a242422886330dd21df4176871b0e4a032448383f5164a11d4325835313ba2432064c2b923a6124c26680c91ce6387c03484cb01d617f42fb83e501a10c6e47f80b104f2244c24c8f2f0bee17f415c8b3f07ca470c9338fd885df027c1808e1e84f30bbc2a1831b01621644777877b1c621df4392861304f211e41fe84a70b36193c156924f1266167449885070a460fd47cb892888f33bbc3bd8e310f7625a449584790c0e141c80791b912cd11e611a850d0b220fbc8bc885c84f30bbc23c80b111e225c413c81e712b2046474742799dde1df43a188f112e2079c28c8e8f05da09e2177c543016218ac1f082ef2355150e18d84790162150c48789071dde1dec718890907fa16742cf85071219167e777877b1c62241c48485910efa1c9429183f51f2e2412291c3fd0a4642322a1c0b1167a445446c431b863602c225cc36101ee1b9c302854288f302c42c8849906363cbc7df85fd0bf2205425c83ef08f112e648289070c263a5223cc61312563a5449443ef846a403c6818dcb11950c6e03485fb0bf20c6a1e4c2970246091c5eb431b88e634e42cd9240855f08d430885bd059106fe22b90e0836f38fc87086171d9104362d4810c822b1d340f040b1863602c42b2855b0ad2272439c81bf138d02c60db831b0e72078c1f789170c2e3b9c4a8862f1c7e1df4281850524de240c4a9894d0e72078c30b862f0efa1b5c13f89270f6e0a24023877b1c621e0c33787871e1e164c30881f9046a166c4ab856d0efe174c2cf84ab055e0f240588eb10dde045417a43ef86361ce40f18ee712a206fe2d4810d03d906de0db85690aca0c6c39c89c90aae343c0f641b7863624e40db831b08f2245c30b827f0e72078c3c38f0f0a0e38fc31785030a0a1df43c187b71206254c493838d24de19bc691900d03f2011c4a5859b12ae0454213877f237a174c3318195055e0e740728f02836f1ce4315858f08f242443c485a903da3c140df91ab045e1b2c1f78d5f003a06dc29c82d5091e39ac25c8ee9231111e618d873903c63b9c4a84477966200942dc847703f219aa18dc31b0f5e15a423c88fa8f5f1ce40f1831b0f5e1ecc30b862f0efa0e34937811105da3b5a3d9c73903c6248c773891f11fa07e448a47af8e72078c3d987af12923b9c25e89428f671ce40f187b30c2e3b9c317877d0cce2574494890503f2258a3d9c9190a26246a3d7c7af0c2e3b9c3d9862f0efa199c4ae869912511ece4b182f120651ebe49190d312290c6e39c81e31dce1ebc2ab85650ad223dc18d85a910a607b218dc931121a0c6c6858cc28f5f1ce40f186131dde38fc3be877b0be21d0c36b8e310a320bb4178828902223b5c48289290b2608d42b682ad054607546e641578502055a209c2f108251d162ce81e08e73004c48090af1249130e0fc84c28e6740ac94e47318b1e032c1348b768dd7155c3dc46bd8d7a3aaa362c55b0aca296235ec44f07f21a4c78a81070f811a6615c873883c3157434c41578a1e078200cc01902ad1636109858c8cfb15c473c450d8a1a36f2325c55b214d154e071873282af02fc0ab402180a600822a1c64b0aa6150a2c6c39b10b10a8604182a084b7037412d41538922) (ReplayFast.packedGroup 6 0xf8400b8023000602842c88263013a109200bc02307c2000c0118f91054216440d081b51f82000c0238017029200620dac59106be0bec973414983da18ac023829324421be472a83128047000c167802304c6417c2c88fbd0142128492a81b5044d008e16783df00450276250809d2279008e00182cf004606ec0da88150292141c6d1929f20563f1a011c2cf0046113c1084149859e008c22780030942205465385910342223c0a484f48343128404e90f482930b3c25f84bb008e205400182bf0541008e02380030292008c86f92328047000c0a4826301420b3c25081a109d63e5c7239135201234e401141a181421284232925482930b3c0d08465029106860d081498c56011c14c82cf0b22000c25081491c520f7c0f98f391f5107ce0f68df919e620720d0c2cf008e2054315800303e606840f68149053212840ff8c671e5d07fe0dd84eb036a0a6426a859106d215dc19c83450a0e368c0ff8fc71e3e40ac66c82f283e70f7c16741a1829218ac0238299059e164400184a11fa20ce40d0809d03fd068614a82cf0006011c44788150c560a642c884a106720d140ff81f325ce0d6c17f82a10b8a006418b82c5034208dc068431783da18ac023829923f200b475c831399b2261a17fc42f1e5e49345ff813917d10afe42e82bf02a238b2179cc6118ca319c1ce8339068a4a947ab8ba2852b0b3c1ef8003008e18ac14a8591094213e4322842f17fe2fa409c8ba30d8a0d1463342bf85fe0afc7b98018859f011c3158b15059d0b9e1af8032859f011c001862b059e0b9c7cb8f7085cf028414a82f306c2387c17380b685e7098c89a80a10b2212847dd90090047330c01142e786660cd471442d39dfa1f1a167c2cf0c1e214400142cf808e000c167823914090b3e02388e313ea285c30b82cf023218c211cc5910942450411c42cf8c661df438d82871d022862150c047140909e6178840b228d089622a91dc83e70f8c74940cf8aaa0cb42a64047884e011c0f8855700060b3c06786eb0c02214c150859b0b520b840d982d5055a397c71a8224819f011c2ad856504f2011c0f9862b002607a489a8f15019d0b3e0f9827484f31af423041f3884e011c2c885650aae000c3158f5903d21af47dd80cf8ad215944f08edd1c921df438d86d71dea046486e851122e103162c88fbb018a4a540d981b903e6164473a80cf05a107ce2c881f2818b4734400859105a639d406241af8c1e2142033c3170625011e0338f97008d019e0338003008e1284315862d036606e483f8297035e07ce73a81f31af506be2c88046818b0ae415e80c5012e07cc6bf40c5894206bc35740678006011c062827900cd0b262bb8c6684f3128483f81b3044f166405084a12116098c119822f03de0c047da41b7875e1c12062c003008e019c0508cc30006011c033862b084e0f9446380a1094205ec07f923f0f563e8414b88231b660cfc6d88de680cf000c02384a10b22031403381b720fe09e43158297037206cc2c884a1044e15dc7e841b7808e164400184a104f2011c2c881b71f3241ea15fd1171f8e08ec01941b780ce18ac21380c5008e164400184a1052e238c15f81b70aee089c04b8e770eb61abc0a88124844f368c11341b783da37ec71481b7173d0afe15b82ce836f37a40db81bf1c561364713888306820ad41648db280cf011c2c88003094218b403382798bf2191211cc36120ed089e2c88fc70b0a08e47ce41bf8b22134c77192ba836f12841b0847307fe0554244862080cf000c0dc81b30356109c023806707ca18cc3c2873d142628343b18a0a80cf11cc066800500cd06be0bd80ff247e387c71b40c5808e1644001862b1cea1eb406290c9036606e414b82e125763f5a062c003008e164473a87ad1d8e168439882cb036618b2023c00304ea11c40628427008e18ac044885f04f209d40628427008e18ac044801303c63b9c55a8f6b1d1e185c2d9903508ee0bc456040478026078c319877d0e860e3428a85190a06141402380c504f218cc3be801303c61d0c45a87850e7a1e0c337871b084e18ac0d78089156a2b0469f8abc818b004c0f18003057e113c0628f01036e17a4317877d071a3d9493741b79c7e184c30b81bf151d031600981e3057e0b9c77383af04ea000c0db84ff0b260f941138235201a19d41a880c51f3248ac3fd41b7a27206da173c2bf089e004c13a82790006126c0de8eb503de074c0eb859305ce33c42c592bf1dd50b9e2c983af093606f4352922f1d6a17ec0f781d3046e48ac2c582f31f0d0afe00983af226a078c13a80030c661df43a1838d0222438428c84ff05da0afc24f887f0842164c33a8023047e162c2c383b905cd0ebe018914a857f004c0f1862b04f2109c319877d071a1d0c0018297057e438428c85030a0a011e023811302322224443865e857f004c0f186330efa1e1439e877b1c621c6c13a81af21c213fc15f83af1f16138a1d7c8a10b262b0c5af8d03046a0ebc1aed22b11950afe319877d0e3606bc5a683dd057e0d72213c62b00d6000a1f2c45708aa2af21e4cf95249d0afe777877b1c621df43a18667112a164c857823503c648ac40885150ada2d1c15686112462368a062c155092a03148ad82bf054e347c3048239040a34aa1d7c235249e0a9c2cd815507fa2d0a1aecb2f23462d2218dc49f07f2)) (q (ReplayFast.packedGroup 6 0x1c44342850c85ff0cec0c5c3211a7603bc70781eb1c160e6c6728e0303160c4c17f80ef1c1e023c3438ed3101d062e1908e0319ca34ec0778e0f06e238240c5867b067215a20c5c36900120c8469d80ef1c1e0db470683711c120b8c23c8dc508fa07ac7058e0307360194613842d085e182c6d2857d031642cc70b450d81a60232190c00901ce03a41e441eb885600260778e0f017a02e405d8e13073a002426c84d71bb23844076883719ca34ec701800b1c1607ac196831381de383c0698e150ad2174478b41eb8012002c70580b9017602f40778e0f1c2613646ec88371a76135c708837106423822005c0b9017602f40778e0f1c2613646ec88371a7603b467280371c06135c708800b1c1a0c4c1e2837103d6382470b82591d220ce43e84313817202ec05e80ef1c1e13646ec88371a7603b46728e0309ae384404786871da619ec2b4880f05ff0ce4704400b81de383c26c8dd9017202ec05e88371a7603b46728d17248a1a1a004ce130a1a382c0058d3b00123764076822909c63832114c0ed19ca0bfc0778e0f073a034c0f583cb0e221a1404741eb9c0601e403280ef1c1e0e7406980b906e216047048e0104a608a475e86c71e0642b40c781ea8453094c032822911c207240088ded10ca440c189818f032637140828da4801301e403280ef1c1e0e7406981890b3e154c00486910e1e15b41e58ce506e2382470185d1067a38522cfc2ff01de383c1ce8e0304a638042cf87131da616043e18e0c8b3f03bc70780d307960db4265456d80de06ac0778e0f1da605142ed813f1c2235ac07e880f0a87106470442ff9c2e380c03c806501de383c1ce80d301720964684870f0e7e2edc0c981eb9b8a36940828130801714347058e13001638340738ce501de383c70982ff03d6382217fc2ff0e221c043e541eb9c1a0b7c0748dd90312380c03280ef1c1e0e7406981eb1c02440c4ce41eb80ae383407380ef1c1e150c0f5856399ca336498c8dec8a870b7c0778e0f073a1f8a266c5811c2d002e0748dd90312380c03280ef1c1e0e74069800b2626342470a8e170b0238044ce85431da613322a1c0e91bb2039c67282db028a382419c8e10899b03bc707839d0611002e0748dd900ca03bc707839d0e261c3c76984cd0012002c184450d9c26150c2868e0d099b380c12c8253099a385a286c0ef1c1e0e7428687130e2219ec3428e0301de383c12b8e070ac634ec7bf8e09064615a41928ce48ad31f443e3456381ce03a46728dd9027e176c77f8d6a8a1b03bc70780d307960dac704850d1c05150e2698d3b01ce03a46728dd9028a176c26ec4331c21134e0778e0f1c260e74069807909ba3694030819309a513e61908e1089bb03bc7078e13073a034c26e8dd901da3394701805f09f22edc3d58dc48a1b4c4c1918e148a17050c6b544f9806e03bc70780d30cee1c3c03983cb0fa20dc41918e0889c7339401b80ef1a26383a26ece13031201e40778e0f073a034c26e84d38e7e4834387846b07960da41b684d289bb017c672832f1c2205047798d6a89a7112c70644cd8b023802265c5811c1903be07780f101720b0a1e4c42f0bb50b0e6ec8ce50bb604fc7568d6a85530b0c421426197be19120a3cb1b12fe0aa452d8ae1028e18045ac8fe505722e3c2cb88df052e046416b86b7035606e45bc8d9304c21fec8be8b688553296c57081471fca0adc15a88df1f11051e0a3897e836f164c11a924f0dce20bc32e8def1d15051e0a38ae114b606dc11682a7055205a47a242a9828e0b520dbc14715c2296c003814715c2296c46f81b71aa202f41e441b7829a08d415340078b26403c11a8607000d051e5c18ae105722e3c15a82ad171a296c54c88df0b2608d400386050c0e17e42ff850f0552051c265859b0b1225fc91690af02aa05445bc8865036e2da49408eed16b1132e57084ff05722e3c54c861b055a19343c9874320ca27b20adc15b0fcd12ae28b871f1ecd125e3a5827f0b450ac615881ec891309bc1058006880b110c22284051e7511ee29b826f209511e62408d4488ef0b741b78355241e0232239c6150d6a4602237c01b24e911868d98a5487ab43ec1ea8e4a8863232c0aa8d1e87df163c11a8edb1986373489a83af00aa075c1408e6d07d6340c1f7847a884f0ebc33a43e587ca10c2112c22513410a160ea8284857f0afc16a44218d161c5c3438ed3072e0f3428d85c90aed102e0bf817b01fe3e821ffd1a714390f8e2928f1c87bb04ec09e8cd486bf20fc30380f686b7117c34d42c3817602e416143178efa1dec3928e310a450c4e06b899c85ff0e641b5878a803f32dc6a582ff003e050465d42ff9a9632ac65642f38f5216d2175c87505d60bcc09b81431982085465f42f390f633a410a8cec85d7340409b8143198d0b3e1d985c6858b382c1d38e12857f3b1474542a1894e3a14740429589261f3a130c2610ec5098e2528e7084c33a0c74042378c1a48ca113c49306c2058a108c2ed08dd07fe26e879922b1029e0e880a6816f208c05b82ed06a645520f9c4a5088906ee04c80f2836b079c4c9411f8ab222d42ce8893113e1d043a182611c621d9c8ac85d30baa12ac445402388b6008c08f83032501019e2c8806706be0baa0d0cda31f8d0526438858b077202ba053d2470bc502761708f88804722cc05340178046) (ReplayFast.packedGroup 6 0x383c3b68e09001637640c08197033a066c0cc8dc51c26381c6d2807b026a35ac2588e0306d20dec06e82571c1a0b741d1868f06a9003e007808b01473ce4672408b811602fc007800b1bb2002405181c109de1264708849d0a15028e05f800b1bb2066c06c82d10385022e05f808b1c160e6c007800b1bb2039c26a80a90156028c05f80a9015602b4613800f01ea09147018cd91e1a158a06cc00f1e72002c6ec81991b4a02fc6728521026a35ac23281228153039c26a80bf0116382c1cd800f0016376461380f519ca037c06c80a38152028c1b480570796080470440d9984e003c05f80f519ca037c0458e0b0736019412280d90c8903d67ee8e530cd9039e0078f390016376400480bf038206646d2800f184e339409a8d6b0962394c75d40bf8116382c1cd8065001e002c6ec8c2702e605a40ba8d6b1b8a02fc67281350286369470880ef01ce382416d8175007210d4214853119b201541228f6c81df063c2178e1281cf339406f8c270c8a002478c8389209e03661218e0319b244c470040bf9e72003a045c00f1e72003c1e0800b1bb2309c672808b017e35ac2588ebb0b320364071c0531e0d036629091771d76014c0b984b11e923d2a05fcce5026a36940a184dc8117003c0058dd9184e022c6b5814309f1022e1c384b0801f002c6ec8009001e38241558ce50116023e70881431ad63d4c290408b9a7600240078e090556339401b8e0301b20ce4800856880df3aac31e882680833aac413401181b24ae4046400f801e339469d801106e21a1c04740119c0633941768ed30cf61f1c2b48cd9008235ac02c8011101e382c0378439086642f2037c32d0a4100466b580fd00221482020c1431c220046407832d1c15003e69d8371008601bc0278ded001e38542888e031be63dbc020868700220bda007c345066238448838e0a801700240058ce5001e36940998f111ad501be0048e54801f002c672800f1ad60504708833b1c1210bc7098341065e383c16280e309b2060c79c8d3a801f002c67280090ebd002e0d5806f028a176c7088433001e01bc0d581451c220f2409f8d6b0bb6039c04581a5017e384c0c480fd01b6106470482c51c1603f46138429086a002c69d80530811022e073806f0356051470883c9027e35ac2ed80fd011634ec22d91f8811737141628e0b1c26062406d803701fa01ec02f8009083238247c984770dee3b4c0458e0c81cf01bc0d587ab0bb5022e34286911efe09446af8e0e801f003c69d806f0356051470883c91c26062409f8d6b0bb603f406d8eff0f5610cc70582c50a86002e6e28e07006e01e4709805f08ee3e4c0058e0c801f01bc0d581451c220f247098189027e35ac2ed80fd01b6017c16181a5033e371421982c51c1601ec70380530102003c0ef803305b20c24769869104ae380a007ce0b1c023acc12e800f2205002e769825d0d22380413284cc801302e4004800b1a76039c161400b81f6384c0048dd901de03d4707400980121a1c05c80bb017a20dc69d80ed19ca00dc04580ef1c1e034c7bf8d17011a38247068369216900260048d6b017202ec05e88371a7603b467280fb1c263b4c09a81431b4a38442198e0b00161f0c0f54009811603ec70980090a1237140c7814b02ce07540f74167817202ec05e88371a7601e40768ce5006e380c0778e0f01f6384c1ce8cd90f8e147c33c825904a61a1470b8e011a2e132a0a5c0b9017602f441b8d3b01da33940778e0f00b2016c66c8e0902631f1c77e8f7e811711ac0778e0f01f6384c069814b1a7601e40988dd901da3394701805f006e06c426b800b1c22382c0c984331b4a08a49398dc502ce022c7038daf0d0508a601b86a70d12022a0b3c0ed19ca002414e8167026a35aa0c9c0fb0016382c70980ef1c1e135c7088193086636920d8c1311bb203b40a58d3b01f6384c0d880ad09a6138c70581eb845238320d8c0d301de383c07d8e13073a052c69d81311bb203b467284ad006e1cac0c5c685011504c60a58d3b01de383c07d8e1301eb0e7400480d3017206ac26c81311b4a060c70485db027603d20c1c37124223dfa0a5c0090172052c098c1070261052e07480e70bb503ee07d80ed1bb2052c705842b087a384409d8da48297052c70480e71a76010c0778e0f06e2203c37b868505fd03ee00480fb029638240778e0f19ca060c705880f0dee1a1405e80b90176176c41b8d3b06e2023a0c1c42b087a14820a5c14b1c2210bc6d2833b0012339409a8d6b020210620a5c44f029633940a28521028637647a98d6a8297113c00486030c12052c1928448829700243018609020e10f491240fb820e3eba07ac33b1c2100260048ce50316384429081431ad602e47564051984e1912004c0e71a7603bc70780511c120dc40048e0b031638440768dd909b6380c0698f7f0d161c5c1e885d106623852028c009064a382a004c0e71a7603b46ec818b1c2200240778e0f01a602d461381eb1c120144189836906da3834171847d24e211e42358dc5030606c40a580f501f6102421f8da48363136c35086ab03610c4e0778e0f073603b46ec818b1c223cb438987111da61a147bd82ff81ce143469d41eb81da37640738d3b01de383c069837100863444796418b81de383c06981eb1c160c8469d818b1c060bfc704837100860d1470a85d1079a))) (q (q (ReplayFast.packedGroup 6 0x1d9c3a0874d03ce18642ce86ad02ce227c86685d30baa1294155830709ae1364109840519a50d1e1a388b4870b26dc08c88b686ab07dc13f861d0a02079c83283478e821d2c36f86bf0dba0a3c111813522e10cde31d82cd0b6a44d480483259dc2007a17dc62305f50c86127804f0ead08b6191922482f3126c0de86a502f20d0c3d5801e83e73ab4179413b83ee18741e2822d074a17c43b4876f0dc61d4439e828f0a5a04ac09d830703e6138217dd20507f2487419182ea80cf0bec0334317a26a4022189c2f123fa104a0e3cf39067a071a17fccb3195e08641098d5c85ef150409e801485df114c59442eb87f21922056c0ad1b2d0b166ea8ccb02863552161cd331a6e0dac69a42ab8eb2118c15580ab0586435454642c394ee0bc428c874b0dba140408c82b5851217cc70242ab93f611c448d429f9a82039406b8ca8817b02f406185bf01190a7624d84b484c72bec4da85671dde1df43bd87430e4a38c42c98a9f1276419405784ff0bde148c5794245823223b2114c5c11aa1080615c8e7c835f23dc4f281af13e2011c4dd41af933e264c30681af081e274a0d7c1af04520444100899313ca26bc4e489e105e2114c20a87210dba35f48b84229845236d447b41af835e08a64dd82290c1a08044e989e10232114c3b0920913ca155c4f5850116ba27244c9923311ed05868998f8e82bf057c0b04243a4c23ed2116c5610b4d010e21d8f5c8023010c0084201937623dc24d8201045327c402389e4840348f44c9414f829e0d44262815501ea3542064c2350bfa433c06441c382e2330a0dbc2cd0df233346748141027632c477f8cbe836308d48e182b9198620bc0b882a6832f0bbc0db40df8e361c9406f402387f2008a028cacf0362065c56a8e9700a106c60e19239015606c456a8acf023226a40f382890db248243a3914483d7159c0f3851920e60a220e1d2070385077e6c186371b21070e56a81b19546011c5674051838606c45698a6915a2187428089a903ee119c91c81e703be227c49687c502562b5c24f83f30c3e106c028844883bf48e4832828f0dbe1d020e1c5750da506c65688ad30ab22b3a0cfcd210e861d9c3a08e310b3a40ec3289159115a17520cbc0471545064e836848f1ded063e06a9001199d062e08c8a3e8303229c001895a82fb0aec1ec41739f2a1fb20b3c6a50d360f04131415b8c3e406a089c26f2141024e08980928297466452b413388c237ea08bc6450bfa0a8a049c59509260d8429f8549086e11047d6858902b6056430285af05c20f5c242809307a9044e1b08595092619142ca811307c243ea089c3e1022504565c985b3175d044e2fd90771fea044c14f84930b2a0e2c0748b608227415c25c40fb863a18a478a845b113903e6263910c81eb08b415a82a681df0fd418b40e783ee0022071c4530bd5037e1fa879481b3046448e8423150102fe04d824a8157273451b80bf14fe2bd406f8b471b362d142ae81e70156165c06c8575253237c2055c9cd14fe037c5a38b450a0202fc57a8b490156419430f8741157a1d3415c907503c1037e90480be81b32d1c05f80d905aa0ab453f861d1b3609fc14686730f362af415c8b4d2076481c5a440d9817e118c5a280bf139a29fc6cd913300120b3479b8b470a0244d479d900905d615d45a480ab20ca39f43a0859b022902fe5a28b4b008e2bd2057c495082d02b66688ccc81572d345a489cd03ce2d1c44f8d9b14fd02a60558a230152288450e83ff03da0a6c6fd88031436201422b8e8f023218cc8708df9022e044c3be85050a060cfc9378df7078a197a055ca2307fe07b422f80ab053637e422a8a168157288c5108a1d07fe116474740a98236288a051cf9b1329023e6648dc10426370a046c4cf1ec101be1de83b3068d0146191876080973f4c79986c8808b1bb41ab401187360dc4008400f80fe0e641b58e5080170efc0684009801637640228ce5011e012c69d804519ca00dc0078e0f00163764004833f064e0ccc70a81f100a217241ed806f015e380c3348e070117095c748406f9c12382c70a804b1a760114672803701aa385c972818b0ded01460078e0f066638241938e0b05b60cfc70a800b1bb213cc0258d3b008a339402885691c0501460258d3b008a339401b80d5001e383c00486770cf21bd434288dd011a385c1b483b307e101160078e0f0682003c707800b1bb201442768e131c220cdc70483430656385470588190dee1bc477c8f371ad601146f64051801637640288ef91ad50146708800f1c1e0cdc704800b1bb2002408881371b4a066472d908908460144250806f1c1a021c6af83431a0a3aa2037ce11009634ec1b7882d0c762caa028c1110016376470881371b4a396c02587ab02f9012e0078e0f00960e140058dd9011605d4028404b801e383c0058dd9011605cc6b5804b19ca050c70883271c160ccc70482db067e385409a8da5085e0b140b48dc501de066401c807b01f20204701866901ba3b044268df504a2329428e404b8146002c6ec808b02d205cc6b58175001e383c004833700960d041a184231c22385409b8da51fd2380c67183f100de0ecc2e68e168147002c6ec808b02e635ac0078e0f09e638440a180a28117003c707800b1bb2002479c8ce5011607042798e110a42050c0718d6a81173ce4672805f001e) (ReplayFast.packedGroup 6 0x188c09b893102763ce419e834306623cdc72b84050892006c0ce8401040e03e425d81c7250e350c0748123015a07dc4fb413b800e013c47f8007009e00fc0918137126204ec899815d1ae6353c09e8cb082bb07dc48a413b85fe082c103820902c23d3400d8ea4826f3cec74d80f481f34a3476c820905fd03a631184050c1a2fd42c984e7026e13c494684a301d20d241808757049d03d60169135040e0bfa027c63b000e00fc9038167009e0b340cb404f8246059c02787610662481c0cb813b02460bfc89a8324809f03e490386230c1a057407a8197056e013c857417992ba25d448f827f020625442cc83210f9d059e09d81230ec207b417f8f39067a0d0c198815f800205060f6911502cd03e609d87610c46183415c91c3080603e473e81ed02be050459f404fa26a3b8491284450c12100439d8e6d223e3a7c0f78241009e0d241d884e51d4d05763d5815c82cf359c6b28d61220e358a0aec6c1088905063048283244a0cc417f413b841639042f2403f8ec2155c9038007022200fc20f813a807f1d842ab9207000e00fc09dccf50276091c1aa895a807f188c3b08323066a0cf4003920702ba044430683f91f2e482c8b586430fee211401f85b502821cbc95e414182820ed201fc0070b6a04440a18cdd19c2337c3e186f70d0a00fc65181410e5e0b120aec1110aae078c899913502ba0fe4116841e82bb044467a813b048e256c0fb8811113e1d2c46286bf1e26088c0a1887a8277046448c41378c4618347278404825b0bac091410383ce0bc414486d90db61d1c2554007a40e482400340d98a0e14d42258584800f001c3ac86230c72155c17d80d90206294409690cb16dd04b6311863905f61d642ab80d902062d3c5998119078a114c0968b6323ca0a8438d89b7170904b63ac86230c72155c17d80d9020604b452881e3119e0792096c6230c720bec0818b4f16660464548827f05121b6c38f873d025a2dbc229906306ea2d8c84d8ad8825b188c31c82fb0c1a126c0de869b0d4a05e47ed82b1097e0d0c0f941038c4618e417d855703ce040c5418a7b02320bc418985f303d5040e0f386230c720bec2ab8103165204b41c691710ece1b643a3851509fe04dc8658a3a826f02ac1d28a3b0b364034560412d9652079c31c85570c1a04440bc80ab158204b428c851505da13fc51d90af046a2fd42c980f7075e3e9c24a853c825b1d0c3b38a3b074a42bc11a85930b3644d405f88708207046413f81eb05e2040c8658a2c820707ac1788b2d05de424a06cca9717022d5c0f38119092e2cea003d2070c76001c3b085570c6a0bec06c89ff147a294c0fb81190a0206d48b881030da903663b0863b000e0bec31a85570c1a036451c89fd03ee04b436a86db0e3e1d6451581370bde040a09bc9fd0c3a04648d2813708a6295c8438a48825b18ec17d89fd0c3a28e408c86350aae45c409685ef0eb228ac09b814b210e15e45248a4308a60e1209bc59d02ce2924229815d074904b631d82fb147204644fe917103ee09fc30e86350aae040c39a8137051a0a3c156812b025a0fcc794859b0b3a39f40a541378c3a1b8437287730ea60fd49008a430b3a15e40a5412d8c760bec51c86350c1a11242238329094a1a94524885108a60dd4515410384fe187436f874d23260a3c29583f3025615fa06cc50103ce41941aa874b13f21b7408c82b510a227da038c56106a901be0378660805f0ab469340078a36001c79c8161240e188c3b082fb0aae0cf41a183310dfe1a94017807101b214040f3906506aa1d243a182ab0e3e1d9c08183a514e629948f2887914e9040e2ce820081b30cf479c80d915023d8c0fb8d711c3a04dc0a08da71d36377a06cc10303ee29e454580d908a60f140ef4103823202b66b880011ade32846b640719f42040c324402f80e22d445498b7103ee114c70c8e1d1a7a328470d4007a40e18343b0855705f600bc003923300e301c40f38a850c3a09fc0fb834680e3079c280807114fa046445a9073056901c60fb827f0c3a079c2808119071a45c487386bb0dc21d3c36c805f00e20884147828d03c214ac3a38257025a0ea415988911d7d001e28d8b51152604640fb80070c760b3437c81b7066e05146ab8eff0159001e28d813b247a001c56d413b91a607fa017c63b0ec20bec31a8557240e00bc1aa813b045207dc13f861d0c760ab4166828d0dc21c6c91e90cb092a08dc5b38b7523ca2d5211bc5931e1602f415c8cb5012a49943ab9135201236ea114c237027608a211bd1d320cd08a628d923d03fe001c56f41ffa5163f348ff82288277349c15682370b3a18741c3889b164e2afc0a78167168202ac7b184a7027607fa1c3cd27055a08dc323851b023248f486584950712114c0038ac9070e2aca1c4c051000f330c003817101e90e1e1e282a0805f00bc5408119070e2a542ce8a950c1a0e249198a788713186408c883d02ce2a2c22983c50ca60a841568a89029e29aa1c3d087046e2a2c53c857908a62a246d489b6805f432c1c381e70a0241943a586dd0e861d9c3a0874d055608041d2802f0bda0a2408c823714e5080628090650e921c7c2cd82010232114c20885f321250806543820114cd00be280860d0a4e14a41d285d3060e07d41e0802f06920e24919845314e50e262da923325c10e1e28090650e86)) (q (ReplayFast.packedGroup 6 0x101c0aa8829046a42bc41f877900aa217201fc155092a01dc03d807f00f201f4322917d0bfa2fc45fb8bb9076e00fc2c080eb0bc503be82b808e8187011c00180c3004e44dc76882ed213e287a061c0ef0186011c07d8b1315fe144c2ad8565163a19f459040fb808e03ec0558a1704c6011c07d86130cfa2be4280855b008e005c79f89b281f7184c077804705e2427c07d80ff08a23a343be86710e861c6c143827881ff2c3433e8b0e81f7159477786670ef903be02380c3002e000c5788aeb142a009c57384511d1a2a742c980af15d2129c07786072235030e00b80470c56030c07f802701f63dd484f8b0c81f7011c07d80ff004e18ac0618107008e005c080811d0a26156c2b28b18823b011c54f8cf715f1041e023801714da03ec07f80270c56011c061801702022cd400186170c5e1df438d8ae7153a2bb48ef8ae90c962c92080c5ab0f1a1fd42468d191e461fe415440ff808e005c50a862b008e030c07f8017000628a4525909f05da0bc489b80aa81f7011c2c98a1b002e18ac02380c30b2603ec07fca1f0006011c2ad909f0a260bb489b8a1681f7011c50a40c388ea19f42c980a881832f6c5ea85cf17c1023e04280870182030c964404f82ce07ba014cd990491009e307812f060600a478a80fb005a009c0838d68805304bc181816b023a013c023847100521fbc090810101fe20fc49a4029805211c40b5811d009e011c097830305fa12440a9814f0066023c49a415382d60474027804708e242bc49a414f805a04bc18181ee805311c409783030052009c0a7404f8b263eec22d81610922120c0a98703009e040441f892e82c304bc0b5830305fa3e5c4bc81610e71057e784824e823b348c0b5812f05da05bc097816b02ea127c8e7830305fa3e5c08e885d0ed6057a0bac947000625020b7caa9154a427c553416b88b60004694412fa26e3b5c22d838f025e01647cb825f02c104be8e08643226e3e5c76b845b049e3f7424e84b101723ab4097816b00020a5c097416b9a520a620b3c03102bf164c287815e82c3164c0f781d702bf08cc09d415d8b2e0afa0a7c1210fde190c0f7824c8283021c173413b8b0e23342c54137807614c2003c7d707ba001a05ac0b9017602d405ecde11f21023605e86271a9a02342e084d0825b06cc16a411f81d2047c00d8d151ca9047e0748eb905a103e65eb864481eb05d416b400b833a002a074c001052d02b60e88cf8811f07540e9917b1cd9013e39d8db922e6107201fc8cb0549007e8158248802b048c79c8ef90815001e66381451b3900060008015000e007c87288e711da23cc13f920911ea187428088e5052a16648b688ef11e20fd42fa91e4803f3e5c0914007803e1dc400388e8803f007c90381af009e188c31c801f007e482422988ed0c1a188c90381af015a0fe420f8323066a489489a808f1ac902b6122814307f2107c47988eb11ea0bb419e8323066a0f14422816b19ce149467d403fa412007c01f9207035e013e1e288ea807f188c31c801f007e013c26a920706520cd4754841f041209146b98d8b11ea14946ca88e911ca100c167404f865204b201fc6230c1a00fc1fc88451c3a481c0d788f5009e1dc46ff808fa22a42bc474404f883e0bb41918e2f11e614940b5403f824609146c8401f803e23c47bc88ec803f188c4788e7b11d618ec31186390aae06bc90488e70f421e9c3d288f311ea007c178819f11f5007e7d884fb057a05f200ac001002a1d64903801f0232188c31c85570c1a00fc4e1898d17ea12544ec83f500a242bc0f1831313bd00fe0d7869b0d4a421c86584a50782263c4cb927f0b95007e00f80ab2196262a00fc62305f618e200ac0010eb2481c0d786230c720bec904801f08a6274400a89ce803f481c3118639035e0bec904801f078a26fc4cc89c5138e14043ec8989007e269200fd2070c4618e40d792090aae007c08c804f13c6271c5ae85ef062626446be89ac809f188c31c8557009e26643ec89c513122694280803f807e27048f283f523261c62027c1191eee1fac4d5898f007e276c8f282a10e3626dc4f4403f892a053c1a884c50861007e90386230c720bec90489cf13a206bc3118015934e262c3ef87db215e48f40f181b1023e275a003d0af11c9000686a80070c461d8401f80011f2e007c175846f0ee20cc410380150962013a00ac63b0c461d8400083f9000e00fc00f82eb064646ec05686431f2e0e3c12f831906ce11bc103832906621dc43068015059a3d4c2da824f1b12393c06982f7011e079c515408f811e03a465e8cdf19c2335c3ba8cda81d304f46cf82131b4102b63d5816f1b11013e0298b3705e500560008f970ec2188c003803f003e0bac191838f04be0c641b3846f040e0ca41988771009e02b400a80e9028a374c6e88371058503a66ff8d491bf902b600380011f2e1d842ab9207122e253c4a8835512a5013e0278015041e02b40a28ddb1a620dbc6ee40ad9c32352470e404f83ce253a00fc3f90ec2188c20f8323067a03d49124001807e1d84003812300023ce419e83430662057c3b0800106620d0c19e8f39009e001c091803f01590006000803f000e048c07482d501ea3b82000c0e9000e048c00f804f000e048c01f87611e720cf41a1833100020504056c161015a05740bc40e9809e001c091803f0ec2) (ReplayFast.packedGroup 6 0x3740db4217842e08545d042298a3607a2113c63f0447074481582219b9a07b207cc60d052e03e2108c60f05c60de418240f981f2316c02e860f0c7e07b41d781ef060a0e0c0af40f98bf217dc306905503da31145d1803d0422319c2bb8329067e146c62e8c6301f200242aa82130b4a3c7433b83a11d6e317c3588581187903e6320863f1fe2050c07c4211988a087c0d785cd18d20f9c30681e90c1e08441ef822113ce275417889ca844318340f485fd0c1e01b415789a2842317f4306860f137a01b406182af1355082601e803b1825080614b8d5883ff18340fbc297182107ce2a881e883d717f43068c65246a07720f2c6fd02f90786121801282732e4c09c8bce83bf17e42ab91e083bb2aa40618aa483af190495492ac835b18340f44193810a021c2c54173852603ea0a8c60d052d01de22984a700ed05361fa84a704223bea06bc0d704ed01b603681d6826702140438fac81570a0468e406d80da04cc040808d0c5602a2040ccc30102025404d80ab02a205340b941338266030c0468aa480db023431385ab06fa195c0c98ef104d23e443fa83e100d9064e097808d0266030c50e412f815e04ba099c1d7035a04cc0ee849b17ea0234261862b05320b22099c193011a28640eb81dd03ae077c3be871b02660fd422a91a483bf12f4319862f089e210414e41dd83e2329a0ebc003011a2502099c08d142d03160f68132811b02340eb862b03ba12847979059052e03120eec275011b075c31681b920be0232087d135002500ce087803283af011c49782b90b4104a611e802d044d02de2ee812880e326f40a381f714e1005e57b807115fa077457f81d715f2141c0018017142e2a7c05780b683af075c57d856514de185c31787830ea61d144da41dd80e22bf457b8003018621ac653407188c601c486a8af880e32bdc53781d715f601c44da41d7936a2bdc0f381d715f207742ae89b483bb29bc0eb8af90a0214543a086df0e9a285c4da861d1cfe480415683f7153d075e54f8359142d012e15d85b71f9900fe01f804a83ab00fc6864075807e01d2085c03f0215071e01f930e836f00fc42641b1807e43aa0cfc03f207d05f601f8696816700fc0594171807e1a420b7c03f1d4503ee07d8c6282070bc40f381030be217cc28b916708250586899801e81cf4a6c0a340e38292038c073815b16d603fc583415b8292038c0738b7f1612054e7d280b508fd039e0a980e7008e2594412862b052e1b3a0a9c0e7159622e403d8a4481cf2a840a980e7002e2d92073c62b167a077400b829301cd054e0a98a1881cf2a245b180e713b5054e3fc8b0681c705240a980e302b62c0c55090af03c63b9c0fc8b0482b7056c0238ac882b7172415c91d300f5038e0a9814901c6056c45f85c9159a01ee15c807b03f2065a0adc14901c62c220a9ca190292038c52380471485038e0a980e308d200040ad40e381c603fc58040e38c1a118c3b080010aae2bcc58180e3127a2144574415388ce0004306893d081e28620a4c15316da05240a9846316d9054e5b38047161505260008b0a8253160417c40fb8b662f5a06fc2d51ed103260cc8d468087010472f80430ab2051a05bc427215d01fe1d88fc480fb2f745c9813d179901ee15c8cc3046a450c9278095054e068c7ca4079846a36aa03bc0df016e1cdc80f403f819201dc023807b007e01e403b807f11ae3bbc2ab807d0462257c3f4407f80f60324710885680fb2cf42a7407b80f601dc07d80c880f701dc064807900fa011c03d407d80ee185411886130c2e03244248699106100fe0648077007e185c30988491f9e20c201fc077007e0324023807900f741ac3f4403f80ee032402388d1007e032203cc0c900f2052403d803f807e011c03b403f90ae1efc094803e80f71df4392807700f601fc0a9804700fa22ba0a9c58f1f7601dc02387be829301dc07dc04711a101e60648077008e03ec03c913f10ae041e15c8cc3046a0d8c1538171022d01e63be80fb00ee011c3bd8e310e1201fc03c883b11ae185c42b82350f7e05241568cc3020e02844618fff11190526326903b0b364a7411840fb80ee011c40d40c9900a21cc03b88330c2e032443e807b00fe000c2b2862f0efa1c9442580af10da3fec0138868819303ec40280c9035a2212064c64701f61ed424d8bf50192212a07dc077018621ca03bc07701f61ed2097c79d0ff101de07d888101f604bc03b8804823b0dec42d40779096330c03b884a80fb3fec44c407780fa047404a809b00ee02ae41f823505060a9c160817280fb028403e85970c02354c442886710e601ec03f8079029222ac0558ffb05e21e7a0a4c86d00f601fc03c90230e521c341bb82f110d101f6050816f10fa01f4437807f00f2054c383816080fb047404a809b10de01dc03d807d107e164c1af82350c0e0a0c3d888711b8e0a9c0a487fb1b7e13646e44179835232e20b7c0af109505867ff886682a721b4391807b00fe408c555411d82e248f207dc0fb023a053e2348000825f04a4410411d8f9203ec03b811d105248bc2fc88610243340c2c9823506b9047607d88611052041e91785fd201d03ee08380fb01fe22f4094811d114a3eec3e4411d80fe01ec7fd87270e3a4792083c0fb119222ac000844f08ba02ac08c902881f703ec07fc463000103ee3e4807710c2)))) (q (q (q (ReplayFast.packedGroup 6 0x214051cd1b109e05fa029c5570bf217dc1378052808b01140038ba101f22e6c10d8021063e06340f885570c82028c075834f07e2034426a8835173213dc29981a91749028e18f8ba901f22e6c5d080070c1a2e447a186871da608a48bf40858c7e01be127860d00cf1ce44884045863e2ea416f83a101f22e6c5d0836907062e447b780450d05008607c863f064e00cc00f8327006640ac033859b089e008400386410c7e01bc0428e3500ea0ab408b408594ae15945304075940a011c507406f8c1a028c003402180ce0ecc0108327000e07c407c85f70c1a183c036865b0d2a02a42308cb5181e2e6c60a8bf9181a3074069825300be087c0c483a702dd019e19380070aae016e2fc85f700a718340294021864e001c2ab85f90bee183401080538a9607a2010c327006609bc010404d835a001a019c0070aae17e42fb860d03e500862178007004213a41d88333064e07c42ab85f90bee17f4307863f0bf6204c029928b246a068c7db8f8500ce01343d8858b03b21c2c7ea809f024600ca026c2d501f2183431f804c80a7183416a800703e203e431f80d101d6013612780a8804307c4306860f0ff61a5421780eb009a060409181391799001e07c8021000e0c9c199833f009231ec5d98c55183e321c0ea86770dea44bc7c9851b074e0ea464e8f81193d001e2fc863f00ea03e430680071932306c19482370aed001e037802101f2014c02d8007066a012404281050336064c33b81e1181e169460541e183aa3094107826883271bd475b819303fe0864959825b1845064e6078c0b181a084c358410583c219dc37a8eb7032604140ffcc4b184a312416d820f0465041610c92b3020a44bc615408581f20084037805300b6001c19a8049010a076475c41e1828a2ff40ea8bf8833703c4423408584da0cd431f8249010a19dc0ff81450c82183431f81d517fa066c41b846103c202a20eac2190de5021619a86f50326021461f912f1881064e60a912f1825021637a8085189644bc6244085843203741298f0d00e5001e62a8c1f0432037401d800680b7014c037802101f20ca418f8c55183e012410c80dd000f01cc33b86791d6e1a149598c3704c609b460f8c55000e03ac7a18bc8800f02147d98847000d014e07c805b063e01240378329183e315410c80dd00e619fc36886790d0a146c01086410c7e16cc13081d500a6064a0eacc1f18aa183431f824f179202a4230827506d23dba0c9cc5501ba08640c98c3704aa09da0c9c5fb19d600b485e405b80de03e4320863f0326315460f834d190e086406e803b0b6614bc1308c8f00b608420c9c51b041106362fc863f00eb0eb41d9858480df00843068bb30aee17ec08a8eff0d250086010806f067e2eca037c02100de146c2fc85f700ea0c9c199833f0aa2321c8cf8c7b18aa09bc16d821901ba3f0c33b867f0dea1b44188917f074e323c64e8087102608f4604410598964acc6164075804203e419f8c1e804303e40ff819300de146c2fb85fb00422e845d98ba517520cd40328ba705b604141068075173904160108bb3066a2e9c037819317522e8428d8105173a1a74959410597520cd45d382db00ca2e9428d85f70bf601d629b8659176a0ea41888ed308862e842fd810500ea2e6408a8f530d2504161d886410c1e18fc0c38191031a2e645ca8b9701e23934276810509020fc408a92df072500860c9806f0a3600ec0108c4b190e31b410c80dd04ae01cc33b867f1d6e1b449598c2d0a6e322412d824118823214042826710263b2c6024021807601bc0c9851b0bf217dc010833518aa31cc2a8919f0432037412b822d04de01cc0ea80f10cee327437a820522fe323a010c03b00de064c11b851b069a0084624821901ba01cc33b86f51d6e4acc6158537260e31f20eac19504bd008628d82db0486311c13c820f184a14dc62b814517fa075406a80210489075613281d50322050c5f38bd501fa3cf213cc03b0a3609a433b86f51d6e0c4411983a9184a14dc62b426980e6051406a8bfd028600845ea424385b600ec28d821901ba01cc33b86f5061908de28d8c99175e314464183350076086406e8c7700e60b6c33b86f51d6e0c441d48c9b0a6e30cc119c1cb2175064e18e806f81f208cc1048bb3183e00ec639806f09e608dc604406f832603e42fb865b0412327463981951766307c01d8c550432095c06e825f190e0c7c121806f04c7096c621425f874e06da126c0dd01aa12c4122c5b317a908ce2fb81930cb603e41198ea9059e18342bb82439766315460f8c73193a327c06e82190076095c120c195075606da119c5f90bee064c32d83d30c7e19943d8836901f208245d98c55183e2f24118c21905a63dba06ac0dd01aa2efa0c9c5f90c7e064c1d880f9046201241048c7b1766315460f80dd043208cc07884ed07e20da403986790d0a1bc47b78bc90f62323c16e82f504820c9c7a78c868483190431f8c99081a00841304233841231545d980f9183e086406e8c73046201241198c08847b31547658c72846f315410c80dd046701cc33f86d11d9508263068576809308245d38049173508c618f833501f22ecc62a8c1f18e6321c06e8219007608b440984ed1d5201cc1b483830cf22f243428f6e845b2ecc01d8c550432095c6048187045a0e84647837f1cc22f22116cbb318aa) (ReplayFast.packedGroup 6 0x110c0a88c4501f64abc07e9009007a0754608401f8c1a0a5c632401189ae0e7479080078022001c00f851b00ce014c0108ba1187630948d486b11d6e19dc3078fc300e6303c01a8039226a04945ea402180a6019c00f851b0022001c31f802103da37340e480852352028c61882550fc21acc3668276814746a431f81ed1b9a072400d9135035e146c320860f0ba2028c0398039024a2f4c13080c10b1a14d45ec40a38cee19fc75b86d10fc209dc1298c22810b019c31f802103da37340e4824b00a606bc00f851b0022001c5d68b9d0ba2173c3f08bb3176a1ae429a86fd0145014e033801f0022001c02680531c46146c306860f00be46a410f8213186230dc0048c23062e0a6c5e98143027e04d46198bfb17ca0ce419682cd085e30ac6168c29186a0e6c1cb81951c89019e00880070c1a019c0e98f0503de017402c8085015a313c5d08c25177e31245ea91a9042e3dfc1b88c550842312c0a1832d18a102b6042806703a607bc02c805d1e0a007c00880070c1a0a7c056821f042630c45de8c2b17a630dc7bf83710d16108438b8c2d02861e4429a832d193502b600380671e0a0a7c04281d303de017400f80110c1a2eb45ce8b91174e085c7bf837117661a2c210871717521e4429a8bb4810b019c782800703a607bc02e8059006a007c008860d035e021414f80ad175a2e445d385d10b9e3dfc1b88bb3176a108429a8ba8815b02b40c78bc6815b146c2e885cf015a31ec6158c7d0b1a14d463a40ad8a36042433b86790dea1a141cb8f7f17922f2c29a8bc2810b313c5d08bbf02623122033c01f0022008403381df18a9019e0108c0f002230940e58ba10076001c8d48c4f009a007c28d8fc30cee3adc0fd92b50a6a40446254021802201340d7801f0a36001c31f8067010a2eb45ce85d10b9e4acc5d98bb50d72008429a86fd049e028e5d4917f072e4b8a042c01f002201340d780670a36001c31f91a9010a30c42e885cf186e30e40108535049e30b47e186770dea0c2c1cb8c2f06fe30aa042c01f002201340d780670076146c43b92b280cf146c00880071736302c60c858d0ba2173c60a8c1f0a6a3082026c04d00ce2e6c1098c0a80cf0864696404d9742303c1078c248043007c28d860d0042155c0088007035e01345d08c0f184a46a40fe8fc308c2185c33b86a91d6e4302026c5570a36173c0268b9b181630842c6853518290136072860d0c1e1184036814b058e1dfc12b839d032a06c45ce803b038d00860088007175a30c46278c192352084c0e692b2803f0044003860d0aee07a45d98c55192a30dc8d48255042606bc2e78c9f003e16046478021183e3c347e140219e0a2f243e38efd1a2d007e30681e90aee315410991a91886073c3618c548023001c306863f03ea00442bb81e904162ecc62a8c95003e307c124821908c2264c4c8898f0b9e11ca00fc63f03a20882008c0530042001c026801103da007c5d98bad173614dc5da85cf036a294a00fc021009a00440298007003e07b428d80670a6e32546438c1f043200ec808406783da146c03380850b9e308410c803b20223222042c60d035e08640fb4067992e320460c8259043200ec0ea86770cfe1bd4368917f01ae322c1bf8bc6803f013400881ed00a6001c1a5853700de012400391a90a36007c6448c7d18420e5c79581d4803f09642e781af0432305400f8c12809b014c01080070a76151c5d98c95193e173c0d78219044e307a008c0530042146c00385f90c7e00445d98537176a019c0ed804d049d019e5d685cf04b22ea40728ba7003f0e5c13d86fa8023014c01080070022320464385371912173c0d78219044e3052008c0530042146c003863f002214dc64a834b03b6093c60f837f007607540338c8e8023014c28d8007003e01bc0088c7d007a0e5c37b86fd0d0a1a047bf81d5179602b4610401180a6173c0d7821902a2304462d80ad00222f02037c60d052e318200fc63f03b6007a033cf2b0615014e0a88c44809b0dfc2c24033832205c2010c151188a155c28d8007004200cc2e685d1192e151c640834b03b6087c8d4860d0c7e306401d8feb19160dfc127811b08c100ce010821f035d00860038bad0ba218fc0d7821b04462e6a003c033000e00842ab834d063a0132022c5f90c1e18fc036848925ad00ce010800701f20c7c0198053008a01bc0338c8c80df18fc1bf8379010a01ba033c021008a2ebc62880f9183600ec18f8c83000e1d9428d804c808b0c7c0228067014603ac06880db049a2ff2075c0f9000e0c7c010860f01463d040338045020a00ec07592d30c1e48fa082c31f0c1e30545e880eb8c1a08a43b240d181f2001c3068c4b181e087401d82291fd5028e033804501f2001c18f8369070603540518c4b181e087401d852e8147035410f80a3182a2eec01b852e814700ec0ea86770cf21bb43428f6f17860e8416f835680cf011407c806706d20de41c18c17189a08c45e24067808a03e4003831f0066014c01081f10aae183c03380eb069e0dfc02b8c7f182e3134182803b03aa0b6433b86f511ba32441d983f1106a05146034067808a03e4003831f0066014c306863f049e019c06a8085182e31345e2821b1f863bf47a140858c82183c17182111e36028a022c0f9000e0c7c01980530c82183c0228bab05c60dfc1bc82111e36)) (q (ReplayFast.packedGroup 6 0x178c002826b077e018c8d483390c8217e42fd8037106e015c27e81bf0376025c0498128806f0084026807d0a5e00dc01d8bba80fb008402680070b9231346178c1700cf095401d8e9080af001c19a8f910022068c029863f0bc6001419c8021009a018c320860f00ae1cb418284fd05b2392c2358067191604dc60b406787423c943e140638022068c041800f000e17242fc860f0c7e2ea45d583a105be161417080d307da373c5d692dd06d20db41b58b91174e015c19c8305022a05b4093405f875e3c141c892e080a717e431f858a807f0914628403d87520f8a015c00f19063bfc9674021800e17e431f80210b62082c0154021800e00841f483ed00220ec400786410bee18fc2fd803d0892069c65c826f0bc215c4103802d244900f6003802107d20fb400883b1094a190431f833f0bc209bc0458cb9033a0b5406f81ea807318340ee4021800e18fc6e785711d9d003e00884a5000e1834307863f007200f42ab85710652178c2cd800f08f6082c5cd824908c201b4033400f8072017c00782d52499003e01c803d065a2ebc1948bad00be2e6426d864109fa2e845ce825500c60084003863f0bc6014c5d380110bfa195413881a9007e44b45ca8e73030a003c5d590a900cb160488f405f80be00e492682cd1745017e01c860d1fca493201ec03900220eec00386410c1a183c31f85e70bc22ecc7ad83ed064e00fc0458baf172a2e9401e8b9d042e0a2c4cd4053800e0c7c1918dce807300fc02f8327063e0ca40328053007e017c193831f0652019401c813d17cd00f6003863f010900e601e864100220eec003805f07da0fa431f83290bc2022c06e803900fa01ca045c65504e205e201cc21f007101f633f805f065201f4003863f0652021697685e080fb1b44003863f0bc20fb400885c9010a30dc61481f11fa601f45fd40858da2037400385c904aa09f203ec19d05c10196003863f0bc20fb400885c918ee314464c8fe301ba07c410f867f0ff61b443c08c6e80bf001c2e48dcf065a0c8c02f8c77192600f40328c1b04e60c3c0428c8c80cb31440038dcf0ae2172431f80a71daa30ca02fc05f0b66001c6e78323065a18fc2f1803f0022183c03281ed226a01f4895808b00b21092045c087062a028404a853d09920b82032c05f00ca0216003863f0bc6166c6e785570022129430685ab0b02092423080678efe052a032c03f027a2f8a02fc0071b9e0c8c196803f00ca16cc8d4860f00be1c4c33d806700e601f418b804c80cb001c6e785710c7e17e467e405f800e46a42e4806700ca017c00385c9189e38cc6264065800e17240324067807a014a00fc0070b92007c032cc491daa30aa00fd1a9000e172400f805f9daa30bc7198c3080a704f45f5403f887a004201cc213043230dc9508c1e8023014c00880070b9218fc1f6803f067e0c9c19985e10072314c63c8c9d01ba3f8c10f867f0da2440462980650f0231c201cc63f067e1784199832707c20fa41f685c9220201940338c491896311c16d83a7032a0c2437b8ed30d4600e406d80d517fa3964258816917aa3d445f94039832a017c12e8039205630ea033c05f01ba019c1d3808518f631cc7c9819504ae0792042c3a7043e02146358f931e563f8a042c3a701ba065412b810a80cf31d4643806718d900fe2fb85fb007e110a037c5f70bf6111a01fc5f70bf6111c003863f00220ca42f0831f07da014c2e48065007e314c63c8c9d18e2019e06e821f04ae11b2032d0511ea900fe00385c90022014c1f683e90c7e0ca42f08065063e0f6c2fb865b007e31ac6238c0118e6037410f8fe3033239640f8867f038a3544368825104f900fe00385c90022014c01f83ed07d218fc19485e100ca01bc01e806718a2326410f808a80cf001c31f8011065217841f483ed007e17f4306860f010a019c604408580a6001c31f8011065217841f083e907da00fc2fe860d0c1e02140338bfc810b00f40ca85c901ba087c12b8fe3036e19fc3aa85a90c1a183c1128e5f095239742b7406f863e17f4306860f18ee300c033c1990192071485583e480cb0ca418f8065028a31da032c14518a2326410f81f11fc63d5433f914918dd00fe0298011000e0194632806717fe00fc0a28c62807f0fb4622805f0b9218fc19f83270bc2319c62e81f1043e0e9c7aa803f18b1019e003801100ca019c0cc80f107d20712033c3e905ae03c416881a50c8217dc307863f0bf6070483f83e70bc20cfc194844280cb17dc2fd8065088d014e2fb85fb00a6111c029806580220c9c880405397622e8400880070c7e014c5d78433175201941d383ed067e0ccc2f08bb3174e07c47c98f550dfa2e9412b819502fa03845cc819905c1014e003860d0c1e18fc2d98b9301fa47e4804824f07d233ba008ce230022001c31f85e31b9e01bc3068053065a175a029c5f70bf6110c19c815118ba316c62282db007a14c410c8213182211ec0044039832a067c0b882571849007e00385c9189e2e841878c4c8023113c2fb85fb002204ac2234011803e0044010d1a901ca2e8200fc00717da007c2d98bda803f03f4307923f0c821834307863f201247e46308c192426093c14d801308c10046307801117622e541ce84d70b662e4c07e923f23f22e9c0c18b908023007c00887130cf6113c0038dcf0aae17dc30785fb088e) (ReplayFast.packedGroup 6 0x14c52a804916e600045c58027009a016a02fc03f0151012658b8a550092017c46a807a80bf295402482b90a8a0d8a02ec97914aa02bc56e405b92f229548578593015e08d402bc0bf009d014e00f8a54809b2d4c03b89788097165c0204049954a023456e4005800a0ba2014c005005101160028bf4808700147354041800a36b201fc0051bc500f60029232807700149164039800a33fa01bc0051c8500d60028e98806700147314031800a182a016c00510a100ae00286448033124c0004011800a46b47b6400b855a002a000c01908c60004008802b005a02846618aa0805b00642318001240e2c1c581802d16022ba41e280e30056009c00b82f10ca22c142b985071c4a47842de913b215e2a82016c011003e00ae00c84630002286200fc005245d00660158005003e006400887f3018500660158019000a007c2c98011245a030a00cc019015100ae5818019803e011c5218ac9116200442c98235245601e400c8dcc803700141f790ec8033143c00280310036007c04681490022011c11d801916c60ab40058b650b1e33fc09d401f959a291c00f8593046a059c6e640218b361674073401f800a21440084015800a38ea008c93d002203fc4b5401192ca011c49e400f8a1e00b411d8281015603348bd400b8abe1a7a003c0050b3248cc322849912dd001600385f9000a003c19885f70c1a18fc1a185e30aee15547fc800b089e3ce4127811f0151003e0058005000e1904306860f0c7e178400a800f0656467c0f485b304c1003e32080070c1e0054002863f0bc2002c306800f03d2327c62a8c9518ce09842e7829b048e3cd4020400f800a17e48f1400b800a18fc00585e10ffe001a005c00b000e18341a285d68017003c002800b1936314464c85cd0022003c0058c99000a001c2fc85f70c1a3fe4968400b800e18fc00f911d001607b200fc00706760d040028021003e327a010c005000e0cbc02d401f800e315464a85cf1d5e31ec64a86410c7e0e541278bc906e228ba007c005000e18fc40f8005001e326c62880070bf217dc306863f003e0cc41a18c930b9e15dc0d785551ff2306c81581e70492294a00fc00f0c1a32640f480051936314464c85cd000e17e42fb854d1ff2004660d821b035d003e0078005000e183431f8011003e17848cf83410042135427581e9000a327c5f78c55192a321c6048061030a096468480e507361c5c0be4021803e0044002919f000e003c31f85e106820cec01080ed033a07140d68c9f17de315464a8c8718f6319c030825901ca0e6c40782cd1da600cc6394021800a467c31f85e10c1a07a40028c9f17de315464a8c8718f6302412c839f00c20394407818503c9007e1a2800680230cbc003400f800e003c1a0806e801f001c007806f068a001431f85e3000e18341978c87233e07a2007c3072201002e0e98fa6800b05440038c45000a002c633800f06820cbc6e78c610ba2319c62280070bf217dc30681e9035e154410d8ff91821003e631800b18ce001c2fb860d0c1e17ec07d8fa101fa1124349832b1b9e010a005c0070bee183c2fd8331068a112407d80fd1f4100160078c61000e00146338331068a0cf462e8c6318b6441c79c8bc0800b31140078c6101ca001426a80070c1a1744005832f0676317462d839b095e0f3c00487131ff23b4c60883970a22146c0228b86801731140078c610ba207c400280070c8213f427a80ed001609bc0048215035d003e00280070bf217dc30683430656319c0f980070686319c0f8834104de075c1ec400587d2001c6e783451b9e001c32084fd1a0e13d407683bf000a30f40088c5d001e00242b8811280230cc4003400f800e03b46228c6101ca172426a839b079e1c543688ecd1e623042003c6410c1a183c31f80070022003c01a81a9003e0fa422f84bb0bc60d24138877711460fec0918172803f183400f8297174631142fb800f0bf600dc003863f0bc60cfc2248035004200ac634803d0011007e00880350352007c32085fd077e195413880651e8d00de01a8011000e190431f85e70bc24aac7ad83ed011500d6003800f0c1e18fc01a83e908be075c2f183490eee00dc0f683af25c20174212809905c100de010804d006e17f400f82a5134500de3068fe4806b17f400f82a50c1a3f9401c401f806a004400f84810106001c31f803707da0fa41f0807f0a7234bc025801d0202047201bc01f006a0dfc008800f000e0d2422f8f911a5d00d6008801f09020edc00386410c7e00d4127815f075e44d41b38865242900d6008801f0106003c00385f70bf600d422487bd006e34bc1f4875d114500de008801f090217dc00785fb006a11240b281a30106001c8e480bc806b004400f848106a61294003860d0c1e113c22f8d2f0c8e01b40ad8a3f031635da00fc02100c600dc01a804d009200ec8d480730d021c5c00f403b800e014c01d85f90c7e17742c24035800e014c01d803700c600440d180210b923c14212803500b2015c19f803f1daa30cc2d98bd280af44d40f68f05001e004400386410bf218fc2fd85e30692001407984eb1f2203dc7258163037200e201bc05300760cd4320860f0c7e017c01b403b81060044003863f0bce17841f6826b00fd00de00380630042013400785c9006e312c6168067182900de00383351f2200440d180530c7e))) (q (q (ReplayFast.packedGroup 6 0x7611a82a305020a0c92786e707720a9c2c9808f004e00bc04a801d013e050200ec0a5003a1f4a017c23505460a0c37382a70b2648ec04b8e8a804f08d41518283054e1b9c05c80912476024c42e4023804e05ac03f800700f500460228082800f005c026800180d600f41e0802f00023f040424001802e000c003806100020fd401187a3002100be01e8017005e00dc039403d802e00bc01e803700d900f6001801700ae00040338047094e001c03083f500460bc48f7803d00ba19f400887a3010900f6003801700ce015c0008047094e008c30d927f0b06021428391e30b3639c42b38010805f0004022801700ae00bc25284a72306011a017c017000e00042c8806d0b1e01cc001806105e2015c67791ee8003005c0298003000e01842c8806d05e2015401f807300b2008c027803d0002026402384a506a615ec1b982a71efa1c1a003c0170022363402e802300863b440038049010a00bc0234067802e0196044804c808b013400bc081002e0154022401780ca019c11a835f107e0a9c0438607002e048403e4067805a17240328593046a0d7c41f808f054e181c681900d02421f4c13887fd05ca443c87940658386011200ac06f011a32e2005c00b002a022a005c08b003e01940458d230006022c033801f013a040c0054067803e019a045c1e90aee0a5c045409d829e027422c8180813b0d6c08881bd013a49640a7842f1e72080204ec0e90d6d0036006807a8137079c00140058982277400287d2807b013c01e8001890e000204cc48b0001025e1b08000812b0564000409386ca0002046c4c5000101be264800080d312cc000405982aa000202ac4950001013e2008000809700ec0194049a3a60c6a020cb7f02a60134024812f008101260248153120101263dc8575009101065bf803a807b131c000403b8106003403f4017802e00346c68174802f08d476d803d001a005c2cb8100802f00f411a803b055a00340209091010a000c28081e3001a1864034801705e2145c0ba8741015e38c4037864e807b00f4024403b8b2e00ec024c175001b015401f800d0f2e0a5c07a400d8092012c117808d047e013c02c8055001a04b2046d05701390156025823500f1013e025823f0d95012e024803f20ae165c7a28f5f00aa0234745804b009d023602a8381226a0faa024c0b5009202342cb922b02ba00fc82b83ef1d39023605d80b9016a08d41658fe48093165c1f685e32546372c04c80b706021b2a001c00300910086001802080e3000c038408b80060312042c003028d020e0018aa880ff000c508407d80062c7a03dc003122101e6001893480eb000c7c64073800608aa037c003162101b60018a3080d3000c5774067800623e2032c00312a9018e001898080c3000c51f405d8006297a02bc003149901360018a22808f000c5314043800620aa020c003164500e60018ae4806b000c55b403380062b8a018c003158900a600188628047000c500401b800626c2009c003130500460018994801f000c490400b80062582003c49f0c4e0fe40118011006a055a001c00b0062164c00d800f005203bc001802d0082004c0878167009e373404d8059045e05dc0dc81b30139000e003800f00062b6a014c003001e2a92003c00b0062007c00d8007008e15ac6c387830cde1724007800300662b7c56c802900a100ce005803d0063003c03a401b811a003c502800b08e201b2007c00b001e006c016805c801f006c005800f007209d2007c00f003708d42c9800b015e42bc8458056801f000c50e400b801e000c013806d20be001c3158175125e006c0cb897b12ea002c4bb402995b6225c55940078052001c023862b0062004c0548293212215c48158df28063001c0f64029805a001c007c0031215001e01882350a0e03dc68185930c52001c9438028800f00f401892cd0972000428380030c22166c030800f00c647842ab897b0efe129c003403180c2000c56f80030086166c02380330ad600c400a8eef0ef638c4567877f07fa129400083611ae9010e28380b08067000c0868ada8063164c02680650086004c0308003021a141c3148401063a00cc018806316f64a7c2ab859b00ce12943bf8b89152a2ce45ba83c50c2e115c73740678a0e18a42008031063a0a142264065809a000c96685070002059c0318629063a478494f85570b3616ec2de80651c721dfc15684a5094e2b3c22f9267088a3b7c16a40658006018456f40638a0e40ac10185bd1a4901862c98507011a01b431285b900d207e47cb84b7018e033c191838f01b1017631582750151016e28381330176032c11781a0809b000c552404780ba000c02389e9011a26e2023c04d00c2016c00180471d1a1e1439e8063000212540aa909b0f1e137c15681ab13720a9c0bd8f050025018e0268e8d0f0a1cf43bd8e310efa1c9438d8003008e27143f2805b094e36dc1fe87630f1e0dd41e183c7030e09940d780b30d4e35e46c689ce809b115c02d404780b6000c031804d13d23a343be87850e361c9439e88f30b220194000814d008d019600188f304720182031c05b000611440234061800626aa02fc5c30001017600188f280b7000c4ef88f3003e263a023cf97139d000e0018047003e030a026cf9700d9011e023804c80a70104000404d8186240424d862b00bd012656e805d12f2) (ReplayFast.packedGroup 3 0x4640184003800e005c00d8007002e00042e4801f007200a402880310136000c03a8103071a00d43c9800b22b2021402d80770b320052003c00700fd000600c8011001a000200cc001000e00ea000c011009600040314011802205d200ac05f00d201bc00c8883012e017c761801480171294253805e80130024002c02d0009002603c808902e90016002806500fe00160028067005605d2002c0090b2601040418627004a001400540258b26002401a80270062189c020803300a24794229871b0e6e26dc1ba84a5004a07a2013cfbb00f100262c9802703f20584015829300e20022015c593020d009e015805500f1)) (q (ReplayFast.packedGroup 1 0x6011800300f2000400181808003002400280010b26000c00982350042003c30d85c91e8a42bc00e81e3055a3ee2002c07b000700140018007002e) (ReplayFast.packedGroup 0 0x3000a18ec000400588c60002001c29101fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28275 : (runProg 6 (evenMask 217) (s28275,get4 s28275 0) p28275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h64 h76 h84 h88 h90 h91 h100 h107 h114 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28275 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4200 u22 22) u29 29),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R (R Z5220 u22 22) u91 91),Z943,Z943⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6314,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2956 121),(R Z7568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4463 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z5467 u91 91) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z6634,Z2336,Z2336⟩,Z3359⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u100 Z1751 100),(R Z5625 u32 32),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2509 57),Z6879,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨Z705,(R Z5054 u14 14),Z705,Z705⟩,⟨Z1959,(R Z5854 u114 114),Z1959,Z1959⟩,⟨(R u117 Z2761 117),(R Z7130 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4235 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z992 u28 28),(R (R Z5244 u22 22) u32 32),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2187,Z6398,Z2187,Z2187⟩,⟨(R u121 Z3046 121),(R (R Z7693 u28 28) u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z293,Z4580,Z293,Z293⟩,⟨Z1490,(R (R Z5513 u29 29) u32 32),Z1490,Z1490⟩,⟨(R u126 Z2394 126),Z6713,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3441⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4964 u14 14) u91 91),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u100 Z1846 100),(R Z5651 u32 32),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2623,Z6899,Z2623,Z2623⟩,Z3715⟩,⟨⟨(R u71 Z745 71),(R (R Z5100 u84 84) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1990 7),(R Z5986 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2848 u53 53),(R Z7204 u88 88),(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R (R Z4049 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4352 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,(R Z5276 u22 22),Z1109,Z1109⟩,⟨(R u107 Z2235 107),Z6466,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z325 71),Z4646,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1595,(R Z5546 u29 29),Z1595,Z1595⟩,⟨Z2435,(R Z6753 u88 88),Z2435,Z2435⟩,Z3517⟩,⟨⟨(R u12 Z559 12),(R (R (R Z4985 u14 14) u32 32) u114 114),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u100 Z1862 100),(R Z5762 u114 114),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2655,(R Z6987 u88 88),Z2655,Z2655⟩,Z3775⟩,⟨⟨(R Z806 u76 76),(R Z5140 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2030,(R Z6062 u28 28),Z2030,Z2030⟩,⟨(R u117 Z2866 117),Z7307,(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R (R Z4100 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4415 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5311 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2274 107),(R Z6550 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3318⟩,⟨⟨(R u7 Z342 7),Z4707,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1689 65),(R Z5579 u29 29),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6801,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3574⟩,⟨⟨Z649,(R Z5019 u14 14),Z649,Z649⟩,⟨(R u117 Z1905 117),Z5788,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2673,Z7087,Z2673,Z2673⟩,Z3824⟩,⟨⟨Z859,(R Z5175 u84 84),Z859,Z859⟩,⟨(R u100 Z2068 100),Z6166,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R Z2926 u88 88) u128 128),Z7419,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4211 u22 22),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5225 u22 22) u29 29),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u121 Z2128 121),Z6342,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R Z7589 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,Z4515,Z247,Z247⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5482 u91 91) u114 114),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2345 u125 125),Z6650,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3376⟩,⟨⟨(R u65 Z428 65),(R (R Z4930 u14 14) u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z5630 u32 32),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u121 Z2547 121),Z6887,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3672⟩,⟨⟨(R u7 Z714 7),(R (R Z5062 u22 22) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1969,(R Z5861 u114 114),Z1969,Z1969⟩,⟨(R (R u117 Z2769 117) u125 125),Z7147,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4247 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5261 u22 22),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u107 Z2219 107),Z6414,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7764 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z297,Z4586,Z297,Z297⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5519 u29 29) u32 32),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2409,Z6726,Z2409,Z2409⟩,Z3447⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4969 u14 14) u29 29),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u100 Z1850 100),Z5712,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2635,Z6912,Z2635,Z2635⟩,Z3738⟩,⟨⟨(R u71 Z751 71),(R (R Z5108 u29 29) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1996 7),Z6002,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2852 117),Z7223,(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R (R Z4054 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4367 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5292 u22 22) u114 114),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u107 Z2239 107),(R Z6502 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3231⟩,⟨⟨(R u71 Z329 71),Z4667,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1604 u91 91),(R (R Z5560 u29 29) u114 114),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u107 Z2440 107),Z6765,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3545⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4990 u14 14) u32 32),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u100 Z1866 100),Z5771,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2659,Z7023,Z2659,Z2659⟩,Z3782⟩,⟨⟨Z811,(R Z5145 u84 84),Z811,Z811⟩,⟨Z2050,Z6094,Z2050,Z2050⟩,⟨Z2878,Z7340,Z2878,Z2878⟩,(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4431 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5424 u29 29) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2285 100),(R Z6566 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3325⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4907 u14 14) u29 29) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1704 65),(R Z5600 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,Z6814,Z2485,Z2485⟩,Z3609⟩,⟨⟨Z680,(R Z5033 u14 14),Z680,Z680⟩,⟨Z1924,Z5830,Z1924,Z1924⟩,⟨Z2681,(R Z7096 u88 88),Z2681,Z2681⟩,Z3828⟩,⟨⟨(R Z887 u22 22),(R (R Z5182 u84 84) u114 114),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u100 Z2073 100),(R Z6194 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2939 57),(R Z7451 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4167 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4223 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z974,(R (R Z5233 u22 22) u29 29),Z974,Z974⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6362 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3018,(R Z7593 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z285,Z4543,Z285,Z285⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5494 u91 91) u114 114),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2380 126),Z6670,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3385⟩,⟨⟨Z440,(R (R Z4935 u14 14) u22 22),Z440,Z440⟩,⟨(R Z1791 u43 43),(R Z5636 u32 32),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2576,(R Z6891 u28 28),Z2576,Z2576⟩,Z3690⟩,⟨⟨(R u7 Z722 7),(R (R Z5068 u22 22) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1974,Z5954,Z1974,Z1974⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7163,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4315 u29 29) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1054,(R Z5266 u22 22),Z1054,Z1054⟩,⟨(R u107 Z2223 107),Z6430,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z316 7),(R Z4628 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1572,(R Z5535 u29 29),Z1572,Z1572⟩,⟨(R Z2427 u43 43),Z6735,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3498⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4974 u14 14) u29 29),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u100 Z1854 100),Z5736,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2643,Z6933,Z2643,Z2643⟩,Z3756⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z5113 u29 29) u84 84),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u71 Z2012 71),Z6018,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2856,(R Z7253 u28 28),Z2856,Z2856⟩,(R (R Z4066 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4390 u29 29),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R (R Z5298 u22 22) u114 114),Z1129,Z1129⟩,⟨Z2254,(R Z6518 u88 88),Z2254,Z2254⟩,Z3254⟩,⟨⟨(R u71 Z333 71),(R Z4683 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5567 u29 29),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u107 Z2446 107),(R Z6783 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3550⟩,⟨⟨Z631,(R Z5007 u14 14),Z631,Z631⟩,⟨(R u100 Z1870 100),(R Z5776 u114 114),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2663,(R Z7043 u28 28),Z2663,Z2663⟩,Z3787⟩,⟨⟨(R u65 Z840 65),(R Z5152 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2056 u36 36),Z6114,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2897,Z7403,Z2897,Z2897⟩,(R (R Z4131 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4446 u32 32) u114 114),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1175 71),(R (R Z5441 u32 32) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6590,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3337⟩,⟨⟨(R u71 Z369 71),(R (R Z4914 u14 14) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1729,(R Z5607 u32 32),Z1729,Z1729⟩,⟨Z2495,(R Z6843 u28 28),Z2495,Z2495⟩,Z3633⟩,⟨⟨Z687,(R Z5039 u14 14),Z687,Z687⟩,⟨Z1937,(R Z5840 u114 114),Z1937,Z1937⟩,⟨(R u100 Z2698 100),Z7102,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3833⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5190 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2080,Z6246,Z2080,Z2080⟩,⟨(R u57 Z2946 57),Z7499,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4177 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4230 u22 22) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R (R Z5239 u22 22) u32 32),Z982,Z982⟩,⟨Z2177,Z6382,Z2177,Z2177⟩,⟨(R u57 Z3029 57),Z7608,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z289,(R Z4567 u114 114),Z289,Z289⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5501 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u126 Z2388 126),Z6694,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3425⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z4956 u14 14) u91 91),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z5644 u32 32),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6895,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3707⟩,⟨⟨(R u71 Z736 71),(R (R Z5091 u84 84) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1981 7),Z5970,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),(R Z7192 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4346 u91 91) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1064 117),(R (R Z5271 u22 22) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u107 Z2230 107),Z6446,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u71 Z320 71),Z4640,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1583,(R Z5541 u29 29),Z1583,Z1583⟩,⟨Z2431,Z6746,Z2431,Z2431⟩,Z3506⟩,⟨⟨(R u12 Z551 12),(R (R Z4980 u14 14) u32 32),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u100 Z1858 100),(R Z5742 u114 114),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2648,Z6942,Z2648,Z2648⟩,Z3760⟩,⟨⟨Z798,(R (R (R Z5121 u32 32) u84 84) u114 114),Z798,Z798⟩,⟨(R u71 Z2019 71),Z6038,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2862 117),Z7278,(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4082 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4402 u29 29),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5304 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2269 107),(R Z6534 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z338 7),Z4699,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1659,(R (R Z5572 u29 29) u114 114),Z1659,Z1659⟩,⟨Z2463,(R Z6796 u28 28),Z2463,Z2463⟩,Z3568⟩,⟨⟨Z641,(R Z5014 u14 14),Z641,Z641⟩,⟨(R Z1897 u53 53),Z5781,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2667,(R Z7072 u28 28),Z2667,Z2667⟩,Z3818⟩,⟨⟨(R u65 Z849 65),(R Z5165 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z2061 100),Z6142,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2905,(R Z7413 u28 28),Z2905,Z2905⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4451 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u22 22),(R (R Z5458 u91 91) u114 114),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2325,Z6618,Z2325,Z2325⟩,Z3352⟩,⟨⟨(R u1 Z392 1),(R (R Z4919 u14 14) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1736 u36 36),(R Z5612 u32 32),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2504 u128 128),Z6858,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3645⟩,⟨⟨(R Z701 u94 94),(R (R Z5045 u14 14) u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1951,Z5845,Z1951,Z1951⟩,⟨(R u117 Z2748 117),(R (R Z7118 u28 28) u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3854⟩,⟨⟨Z938,(R (R Z5212 u22 22) u91 91),Z938,Z938⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6294,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2951 121),(R Z7527 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4201 u22 22) u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5221 u22 22) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6318,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2957 121),(R (R Z7578 u28 28) u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4466 u32 32),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5468 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z6638,Z2339,Z2339⟩,Z3372⟩,⟨⟨(R u65 Z422 65),(R (R Z4926 u14 14) u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1753 100),(R (R Z5626 u32 32) u114 114),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2515 57),Z6884,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3665⟩,⟨⟨(R u7 Z707 7),(R Z5056 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1963,(R Z5855 u114 114),Z1963,Z1963⟩,⟨(R u117 Z2764 117),(R Z7132 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4243 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z994 u28 28),(R (R Z5245 u22 22) u32 32),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2188,Z6402,Z2188,Z2188⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7695 u28 28) u88 88),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z294,Z4582,Z294,Z294⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5514 u29 29) u32 32),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2396,Z6717,Z2396,Z2396⟩,Z3443⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4965 u14 14) u91 91),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u100 Z1847 100),(R Z5652 u32 32),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2629,Z6900,Z2629,Z2629⟩,Z3733⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5102 u29 29) u32 32) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1992 7),(R Z5990 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2849 u53 53),Z7211,(R Z2849 u53 53),(R Z2849 u53 53)⟩,(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4358 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R (R Z5286 u22 22) u114 114),Z1112,Z1112⟩,⟨(R u107 Z2236 107),Z6486,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z326 71),(R Z4651 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1600 u91 91),(R Z5548 u29 29),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2437,(R Z6754 u28 28),Z2437,Z2437⟩,Z3519⟩,⟨⟨(R u12 Z561 12),(R (R Z4986 u14 14) u32 32),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u100 Z1863 100),Z5765,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2656,(R Z6996 u28 28),Z2656,Z2656⟩,Z3776⟩,⟨⟨(R Z807 u76 76),(R Z5141 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z2032,Z6074,Z2032,Z2032⟩,⟨Z2868,(R Z7309 u88 88),Z2868,Z2868⟩,(R Z4102 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4416 u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5312 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z6554 u28 28),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3319⟩,⟨⟨(R u7 Z343 7),Z4730,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1692 65),(R Z5584 u29 29),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6802,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3575⟩,⟨⟨Z650,(R Z5020 u14 14),Z650,Z650⟩,⟨(R u117 Z1911 117),(R Z5823 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2675,Z7088,Z2675,Z2675⟩,Z3825⟩,⟨⟨Z864,(R (R Z5178 u84 84) u114 114),Z864,Z864⟩,⟨(R u100 Z2069 100),Z6178,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z2928 u88 88) u128 128),Z7430,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4213 u22 22),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R (R Z5227 u22 22) u29 29),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2145,Z6350,Z2145,Z2145⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7590 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4522,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1358,(R (R Z5488 u91 91) u114 114),Z1358,Z1358⟩,⟨(R Z2346 u125 125),Z6654,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3380⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4931 u14 14) u22 22) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1788 u36 36),(R Z5631 u32 32),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2548 121),Z6888,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3674⟩,⟨⟨(R u7 Z716 7),(R (R Z5063 u22 22) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1971,(R Z5862 u114 114),Z1971,Z1971⟩,⟨(R (R u117 Z2770 117) u125 125),Z7154,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4248 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5262 u22 22) u114 114),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u107 Z2220 107),Z6418,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3071,(R Z7766 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z304 7),Z4623,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1499 u125 125),(R (R Z5520 u29 29) u32 32),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2411,Z6731,Z2411,Z2411⟩,Z3469⟩,⟨⟨Z493,(R (R Z4971 u14 14) u29 29),Z493,Z493⟩,⟨(R u100 Z1851 100),Z5715,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2637,Z6913,Z2637,Z2637⟩,Z3752⟩,⟨⟨Z758,(R (R (R Z5109 u29 29) u84 84) u114 114),Z758,Z758⟩,⟨(R u7 Z1997 7),Z6006,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2853 117),(R Z7244 u88 88),(R u117 Z2853 117),(R u117 Z2853 117)⟩,(R (R Z4055 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4371 u29 29) u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5293 u22 22),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u107 Z2240 107),(R Z6506 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z4674 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1605 u91 91),(R Z5563 u29 29),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2441,Z6779,Z2441,Z2441⟩,Z3546⟩,⟨⟨(R Z625 u29 29),(R Z5002 u14 14),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u100 Z1867 100),Z5772,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2660,Z7038,Z2660,Z2660⟩,Z3783⟩,⟨⟨(R u1 Z814 1),(R Z5146 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2052 u36 36),Z6098,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2884,Z7373,Z2884,Z2884⟩,(R Z4118 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4432 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5425 u29 29) u91 91) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,Z6570,Z2295,Z2295⟩,Z3326⟩,⟨⟨(R u71 Z364 71),(R (R Z4910 u14 14) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1706,(R Z5601 u32 32),Z1706,Z1706⟩,⟨Z2487,(R (R Z6829 u28 28) u88 88),Z2487,Z2487⟩,Z3613⟩,⟨⟨Z682,(R Z5034 u14 14),Z682,Z682⟩,⟨Z1925,Z5835,Z1925,Z1925⟩,⟨Z2684,(R Z7097 u28 28),Z2684,Z2684⟩,Z3829⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5184 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z2074 100),Z6202,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2940 57),Z7484,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4168 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4226 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R (R Z5234 u22 22) u29 29),Z976,Z976⟩,⟨(R (R Z2161 u46 46) u58 58),Z6370,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),(R Z7594 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z286,Z4558,Z286,Z286⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5496 u91 91) u114 114),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2382 126),Z6674,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3386⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R Z4936 u14 14) u22 22),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u100 Z1792 100),(R Z5637 u32 32),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6892,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3691⟩,⟨⟨(R u7 Z723 7),(R (R Z5070 u22 22) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1975,Z5958,Z1975,Z1975⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7168,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4319 u32 32) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R Z5267 u22 22),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u107 Z2224 107),Z6434,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4630,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5536 u29 29) u114 114),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u107 Z2428 107),(R Z6737 u88 88),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3501⟩,⟨⟨(R u12 Z547 12),(R (R Z4976 u14 14) u29 29),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u100 Z1855 100),(R Z5738 u114 114),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2644,Z6938,Z2644,Z2644⟩,Z3757⟩,⟨⟨Z787,(R (R Z5116 u32 32) u84 84),Z787,Z787⟩,⟨(R u71 Z2013 71),Z6022,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2858,(R Z7255 u28 28),Z2858,Z2858⟩,(R (R Z4067 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4394 u29 29),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z5300 u22 22) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2255 12),(R Z6522 u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3255⟩,⟨⟨Z334,(R Z4684 u114 114),Z334,Z334⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5569 u29 29),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2451,Z6789,Z2451,Z2451⟩,Z3551⟩,⟨⟨Z632,(R Z5009 u14 14),Z632,Z632⟩,⟨Z1871,(R Z5777 u114 114),Z1871,Z1871⟩,⟨Z2664,Z7049,Z2664,Z2664⟩,Z3789⟩,⟨⟨(R u65 Z843 65),(R Z5154 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z2057 100),Z6118,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7406,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4138 u32 32) u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4447 u32 32) u114 114),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1189,(R Z5454 u91 91),Z1189,Z1189⟩,⟨(R (R Z2319 u46 46) u61 61),Z6594,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3339⟩,⟨⟨(R Z386 u88 88),(R (R (R Z4915 u14 14) u84 84) u114 114),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1730,(R Z5609 u32 32),Z1730,Z1730⟩,⟨Z2498,(R Z6844 u28 28),Z2498,Z2498⟩,Z3635⟩,⟨⟨Z689,(R Z5041 u14 14),Z689,Z689⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5841 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u100 Z2700 100),Z7103,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3835⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5191 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2083,(R Z6250 u88 88),Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R (R Z7512 u28 28) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4231 u22 22) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,(R (R Z5240 u22 22) u32 32),Z983,Z983⟩,⟨Z2183,Z6386,Z2183,Z2183⟩,⟨(R u57 Z3031 57),Z7614,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z290,(R Z4568 u114 114),Z290,Z290⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5502 u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6698,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3427⟩,⟨⟨(R u26 Z460 26),(R (R Z4959 u14 14) u91 91),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u100 Z1797 100),(R Z5645 u32 32),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2613,Z6896,Z2613,Z2613⟩,Z3708⟩,⟨⟨(R u71 Z739 71),(R (R Z5092 u84 84) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1984 7),Z5974,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z7198,Z2825,Z2825⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4347 u91 91) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1067 117),(R Z5272 u22 22),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u107 Z2232 107),(R Z6450 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z321 71),Z4642,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1588,(R Z5543 u29 29),Z1588,Z1588⟩,⟨(R u107 Z2432 107),Z6749,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3509⟩,⟨⟨(R u12 Z553 12),(R (R Z4981 u14 14) u32 32),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u100 Z1859 100),Z5744,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2649,(R Z6961 u28 28),Z2649,Z2649⟩,Z3761⟩,⟨⟨Z799,(R (R Z5124 u32 32) u84 84),Z799,Z799⟩,⟨(R u71 Z2021 71),Z6046,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2863 117),Z7283,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4092 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4403 u29 29),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5305 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6538 u28 28),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z339 7),Z4702,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1663 1),(R (R Z5574 u29 29) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6797,Z2472,Z2472⟩,Z3569⟩,⟨⟨Z644,(R (R Z5015 u14 14) u114 114),Z644,Z644⟩,⟨(R u117 Z1900 117),Z5782,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2668,Z7078,Z2668,Z2668⟩,Z3821⟩,⟨⟨(R u65 Z851 65),(R (R Z5166 u84 84) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z2062 100),Z6150,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2907,Z7415,Z2907,Z2907⟩,(R Z4149 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4458 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5459 u91 91),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2330,Z6622,Z2330,Z2330⟩,Z3353⟩,⟨⟨(R u1 Z398 1),(R (R Z4920 u14 14) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u100 Z1739 100),(R Z5614 u32 32),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2505 u128 128),Z6864,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3649⟩,⟨⟨(R Z702 u94 94),(R (R Z5046 u14 14) u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1954,Z5846,Z1954,Z1954⟩,⟨(R u117 Z2755 117),(R Z7124 u88 88),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3858⟩,⟨⟨Z940,(R (R Z5215 u22 22) u91 91),Z940,Z940⟩,⟨(R u121 Z2115 121),Z6298,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),(R Z7529 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4186 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4203 u22 22) u32 32),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5222 u22 22) u29 29) u32 32),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6322,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2961 121),(R Z7584 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4467 u32 32),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5470 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2342 u125 125),Z6642,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3373⟩,⟨⟨(R u65 Z424 65),(R (R Z4927 u14 14) u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1763 u114 114),(R Z5627 u32 32),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2516 57),Z6885,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3670⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5059 u22 22) u29 29) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1966,(R Z5856 u114 114),Z1966,Z1966⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7133 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4244 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z995 u28 28),(R Z5258 u22 22),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u107 Z2216 107),(R Z6406 u88 88),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3055 121),(R Z7753 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z295,Z4583,Z295,Z295⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5515 u29 29) u32 32) u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2401,Z6723,Z2401,Z2401⟩,Z3445⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4966 u14 14) u29 29) u32 32),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u100 Z1848 100),Z5710,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2632,Z6909,Z2632,Z2632⟩,Z3735⟩,⟨⟨(R u71 Z748 71),(R (R Z5104 u29 29) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1993 7),Z5994,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2850,(R Z7217 u28 28),Z2850,Z2850⟩,(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4362 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,(R Z5289 u22 22),Z1121,Z1121⟩,⟨(R u107 Z2237 107),(R (R Z6494 u28 28) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4654,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1601 u91 91),(R Z5549 u29 29),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u107 Z2438 107),Z6760,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3521⟩,⟨⟨(R u12 Z564 12),(R (R Z4988 u14 14) u32 32),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u100 Z1864 100),(R Z5768 u114 114),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2657,Z7005,Z2657,Z2657⟩,Z3778⟩,⟨⟨(R Z809 u76 76),(R (R Z5142 u84 84) u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2044,Z6078,Z2044,Z2044⟩,⟨Z2869,(R Z7322 u28 28),Z2869,Z2869⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4418 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5420 u29 29) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2279 100),(R Z6558 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3322⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1698 65),(R Z5586 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,(R Z6808 u28 28),Z2482,Z2482⟩,Z3577⟩,⟨⟨Z651,(R (R Z5030 u14 14) u114 114),Z651,Z651⟩,⟨(R u117 Z1914 117),(R Z5825 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2677,Z7090,Z2677,Z2677⟩,Z3826⟩,⟨⟨(R u26 Z866 26),(R (R Z5180 u84 84) u114 114),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z2071,Z6182,Z2071,Z2071⟩,⟨(R (R Z2929 u88 88) u128 128),(R Z7446 u28 28),(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩,(R (R Z4165 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4215 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,(R (R Z5228 u22 22) u29 29),Z971,Z971⟩,⟨Z2151,Z6354,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4531 u114 114),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1363 u28 28),(R Z5489 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),Z6658,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3382⟩,⟨⟨(R u65 Z431 65),(R (R Z4932 u14 14) u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5633 u32 32),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6889,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3675⟩,⟨⟨(R u7 Z719 7),(R (R Z5066 u22 22) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1972,Z5866,Z1972,Z1972⟩,⟨(R (R u117 Z2771 117) u125 125),Z7155,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4250 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,(R Z5263 u22 22),Z1051,Z1051⟩,⟨(R u107 Z2221 107),Z6422,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7804,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4626 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1553,(R Z5532 u29 29),Z1553,Z1553⟩,⟨(R Z2423 u43 43),Z6733,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3472⟩,⟨⟨(R u12 Z499 12),(R (R Z4972 u14 14) u29 29),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u100 Z1852 100),Z5733,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2638,Z6920,Z2638,Z2638⟩,Z3754⟩,⟨⟨(R u12 Z765 12),(R (R Z5110 u29 29) u84 84),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u71 Z2007 71),Z6010,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2854 117),(R Z7250 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R (R Z4056 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4378 u29 29),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1127 u94 94),(R Z5296 u22 22),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6510 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4675 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1638,(R Z5564 u29 29),Z1638,Z1638⟩,⟨Z2443,Z6780,Z2443,Z2443⟩,Z3547⟩,⟨⟨Z628,(R Z5005 u14 14),Z628,Z628⟩,⟨(R u100 Z1868 100),Z5773,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2661,Z7039,Z2661,Z2661⟩,Z3784⟩,⟨⟨(R u1 Z817 1),(R Z5150 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2053 u36 36),Z6102,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2885,Z7398,Z2885,Z2885⟩,(R (R Z4122 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4439 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5432 u32 32) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,Z6574,Z2310,Z2310⟩,Z3328⟩,⟨⟨(R u71 Z365 71),(R (R Z4911 u14 14) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1712,(R Z5603 u32 32),Z1712,Z1712⟩,⟨Z2489,(R Z6835 u88 88),Z2489,Z2489⟩,Z3620⟩,⟨⟨Z683,(R Z5035 u14 14),Z683,Z683⟩,⟨Z1928,Z5837,Z1928,Z1928⟩,⟨(R Z2689 u36 36),Z7099,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3830⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5185 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u100 Z2075 100),Z6214,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z2941 57),(R Z7491 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4227 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z977,(R (R Z5236 u22 22) u32 32),Z977,Z977⟩,⟨(R (R Z2162 u46 46) u58 58),Z6374,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z7595 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z287,Z4564,Z287,Z287⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5498 u91 91) u114 114),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u126 Z2384 126),Z6682,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3388⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4952 u14 14) u29 29) u91 91),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u107 (R u100 Z1793 100) 107),(R (R Z5640 u32 32) u114 114),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6893,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3694⟩,⟨⟨(R u7 Z725 7),(R (R Z5071 u22 22) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1976,Z5962,Z1976,Z1976⟩,⟨(R u126 Z2812 126),Z7169,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3883⟩⟩,⟨⟨⟨Z35,(R Z4330 u91 91),Z35,Z35⟩,⟨(R u117 Z1058 117),(R Z5269 u22 22),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u107 Z2225 107),Z6438,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3106⟩,⟨⟨(R u71 Z318 71),Z4631,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1581,(R Z5539 u29 29),Z1581,Z1581⟩,⟨Z2429,(R Z6738 u28 28),Z2429,Z2429⟩,Z3503⟩,⟨⟨(R u12 Z548 12),(R (R Z4977 u14 14) u29 29),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u100 Z1856 100),(R Z5740 u114 114),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2645,Z6940,Z2645,Z2645⟩,Z3758⟩,⟨⟨Z788,(R (R Z5117 u32 32) u84 84),Z788,Z788⟩,⟨(R u71 Z2016 71),Z6026,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2859,Z7266,Z2859,Z2859⟩,(R (R Z4071 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4398 u29 29) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R (R Z5301 u22 22) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2258 12),(R Z6526 u88 88),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3257⟩,⟨⟨(R u7 Z335 7),(R Z4688 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5570 u29 29),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2454,Z6791,Z2454,Z2454⟩,Z3563⟩,⟨⟨Z635,(R Z5010 u14 14),Z635,Z635⟩,⟨Z1893,(R Z5778 u114 114),Z1893,Z1893⟩,⟨Z2665,Z7068,Z2665,Z2665⟩,Z3799⟩,⟨⟨(R u65 Z845 65),(R Z5155 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2058,(R Z6126 u88 88),Z2058,Z2058⟩,⟨(R (R Z2900 u54 54) u64 64),Z7407,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4140 u32 32) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4448 u32 32) u114 114),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1201,(R Z5456 u91 91),Z1201,Z1201⟩,⟨(R (R Z2320 u46 46) u61 61),Z6602,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3341⟩,⟨⟨Z387,(R (R Z4916 u14 14) u84 84),Z387,Z387⟩,⟨(R Z1734 u36 36),(R Z5610 u32 32),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2501 u128 128),(R Z6846 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3642⟩,⟨⟨Z693,(R (R Z5042 u14 14) u114 114),Z693,Z693⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5842 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u100 Z2709 100),Z7104,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3837⟩,⟨⟨Z917,(R (R (R Z5209 u22 22) u32 32) u91 91),Z917,Z917⟩,⟨(R u57 Z2089 57),Z6258,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7518 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4179 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4232 u22 22) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R (R (R Z5241 u22 22) u32 32) u114 114),Z986,Z986⟩,⟨Z2185,Z6390,Z2185,Z2185⟩,⟨(R u57 Z3033 57),Z7623,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z291,Z4570,Z291,Z291⟩,⟨Z1485,(R (R Z5510 u29 29) u32 32),Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z6702,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3428⟩,⟨⟨Z473,(R (R (R Z4960 u14 14) u91 91) u114 114),Z473,Z473⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z5646 u32 32),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2619,Z6897,Z2619,Z2619⟩,Z3710⟩,⟨⟨(R u71 Z740 71),(R (R Z5095 u84 84) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1986 7),Z5978,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,Z7200,Z2830,Z2830⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4348 u91 91) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,(R Z5274 u22 22),Z1070,Z1070⟩,⟨(R u107 Z2233 107),(R Z6454 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3123 u128 128)⟩,⟨⟨(R u71 Z322 71),Z4643,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1589,(R Z5544 u29 29),Z1589,Z1589⟩,⟨(R u107 Z2433 107),Z6750,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3512⟩,⟨⟨(R u12 Z555 12),(R (R Z4983 u14 14) u32 32),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u100 Z1860 100),Z5745,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2651,Z6967,Z2651,Z2651⟩,Z3762⟩,⟨⟨Z800,(R (R Z5125 u32 32) u84 84),Z800,Z800⟩,⟨(R u71 Z2022 71),Z6050,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2864 117),Z7288,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R Z4098 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4410 u29 29),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R Z5306 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2271 107),(R Z6542 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4703,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1666 1),(R (R Z5575 u29 29) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6799,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3570⟩,⟨⟨Z646,(R Z5016 u14 14),Z646,Z646⟩,⟨Z1902,Z5786,Z1902,Z1902⟩,⟨Z2670,Z7082,Z2670,Z2670⟩,Z3822⟩,⟨⟨(R u65 Z853 65),(R Z5167 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2064,Z6154,Z2064,Z2064⟩,⟨Z2910,Z7417,Z2910,Z2910⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4459 u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u32 32),(R Z5461 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2332,Z6626,Z2332,Z2332⟩,Z3355⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4922 u14 14) u22 22) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1740 100),(R Z5615 u32 32),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2506 u128 128),Z6869,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3651⟩,⟨⟨(R Z703 u94 94),(R Z5048 u14 14),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1955,Z5850,Z1955,Z1955⟩,⟨(R u117 Z2757 117),(R Z7126 u88 88),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3859⟩,⟨⟨Z941,(R (R (R Z5216 u22 22) u91 91) u114 114),Z941,Z941⟩,⟨(R u121 Z2117 121),(R Z6306 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),Z7542,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4195 u22 22) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4209 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5224 u22 22) u29 29),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 Z2126 121),Z6326,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R Z7588 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4513,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5472 u91 91),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R Z2344 u125 125),Z6646,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3375⟩,⟨⟨(R u65 Z427 65),(R (R Z4929 u14 14) u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1765,(R Z5629 u32 32),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6886,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3671⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1968,(R Z5860 u114 114),Z1968,Z1968⟩,⟨(R (R u117 Z2767 117) u125 125),Z7146,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4246 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5260 u22 22),Z1023,Z1023⟩,⟨(R u107 Z2217 107),(R Z6410 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7761 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z296,Z4584,Z296,Z296⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5516 u29 29) u32 32),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2404,Z6725,Z2404,Z2404⟩,Z3446⟩,⟨⟨(R Z491 u90 90),(R (R Z4968 u14 14) u29 29),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u100 Z1849 100),(R Z5711 u114 114),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2634,Z6911,Z2634,Z2634⟩,Z3737⟩,⟨⟨(R u71 Z749 71),(R (R Z5105 u29 29) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1995 7),Z5998,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u53 53),Z7222,(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R (R Z4052 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4366 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5290 u22 22),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u107 Z2238 107),(R Z6498 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3211⟩,⟨⟨(R u71 Z328 71),Z4655,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1602 u91 91),(R Z5550 u29 29),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u107 Z2439 107),Z6762,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3524⟩,⟨⟨Z599,(R (R Z4989 u14 14) u32 32),Z599,Z599⟩,⟨(R u100 Z1865 100),Z5769,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2658,Z7012,Z2658,Z2658⟩,Z3780⟩,⟨⟨(R Z810 u76 76),(R Z5143 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2045,Z6082,Z2045,Z2045⟩,⟨Z2876,Z7338,Z2876,Z2876⟩,(R Z4114 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4427 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5421 u29 29) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2282 100),(R Z6562 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3323⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4906 u14 14) u84 84) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1703 65),(R Z5598 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,Z6813,Z2484,Z2484⟩,Z3579⟩,⟨⟨Z679,(R Z5031 u14 14),Z679,Z679⟩,⟨Z1919,(R Z5827 u114 114),Z1919,Z1919⟩,⟨Z2679,Z7091,Z2679,Z2679⟩,Z3827⟩,⟨⟨(R u26 Z879 26),(R (R Z5181 u84 84) u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2072,(R Z6190 u88 88),Z2072,Z2072⟩,⟨(R (R Z2930 u88 88) u128 128),(R Z7449 u28 28),(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩,(R (R Z4166 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4222 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,(R (R (R Z5229 u22 22) u29 29) u114 114),Z973,Z973⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6358 u88 88),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7592 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z270 u22 22),Z4535,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1365 u28 28),(R Z5493 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z6666,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3384⟩,⟨⟨Z436,(R (R Z4934 u14 14) u22 22),Z436,Z436⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5635 u32 32),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6890 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3689⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5067 u22 22) u84 84) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1973,Z5868,Z1973,Z1973⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7158,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4251 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R Z5265 u22 22),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u107 Z2222 107),Z6426,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7823,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4627 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1571,(R Z5534 u29 29),Z1571,Z1571⟩,⟨(R Z2426 u43 43),Z6734,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3491⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4973 u14 14) u29 29) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u100 Z1853 100),Z5735,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2640,Z6926,Z2640,Z2640⟩,Z3755⟩,⟨⟨(R u12 Z776 12),(R (R Z5112 u29 29) u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u71 Z2010 71),Z6014,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2855 117),(R Z7252 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R (R Z4065 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4382 u29 29),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5297 u22 22),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2242,(R Z6514 u88 88),Z2242,Z2242⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4676 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5566 u29 29) u114 114),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u107 Z2444 107),(R Z6782 u88 88),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3548⟩,⟨⟨Z629,(R (R Z5006 u14 14) u114 114),Z629,Z629⟩,⟨(R u100 Z1869 100),(R Z5774 u114 114),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2662,Z7040,Z2662,Z2662⟩,Z3786⟩,⟨⟨(R u1 Z823 1),(R (R Z5151 u84 84) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2055 u36 36),Z6110,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2888,(R Z7400 u88 88),Z2888,Z2888⟩,(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨⟨Z141,(R Z4443 u32 32),Z141,Z141⟩,⟨(R u71 Z1174 71),(R (R Z5433 u32 32) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6586,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3335⟩,⟨⟨(R u71 Z367 71),(R (R Z4913 u14 14) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1717,(R Z5606 u32 32),Z1717,Z1717⟩,⟨Z2493,(R Z6841 u28 28),Z2493,Z2493⟩,Z3632⟩,⟨⟨Z685,(R (R Z5036 u14 14) u114 114),Z685,Z685⟩,⟨Z1931,(R Z5838 u114 114),Z1931,Z1931⟩,⟨(R Z2692 u36 36),Z7100,(R Z2692 u36 36),(R Z2692 u36 36)⟩,Z3831⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5186 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2076,Z6226,Z2076,Z2076⟩,⟨(R u57 Z2945 57),Z7497,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4229 u22 22) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R (R Z5237 u22 22) u32 32),Z980,Z980⟩,⟨Z2175,Z6378,Z2175,Z2175⟩,⟨(R u57 Z3022 57),(R Z7596 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z288,(R Z4566 u114 114),Z288,Z288⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5500 u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2386 126),Z6686,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3390⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R (R Z4955 u14 14) u91 91),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u100 Z1794 100),(R (R Z5641 u32 32) u114 114),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6894,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3696⟩,⟨⟨(R u71 Z733 71),(R (R Z5072 u22 22) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1977,Z5966,Z1977,Z1977⟩,⟨(R u126 Z2813 126),Z7189,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4342 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1062 117),(R Z5270 u22 22),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u107 Z2226 107),Z6442,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3117⟩,⟨⟨(R u71 Z319 71),Z4638,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1582,(R Z5540 u29 29),Z1582,Z1582⟩,⟨Z2430,Z6744,Z2430,Z2430⟩,Z3505⟩,⟨⟨(R u12 Z550 12),(R (R Z4978 u14 14) u29 29),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u100 Z1857 100),(R Z5741 u114 114),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2646,Z6941,Z2646,Z2646⟩,Z3759⟩,⟨⟨Z794,(R (R Z5120 u32 32) u84 84),Z794,Z794⟩,⟨(R u71 Z2018 71),Z6030,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2860,Z7267,Z2860,Z2860⟩,(R Z4079 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4399 u29 29) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R (R Z5302 u22 22) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2261 12),(R Z6530 u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z337 7),(R Z4691 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R Z5571 u29 29),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨Z2459,Z6793,Z2459,Z2459⟩,Z3564⟩,⟨⟨Z638,(R Z5011 u14 14),Z638,Z638⟩,⟨(R Z1894 u53 53),Z5780,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2666,Z7069,Z2666,Z2666⟩,Z3800⟩,⟨⟨(R u65 Z847 65),(R Z5156 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2059,(R Z6130 u28 28),Z2059,Z2059⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7412 u88 88),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4450 u32 32),Z194,Z194⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5457 u91 91),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2323,Z6614,Z2323,Z2323⟩,Z3351⟩,⟨⟨(R u1 Z389 1),(R (R Z4918 u14 14) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1735 u36 36),(R (R Z5611 u32 32) u114 114),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2503 u128 128),Z6857,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3644⟩,⟨⟨(R Z699 u94 94),(R (R Z5044 u14 14) u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5844,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2714 u84 84) u114 114),Z7105,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3840⟩,⟨⟨Z926,(R (R Z5211 u22 22) u91 91),Z926,Z926⟩,⟨(R u57 Z2093 57),Z6270,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2949 121),(R Z7526 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4234 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R (R Z5242 u22 22) u32 32),Z989,Z989⟩,⟨Z2186,Z6394,Z2186,Z2186⟩,⟨(R u121 Z3045 121),Z7663,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z292,Z4571,Z292,Z292⟩,⟨Z1487,(R (R Z5511 u29 29) u32 32),Z1487,Z1487⟩,⟨(R u126 Z2393 126),Z6710,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3430⟩,⟨⟨Z484,(R (R Z4961 u14 14) u91 91),Z484,Z484⟩,⟨(R u100 Z1845 100),(R Z5650 u32 32),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2620,Z6898,Z2620,Z2620⟩,Z3713⟩,⟨⟨(R u71 Z742 71),(R (R Z5099 u84 84) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1987 7),Z5982,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2833,Z7202,Z2833,Z2833⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4351 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R Z5275 u22 22),Z1108,Z1108⟩,⟨(R u107 Z2234 107),Z6462,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z324 71),Z4644,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1594,(R (R Z5545 u29 29) u114 114),Z1594,Z1594⟩,⟨(R u107 Z2434 107),Z6751,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3515⟩,⟨⟨(R u12 Z557 12),(R (R Z4984 u14 14) u32 32),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u100 Z1861 100),Z5750,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2652,Z6978,Z2652,Z2652⟩,Z3763⟩,⟨⟨Z804,(R Z5138 u84 84),Z804,Z804⟩,⟨(R u71 Z2023 71),(R Z6058 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2865 117),Z7295,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R (R Z4099 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4414 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5310 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z6546 u28 28),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3317⟩,⟨⟨(R u7 Z341 7),Z4704,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1672 1),(R (R Z5576 u29 29) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6800,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3572⟩,⟨⟨Z647,(R Z5018 u14 14),Z647,Z647⟩,⟨(R u117 Z1903 117),Z5787,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2671,(R Z7084 u88 88),Z2671,Z2671⟩,Z3823⟩,⟨⟨(R u65 Z854 65),(R (R Z5172 u84 84) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z2067 100),Z6162,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2925 u128 128),Z7418,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4462 u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5466 u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2334,Z6630,Z2334,Z2334⟩,Z3357⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1749 100),(R Z5616 u32 32),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2507,Z6874,Z2507,Z2507⟩,Z3661⟩,⟨⟨(R Z704 u94 94),(R Z5049 u14 14),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨(R u117 Z2758 117),(R Z7129 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3860⟩,⟨⟨Z942,(R (R Z5219 u22 22) u91 91),Z942,Z942⟩,⟨(R u121 Z2119 121),(R Z6310 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z7557,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4199 u22 22) u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28275 ok28275)
