import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s20031 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810733702350274588) (lf 155653) (lf 155653)) (node (lf 98967120789636) (lf 136347495825494) (lf 98967120789636) (lf 98967120789636)) (node (lf 123159329751240) (lf 6125039690877872898070) (lf 123159329751240) (lf 123159329751240)) (lf 3440961)) (node (node (lf 1400971) (lf 109956263641132) (lf 1400971) (lf 1400971)) (node (lf 11216124835161333678096) (lf 7969660047360073564168) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 140202699612367) (lf 972878685319921696) (lf 140202699612367) (lf 140202699612367)) (lf 9060401176)) (node (node (lf 1220629) (lf 139652607934516) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 891787499989942280) (lf 175926223028272) (lf 175926223028272)) (node (lf 1663147) (lf 936859785516154954) (lf 1663147) (lf 1663147)) (lf 900825487650652224)) (node (node (lf 87971467526284) (lf 16644784248) (lf 87971467526284) (lf 87971467526284)) (node (lf 48933703852041) (lf 1071933684510949388) (lf 48933703852041) (lf 48933703852041)) (lf 3547567) (lf 98961147199512))) (node (node (node (lf 1204363) (lf 981894680399118364) (lf 1204363) (lf 1204363)) (node (lf 11879620745) (lf 139654620708976) (lf 11879620745) (lf 11879620745)) (node (lf 14497235092) (lf 8781388851895389683734) (lf 14497235092) (lf 14497235092)) (lf 3359063)) (node (node (lf 1187979) (lf 123152819290156) (lf 1187979) (lf 1187979)) (node (lf 99517816152213) (lf 7969669054559328321544) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622460577) (lf 7305676355290286866468) (lf 123709622460577) (lf 123709622460577)) (lf 1008892084880637959)) (node (node (lf 47832447000599) (lf 981890284097372214) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624713411) (lf 6051207673089068548108) (lf 13624713411) (lf 13624713411)) (node (lf 62129856913457) (lf 7969885260326791331908) (lf 62129856913457) (lf 62129856913457)) (lf 136348502523980)) (node (node (lf 14966579355) (lf 17047683192) (lf 14966579355) (lf 14966579355)) (node (lf 972888033719779464) (lf 693635713455046676) (lf 972888033719779464) (lf 972888033719779464)) (lf 3326223) (lf 2080792))) (node (node (node (lf 10000343173) (lf 1035913683048103964) (lf 10000343173) (lf 10000343173)) (node (lf 95668988559498) (lf 12349259798) (lf 95668988559498) (lf 95668988559498)) (node (lf 66526426882121) (lf 936849887629803542) (lf 66526426882121) (lf 66526426882121)) (lf 3457381)) (node (node (lf 2214731789) (lf 12080218164) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322663) (lf 828750301493461000) (lf 135802505322663) (lf 135802505322663)) (node (lf 61029942616135) (lf 882796793409601574) (lf 61029942616135) (lf 61029942616135)) (lf 1035926879402246196)) (node (node (lf 48929945329673) (lf 12885524544) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 7674584201973245181964) (lf 1630279) (lf 1630279)) (node (lf 17114783927) (lf 999907975907491910) (lf 17114783927) (lf 17114783927)) (lf 1117019160485757030)) (node (node (lf 123705863954589) (lf 139652608098376) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436465227) (lf 7305658332095684329492) (lf 5436465227) (lf 5436465227)) (lf 3244321) (lf 6711509016))) (node (node (node (lf 1368199) (lf 100063074762796) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 114362497499206) (lf 11879702699) (lf 11879702699)) (node (lf 122610245001371) (lf 972859989864153110) (lf 122610245001371) (lf 122610245001371)) (lf 3473785)) (node (node (lf 14027071633) (lf 900818886621462580) (lf 14027071633) (lf 14027071633)) (node (lf 1116998273120780468) (lf 855785093397463048) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1108012517094375590) (lf 7674737344151785357360) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 12886007872)) (node (node (lf 981870491076804746) (lf 17047289928) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 48933166964805) (lf 7674638245168773726220) (lf 48933166964805) (lf 48933166964805)) (lf 140203773386943) (lf 139648445939736)) (node (node (lf 11476967587) (lf 136347495727180) (lf 11476967587) (lf 11476967587)) (node (lf 16040714443) (lf 855765300040679444) (lf 16040714443) (lf 16040714443)) (lf 3375413) (lf 7517011992)))) (node (node (node (node (lf 548875) (lf 109961632350236) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 14630649956) (lf 12282290339) (lf 12282290339)) (node (lf 1008921229322158224) (lf 7305631311597431685142) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162439)) (node (node (lf 42334217805837) (lf 123151745384492) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 5682272789415183171592) (lf 12282405043) (lf 12282405043)) (node (lf 1144037465621381278) (lf 7305793446681575456800) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 9060515864)) (node (node (lf 10182728842672787832836) (lf 139650057142324) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115691389089) (lf 936823496263729160) (lf 106115691389089) (lf 106115691389089)) (node (lf 1957999) (lf 999917876880851032) (lf 1957999) (lf 1957999)) (lf 1116998269764829248)) (node (node (lf 4228128799) (lf 15033303136) (lf 4228128799) (lf 4228128799)) (node (lf 114912455614661) (lf 828744804740546580) (lf 114912455614661) (lf 114912455614661)) (lf 3260681) (lf 12214255640))) (node (node (node (lf 1597603) (lf 119857237032988) (lf 1597603) (lf 1597603)) (node (lf 101166882275492) (lf 108860778528776) (lf 101166882275492) (lf 101166882275492)) (node (lf 52232775721031) (lf 7305658333195195957270) (lf 52232775721031) (lf 52232775721031)) (lf 3162463)) (node (node (lf 1695889) (lf 139653412601900) (lf 1695889) (lf 1695889)) (node (lf 99517749035156) (lf 6125012661583527231496) (lf 99517749035156) (lf 99517749035156)) (node (lf 1013431976446263456) (lf 7305703376888051138596) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 85770967580700)) (node (node (lf 86871553228934) (lf 1035927976699150390) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161600707) (lf 828744804203675660) (lf 14161600707) (lf 14161600707)) (node (lf 1657386792259289136) (lf 936856481612562500) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 9060614230)) (node (node (lf 1318945) (lf 119859653148736) (lf 1318945) (lf 1318945)) (node (lf 13893198019) (lf 7674566191972782178324) (lf 13893198019) (lf 13893198019)) (lf 3162391) (lf 139650862153752))) (node (node (node (lf 11074117765) (lf 1116978477548830748) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 91270202834976) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287234073) (lf 7969849206241004863510) (lf 53332287234073) (lf 53332287234073)) (lf 3457383)) (node (node (lf 3288473609) (lf 12080414772) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 7969714090555602108424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1612349146718330918) (lf 891803992664358950) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 12214919222)) (node (node (lf 10330573015638421454856) (lf 12885721152) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 98530627489893313900199942) (lf 6494001588452941152268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 206716307046488) (lf 1071971067906293840) (lf 206716307046488) (lf 206716307046488)) (lf 139654620831864)) (node (node (lf 123708011454621) (lf 1117002666804543560) (lf 123708011454621) (lf 123708011454621)) (node (lf 5302214727) (lf 7674611227969055965204) (lf 5302214727) (lf 5302214727)) (lf 3162407) (lf 123151745466392))) (node (node (node (lf 79791760533807327459983364) (lf 622636) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452199) (lf 15972810856) (lf 11745452199) (lf 11745452199)) (node (lf 120410617757850) (lf 855785094605422618) (lf 120410617757850) (lf 120410617757850)) (lf 3219847)) (node (node (lf 1543675923) (lf 900818889037381684) (lf 1543675923) (lf 1543675923)) (node (lf 1432179319744348190) (lf 972878683709308936) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 57731273498697) (lf 936853188446388286) (lf 57731273498697) (lf 57731273498697)) (lf 13422911560)) (node (node (lf 15944730714125) (lf 16643981388) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874311) (lf 882806691430170636) (lf 57729796874311) (lf 57729796874311)) (lf 140203706269886) (lf 5100634136)) (node (node (lf 12013854883) (lf 17046569036) (lf 12013854883) (lf 12013854883)) (node (lf 1712209) (lf 891794097059708948) (lf 1712209) (lf 1712209)) (lf 3506485) (lf 136347495825432)))) (node (node (node (node (lf 1106053) (lf 10469900316) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 139653010030688) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728659) (lf 720658410730946582) (lf 1728659) (lf 1728659)) (lf 3342663)) (node (node (lf 86321394720901) (lf 136347495530540) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282388627) (lf 6272568599774962565128) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457315920) (lf 8191246169420499304480) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 136348502523928)) (node (node (lf 99516339626117) (lf 139650057240628) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115624272032) (lf 999873891047030792) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911055) (lf 7305793463174249873470) (lf 16040911055) (lf 16040911055)) (lf 119860190306376)) (node (node (lf 6375596055) (lf 917604) (lf 6375596055) (lf 6375596055)) (node (lf 114912455614601) (lf 8191029990041315360788) (lf 114912455614601) (lf 114912455614601)) (lf 3260685) (lf 622616))) (node (node (node (lf 2483101701) (lf 85768618557468) (lf 2483101701) (lf 2483101701)) (node (lf 101166882259080) (lf 9396092940) (lf 101166882259080) (lf 101166882259080)) (node (lf 1540282755513507910) (lf 7305703369191469744150) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3375457)) (node (node (lf 1302663) (lf 100067638165556) (lf 1302663) (lf 1302663)) (node (lf 170428463505446) (lf 7305604282303086018568) (lf 170428463505446) (lf 170428463505446)) (node (lf 15504007331) (lf 891802893152731172) (lf 15504007331) (lf 15504007331)) (lf 109960223064108)) (node (node (lf 18143619768341) (lf 8486511180285328752694) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 675616916899020812) (lf 1613893) (lf 1613893)) (node (lf 1859795) (lf 909835983359918150) (lf 1859795) (lf 1859795)) (lf 14630871152)) (node (node (lf 53330676293661) (lf 1144037463540105280) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388921925) (lf 6125057704176870785044) (lf 44535388921925) (lf 44535388921925)) (lf 3490073) (lf 1008916274136809496))) (node (node (node (lf 13221798021) (lf 119858847449132) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 10738270240) (lf 3288719399) (lf 3288719399)) (node (lf 12691900407449987383320) (lf 7674737329858134196246) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3457393)) (node (node (lf 9731940489) (lf 17047126068) (lf 9731940489) (lf 9731940489)) (node (lf 136901614297269) (lf 7969732104954111623176) (lf 136901614297269) (lf 136901614297269)) (node (lf 127008828350631) (lf 972868785957175334) (lf 127008828350631) (lf 127008828350631)) (lf 100064618446902)) (node (node (lf 1270031589472165898) (lf 13422395464) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 127007486173379) (lf 8781397853597086302220) (lf 127007486173379) (lf 127007486173379)) (lf 136905775325369) (lf 10469212184)) (node (node (lf 1008911880453079196) (lf 139651399417928) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7449731143) (lf 792714905257377812) (lf 7449731143) (lf 7449731143)) (lf 3162411) (lf 17046355992))) (node (node (node (lf 13490069641) (lf 819244) (lf 13490069641) (lf 13490069641)) (node (lf 16040452263) (lf 5682263782215928414216) (lf 16040452263) (lf 16040452263)) (node (lf 12913153249393488019486) (lf 8191102054232423186464) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 1105931)) (node (node (lf 10403094675) (lf 98963563315252) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117039) (lf 7305793433487435923464) (lf 140200686117039) (lf 140200686117039)) (node (lf 66528037642341) (lf 909834889216999492) (lf 66528037642341) (lf 66528037642341)) (lf 1106020)) (node (node (lf 1279038238836817932) (lf 819286) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259986953) (lf 101164465848332) (lf 57729259986953) (lf 57729259986953)) (lf 3227907) (lf 6711246872)) (node (node (lf 8338730055520019054755) (lf 123152013983830) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192781) (lf 972858890352525332) (lf 62128917192781) (lf 62128917192781)) (lf 3424567) (lf 85768618213404)))) (node (node (node (node (lf 1597573) (lf 864776897073512476) (lf 1597573) (lf 1597573)) (node (lf 11208532105) (lf 136347495825508) (lf 11208532105) (lf 11208532105)) (node (lf 14564352149) (lf 7305649325995941199894) (lf 14564352149) (lf 14564352149)) (lf 3391821)) (node (node (lf 85771370446980) (lf 7516897324) (lf 85771370446980) (lf 85771370446980)) (node (lf 20669964308) (lf 7231799291609604079624) (lf 20669964308) (lf 20669964308)) (node (lf 1585320401054597152) (lf 972865487422292000) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 819740903148535836)) (node (node (lf 810733704834072708) (lf 12214632502) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1597507) (lf 6272559594774731063308) (lf 1597507) (lf 1597507)) (node (lf 140203773452495) (lf 891817186803892286) (lf 140203773452495) (lf 140203773452495)) (lf 109960223391816)) (node (node (lf 12819112095) (lf 136354877866086) (lf 12819112095) (lf 12819112095)) (node (lf 119310502109321) (lf 7305604288900155785236) (lf 119310502109321) (lf 119310502109321)) (lf 3211535) (lf 819224))) (node (node (node (lf 4630618117) (lf 1008892085149630492) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 114359142055956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1777753) (lf 8781442895090918227990) (lf 1777753) (lf 1777753)) (lf 3490145)) (node (node (lf 1695903) (lf 819754095744565300) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 8191047997842755108872) (lf 105015777091763) (lf 105015777091763)) (node (lf 195720049893412) (lf 101166210678822) (lf 195720049893412) (lf 195720049893412)) (lf 12080701492)) (node (node (lf 48930482233367) (lf 1144040761403949110) (lf 48930482233367) (lf 48930482233367)) (node (lf 55530505150469) (lf 6272631652368769122316) (lf 55530505150469) (lf 55530505150469)) (node (lf 17114800375) (lf 8781587036667273412678) (lf 17114800375) (lf 17114800375)) (lf 9060614244)) (node (node (lf 87046200935750735069642768) (lf 139650862547008) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1495239061920104516) (lf 7453223277486374420500) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3391773) (lf 1117002666804314136))) (node (node (node (lf 319495) (lf 12214255660) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 13154844740) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930377) (lf 8781541974282720559126) (lf 136904298930377) (lf 136904298930377)) (lf 3375481)) (node (node (lf 10805715081) (lf 864790091213045812) (lf 10805715081) (lf 10805715081)) (node (lf 12953526453) (lf 7969759126551875895304) (lf 12953526453) (lf 12953526453)) (node (lf 135805189808295) (lf 7969786166841337839658) (lf 135805189808295) (lf 135805189808295)) (lf 1035927978913873974)) (node (node (lf 120407194820755) (lf 13422592072) (lf 120407194820755) (lf 120407194820755)) (node (lf 1035941177416278150) (lf 7674611223571009454092) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16711876792) (lf 1008892084880637976)) (node (node (lf 2617548835) (lf 17047437388) (lf 2617548835) (lf 2617548835)) (node (lf 14966989007) (lf 936849887495585812) (lf 14966989007) (lf 14966989007)) (lf 3178801) (lf 123152819290136))) (node (node (node (lf 352267) (lf 2080812) (lf 352267) (lf 352267)) (node (lf 62126769446957) (lf 828743704423596040) (lf 62126769446957) (lf 62126769446957)) (node (lf 140202833862875) (lf 855785095008075808) (lf 140202833862875) (lf 140202833862875)) (lf 100064618266648)) (node (node (lf 14161207443) (lf 98963563397172) (lf 14161207443) (lf 14161207443)) (node (lf 1144019871287591070) (lf 882780300735184904) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13282196226605860044872) (lf 972886383511928902) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 16644104312)) (node (node (lf 720662262378037388) (lf 2080854) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57730333745221) (lf 8781541968785162420236) (lf 57730333745221) (lf 57730333745221)) (lf 3326211) (lf 17046011928)) (node (node (lf 55528894341157) (lf 126450683117654) (lf 55528894341157) (lf 55528894341157)) (node (lf 101553901350691461298487312) (lf 7305604289999667413014) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3309887) (lf 98966515908636))))) (node (node (node (node (node (lf 286725) (lf 981884784794320924) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 17046569046) (lf 1368103) (lf 1368103)) (node (lf 1008921229322158224) (lf 6493974572352735019030) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3506497)) (node (node (lf 1663115) (lf 1117002666804314156) (lf 1663115) (lf 1663115)) (node (lf 12953460911) (lf 8191020976244990836744) (lf 12953460911) (lf 12953460911)) (node (lf 140202699612319) (lf 999900283084193824) (lf 140202699612319) (lf 140202699612319)) (lf 14630838296)) (node (node (lf 29138736029715) (lf 1008905280094470196) (lf 29138736029715) (lf 29138736029715)) (node (lf 175926223028256) (lf 7969903241739952013320) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040878283) (lf 999913478834339920) (lf 16040878283) (lf 16040878283)) (lf 105562176667712)) (node (node (lf 1302559) (lf 2080986) (lf 1302559) (lf 1302559)) (node (lf 57729796874249) (lf 5682272796012252938260) (lf 57729796874249) (lf 57729796874249)) (lf 3178761) (lf 98961818288152))) (node (node (node (lf 1597579) (lf 8486403079600620503068) (lf 1597579) (lf 1597579)) (node (lf 12416491657) (lf 81372987424776) (lf 12416491657) (lf 12416491657)) (node (lf 118761350267028) (lf 6272640665065582018582) (lf 118761350267028) (lf 118761350267028)) (lf 3424599)) (node (node (lf 1187975) (lf 1117015860944044076) (lf 1187975) (lf 1187975)) (node (lf 101716973625493) (lf 8191029983444245594120) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709958062288) (lf 7674611236765148987428) (lf 123709958062288) (lf 123709958062288)) (lf 1008892084880637963)) (node (node (lf 47832446984211) (lf 864791191529979958) (lf 47832446984211) (lf 47832446984211)) (node (lf 14161584323) (lf 6124994649384040972300) (lf 14161584323) (lf 14161584323)) (node (lf 62129856716849) (lf 8191246189211708604484) (lf 62129856716849) (lf 62129856716849)) (lf 123154362794070)) (node (node (lf 12819095703) (lf 1116998268757835840) (lf 12819095703) (lf 12819095703)) (node (lf 972891882211819656) (lf 6125039689778361270292) (lf 972891882211819656) (lf 972891882211819656)) (lf 3522835) (lf 119859652853784))) (node (node (node (lf 11074084997) (lf 85769423978524) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 114359276273686) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106505241) (lf 972878684648833046) (lf 48934106505241) (lf 48934106505241)) (lf 3506533)) (node (node (lf 3288473613) (lf 12080300084) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 7231844327605877866504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61029942616103) (lf 7674737338654227218470) (lf 61029942616103) (lf 61029942616103)) (lf 1116991672695062580)) (node (node (lf 48930482233353) (lf 12885606464) (lf 48930482233353) (lf 48930482233353)) (node (lf 56630687899719) (lf 7969732107153134878732) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781943) (lf 8781650087062056714310) (lf 16577781943) (lf 16577781943)) (lf 139653412872294)) (node (node (lf 123708011454623) (lf 9150593976835685220424) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436465223) (lf 8781397857995132813332) (lf 5436465223) (lf 5436465223)) (lf 3277089) (lf 7516815384))) (node (node (node (lf 1630343) (lf 139650190983212) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 13288407110) (lf 11879702695) (lf 11879702695)) (node (lf 122060489244874) (lf 8781623039076013375510) (lf 122060489244874) (lf 122060489244874)) (lf 3506553)) (node (node (lf 14027202705) (lf 900818887292551220) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 882806691161735176) (lf 1564735) (lf 1564735)) (node (lf 1108016365720617126) (lf 7969885249331675054128) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 13422362631)) (node (node (lf 981871590588432522) (lf 1785932) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 57729259987013) (lf 7969786150348663422988) (lf 57729259987013) (lf 57729259987013)) (lf 140204243271902) (lf 100059182366744)) (node (node (lf 12013838499) (lf 126451354222668) (lf 12013838499) (lf 12013838499)) (node (lf 14966972615) (lf 7674737328758622568468) (lf 14966972615) (lf 14966972615)) (lf 3391797) (lf 17046470680)))) (node (node (node (node (lf 286739) (lf 14631010332) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 17047437412) (lf 15503515811) (lf 15503515811)) (node (lf 123159329702032) (lf 7674566193072293806102) (lf 123159329702032) (lf 123159329702032)) (lf 3211591)) (node (node (lf 80999653353768227677749252) (lf 6711509036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 5903633718300100444168) (lf 12148170915) (lf 12148170915)) (node (lf 1144036915530023070) (lf 882793494874718240) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 126452897726488)) (node (node (lf 99516339626131) (lf 1035926877858742324) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115691323553) (lf 8191327221019652587528) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856897103) (lf 118759604682840) (lf 62129856897103) (lf 62129856897103)) (lf 139650862735424)) (node (node (lf 6375612447) (lf 136354475212896) (lf 6375612447) (lf 6375612447)) (node (lf 119310502125765) (lf 7305586274501646270484) (lf 119310502125765) (lf 119310502125765)) (lf 3293449) (lf 100060658843672))) (node (node (node (lf 7158066364012550996100) (lf 85768618475548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96768164659336) (lf 9127657480) (lf 96768164659336) (lf 96768164659336)) (node (lf 52232775720983) (lf 747680008495218710) (lf 52232775720983) (lf 52232775720983)) (lf 3277151)) (node (node (lf 1302667) (lf 136347495825452) (lf 1302667) (lf 1302667)) (node (lf 101167217803412) (lf 6272586614173472079880) (lf 101167217803412) (lf 101167217803412)) (node (lf 123709555343520) (lf 7674638258362913259556) (lf 123709555343520) (lf 123709555343520)) (lf 1116978478555529244)) (node (node (lf 100065692762246) (lf 1008926175513018422) (lf 100065692762246) (lf 100065692762246)) (node (lf 15235342531) (lf 7305586270103599759372) (lf 15235342531) (lf 15235342531)) (node (lf 2023651) (lf 972885278631592004) (lf 2023651) (lf 2023651)) (lf 136348502523990)) (node (node (lf 18144022470681) (lf 119859653247040) (lf 18144022470681) (lf 18144022470681)) (node (lf 14698537163) (lf 7969714097152671875092) (lf 14698537163) (lf 14698537163)) (lf 3293463) (lf 109956263641112))) (node (node (node (lf 13221601413) (lf 139648446627868) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458380) (lf 12349341728) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 66526963769369) (lf 855766399552307222) (lf 66526963769369) (lf 66526963769369)) (lf 3342697)) (node (node (lf 5435957257) (lf 126455917625396) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 8191075019440519381000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1612345848116068390) (lf 936839988938145830) (lf 1612345848116068390) (lf 1612345848116068390)) (lf 12214255627)) (node (node (lf 10330573015638421438472) (lf 12885819456) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 98531217785703672605851654) (lf 7305658327697637818380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 25233924200) (lf 1071975465952804952) (lf 25233924200) (lf 25233924200)) (lf 85764859985944)) (node (node (lf 123708011454609) (lf 1035937872975020104) (lf 123708011454609) (lf 123708011454609)) (node (lf 6375989323) (lf 765693307493105684) (lf 6375989323) (lf 6375989323)) (lf 3211559) (lf 6711590936))) (node (node (node (lf 9740205138888510980100) (lf 704556) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 5903588682303826657288) (lf 12819226795) (lf 12819226795)) (node (lf 1826911) (lf 972862188887408666) (lf 1826911) (lf 1826911)) (lf 3416479)) (node (node (lf 1812111379) (lf 9150485879449511854132) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372719) (lf 999900281473581064) (lf 106115691372719) (lf 106115691372719)) (node (lf 66528037642343) (lf 972881985465417790) (lf 66528037642343) (lf 66528037642343)) (lf 1106006)) (node (node (lf 18143888187405) (lf 2080844) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453641) (lf 909828289194442764) (lf 44535120453641) (lf 44535120453641)) (lf 3162371) (lf 5771722776)) (node (node (lf 15235080355) (lf 139654620708940) (lf 15235080355) (lf 15235080355)) (node (lf 53331750412365) (lf 8781541973183208931348) (lf 53331750412365) (lf 53331750412365)) (lf 3522869) (lf 17046568984)))) (node (node (node (node (lf 1138821) (lf 136349911810076) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 126451354222692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 8781370837496880168982) (lf 14698569923) (lf 14698569923)) (lf 3408201)) (node (node (lf 702640716170477700) (lf 17046274092) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 819754100241744018) (lf 6493929528659879837704) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1585320401457315872) (lf 891800694129475616) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 17046757400)) (node (node (lf 10537312389) (lf 1144050656874528820) (lf 10537312389) (lf 10537312389)) (node (lf 106115624206496) (lf 5534689831825006821388) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911023) (lf 7674728344649111994430) (lf 16040911023) (lf 16040911023)) (lf 1008916276754251848)) (node (node (lf 6375858207) (lf 16643981412) (lf 6375858207) (lf 6375858207)) (node (lf 119310502125705) (lf 675621314945531924) (lf 119310502125705) (lf 119310502125705)) (lf 3293453) (lf 704536))) (node (node (node (lf 4630585349) (lf 1116978477548617756) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 82473304375316) (lf 1400875) (lf 1400875)) (node (lf 1540282755513507862) (lf 7674638250666331865110) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3408225)) (node (node (lf 1433735) (lf 7084369478396991160372) (lf 1433735) (lf 1433735)) (node (lf 170428463505430) (lf 7453178234893030866952) (lf 170428463505430) (lf 170428463505430)) (node (lf 1859779) (lf 936849888703545382) (lf 1859779) (lf 1859779)) (lf 126452897726508)) (node (node (lf 13745439023113) (lf 100063075139638) (lf 13745439023113) (lf 13745439023113)) (node (lf 55530236715075) (lf 8781325796003048243212) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859763) (lf 7969930297422576746566) (lf 1859763) (lf 1859763)) (lf 136354072682616)) (node (node (lf 35736342700049) (lf 1035933474257403968) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535388921869) (lf 6272631656766815633428) (lf 44535388921869) (lf 44535388921869)) (lf 3522841) (lf 109957874253848))) (node (node (node (lf 1105927) (lf 98962757812268) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 11006705700) (lf 4228259887) (lf 4228259887)) (node (lf 15101272265) (lf 7969885235038023893014) (lf 15101272265) (lf 15101272265)) (lf 3482023)) (node (node (lf 10805715085) (lf 864790089602433076) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 6494001586253917896712) (lf 12953526455) (lf 12953526455)) (node (lf 135805726941383) (lf 999890383721447462) (lf 135805726941383) (lf 135805726941383)) (lf 100064618528822)) (node (node (lf 1270031589404983306) (lf 13422477384) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 927851487757353094) (lf 6494019602851450667020) (lf 927851487757353094) (lf 927851487757353094)) (lf 16712122584) (lf 900805692213133336)) (node (node (lf 1008911880453079184) (lf 6711590988) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449862223) (lf 8781442893991406600212) (lf 7449862223) (lf 7449862223)) (lf 3195179) (lf 14630551576))) (node (node (node (lf 900799099506311300) (lf 15435874348) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 5903624711100845686792) (lf 16040583343) (lf 16040583343)) (node (lf 1576312652513787934) (lf 747685506053357600) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 17046757387)) (node (node (lf 12013707411) (lf 139650056945716) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117023) (lf 7674728314962298044424) (lf 140200686117023) (lf 140200686117023)) (node (lf 62129454227529) (lf 936856486981271620) (lf 62129454227529) (lf 62129454227529)) (lf 15436144742)) (node (node (lf 88521223397525) (lf 15435874390) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933703852101) (lf 882782499758440460) (lf 48933703852101) (lf 48933703852101)) (lf 3260675) (lf 126450682658840)) (node (node (lf 1351717) (lf 123152819290198) (lf 1351717) (lf 1351717)) (node (lf 53331750395921) (lf 999880488116797460) (lf 53331750395921) (lf 53331750395921)) (lf 3522871) (lf 85769423519772)))) (node (node (node (node (lf 1204359) (lf 9150449837458353291292) (lf 1204359) (lf 1204359)) (node (lf 12416589991) (lf 17046569060) (lf 12416589991) (lf 12416589991)) (node (lf 14161584277) (lf 7674584207470803320854) (lf 14161584277) (lf 14161584277)) (lf 3457357)) (node (node (lf 385055) (lf 136347495612460) (lf 385055) (lf 385055)) (node (lf 169328347742228) (lf 7305586267904576503816) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025179345) (lf 8781623044573571514400) (lf 123710025179345) (lf 123710025179345)) (lf 10470088732)) (node (node (lf 1237015) (lf 12214730806) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 6493920523659648335884) (lf 4765294659) (lf 4765294659)) (node (lf 140203773452463) (lf 936853183077679166) (lf 140203773452463) (lf 140203773452463)) (lf 1117002667811340360)) (node (node (lf 14966595743) (lf 17047535718) (lf 14966595743) (lf 14966595743)) (node (lf 119311039013001) (lf 7674539170375017906196) (lf 119311039013001) (lf 119311039013001)) (lf 3244303) (lf 15435874328))) (node (node (node (lf 2483200005) (lf 8486511165991677591580) (lf 2483200005) (lf 2483200005)) (node (lf 1342096881098178570) (lf 84672461881366) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 53332287348809) (lf 855785094336987158) (lf 53332287348809) (lf 53332287348809)) (lf 3514795)) (node (node (lf 1695919) (lf 1144014372990271540) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 693629116385280008) (lf 105015777091735) (lf 105015777091735)) (node (lf 195719848296484) (lf 1071957877524906022) (lf 195719848296484) (lf 195719848296484)) (lf 864790093561856052)) (node (node (lf 48929945346057) (lf 1116992771199991862) (lf 48929945346057) (lf 48929945346057)) (node (lf 13490495683) (lf 6493992581253686394892) (lf 13490495683) (lf 13490495683)) (node (lf 16712130791) (lf 8191327255104513048646) (lf 16712130791) (lf 16712130791)) (lf 136348502524004)) (node (node (lf 87046201075363972919820304) (lf 1117002666804346952) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1495239061920104460) (lf 7674584206371291693076) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3473693) (lf 139651399090200))) (node (node (node (lf 581639) (lf 100060658843692) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 13289062470) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007624) (lf 8191291199919214952470) (lf 136354476007624) (lf 136354476007624)) (lf 3408249)) (node (node (lf 11879456905) (lf 8486367063997741006900) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184565) (lf 765686710423339016) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108016365720846534) (lf 792726999885283370) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 100064618741814)) (node (node (lf 711654513434574986) (lf 126457259802696) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1035941177349128326) (lf 7969759128750899150860) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140204310388959) (lf 85768618082328)) (node (node (lf 2885984291) (lf 123152819290188) (lf 2885984291) (lf 2885984291)) (node (lf 16040730831) (lf 972878684514615316) (lf 16040730831) (lf 16040730831)) (lf 3211569) (lf 1117015860944044056))) (node (node (node (lf 614411) (lf 105558217064492) (lf 614411) (lf 614411)) (node (lf 62126769446929) (lf 7010429355525432049672) (lf 62126769446929) (lf 62126769446929)) (node (lf 123710025195679) (lf 882806692772347936) (lf 123710025195679) (lf 123710025195679)) (lf 1105944)) (node (node (lf 12013756563) (lf 1116991671688151092) (lf 12013756563) (lf 12013756563)) (node (lf 9371810785588483047582) (lf 7674737322161552801800) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1958091) (lf 999907981276201030) (lf 1958091) (lf 1958091)) (lf 16644137080)) (node (node (lf 87971467575444) (lf 15034171488) (lf 87971467575444) (lf 87971467575444)) (node (lf 48933166948361) (lf 936825695286984716) (lf 48933166948361) (lf 48933166948361)) (lf 3449251) (lf 12080021528)) (node (node (lf 10773348927598900822020) (lf 7517012054) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 101553901350691461298454544) (lf 7969687076654419230742) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3350935) (lf 7084360458003596869660))))) (node (node (node (node (node (lf 548869) (lf 8264961085922410414108) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 123159932862560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912791167120) (lf 828750302432985110) (lf 114912791167120) (lf 114912791167120)) (lf 3522881)) (node (node (lf 1155085) (lf 139651399090220) (lf 1155085) (lf 1155085)) (node (lf 12953460881) (lf 666607518621007880) (lf 12953460881) (lf 12953460881)) (node (lf 1008928926708908190) (lf 101165808025632) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 123154362794008)) (node (node (lf 29139004465171) (lf 1035926877187637300) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926222913568) (lf 7969930263337716285448) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040681643) (lf 114361558171728) (lf 16040681643) (lf 16040681643)) (lf 105562176782400)) (node (node (lf 2214846491) (lf 15033204832) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745161) (lf 5903633724897170210836) (lf 57730333745161) (lf 57730333745161)) (lf 3211529) (lf 1008905279020367896))) (node (node (node (lf 1335443) (lf 9150485866255372320796) (lf 1335443) (lf 1335443)) (node (lf 12416589961) (lf 82472499068936) (lf 12416589961) (lf 12416589961)) (node (lf 14094467220) (lf 6494001593950499291158) (lf 14094467220) (lf 14094467220)) (lf 3490135)) (node (node (lf 1302673) (lf 7517012012) (lf 1302673) (lf 1302673)) (node (lf 101167217918116) (lf 675614717875765256) (lf 101167217918116) (lf 101167217918116)) (node (lf 123709958062240) (lf 7969759141945038684196) (lf 123709958062240) (lf 123709958062240)) (lf 85770967482396)) (node (node (lf 84022336846697872777953286) (lf 1144019870682710070) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 6272568601973985820684) (lf 15235326147) (lf 15235326147)) (node (lf 1657386792662138960) (lf 891820485338775620) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 9060515926)) (node (node (lf 14966579351) (lf 119859653034048) (lf 14966579351) (lf 14966579351)) (node (lf 972891882211803272) (lf 828750302298767380) (lf 972891882211803272) (lf 972891882211803272)) (lf 3195157) (lf 105559827677208))) (node (node (node (lf 13221568645) (lf 139648446529564) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 118757322850326) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882073) (lf 999900282413105174) (lf 66526426882073) (lf 66526426882073)) (lf 3539301)) (node (node (lf 5435957261) (lf 14631206964) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 7305631303900850290696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57731273252903) (lf 7969885243834116915238) (lf 57731273252903) (lf 57731273252903)) (lf 139650057429044)) (node (node (lf 10330573015638421454868) (lf 14631305280) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 56630687883331) (lf 738667311682322444) (lf 56630687883331) (lf 56630687883331)) (node (lf 1144050661371723958) (lf 972891875701358672) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 136348502524016)) (node (node (lf 106113677893777) (lf 1035937872303915080) (lf 106113677893777) (lf 106113677893777)) (node (lf 6376005711) (lf 6494019607249497178132) (lf 6376005711) (lf 6376005711)) (lf 3293473) (lf 136347495530520))) (node (node (node (lf 1122313) (lf 12885426220) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 14496366680) (lf 12819243183) (lf 12819243183)) (node (lf 122060489244826) (lf 999881587628425238) (lf 122060489244826) (lf 122060489244826)) (lf 3539321)) (node (node (lf 7674638256168252833928) (lf 900818888232075316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35738356211759) (lf 891813890416492552) (lf 35738356211759) (lf 35738356211759)) (node (lf 62129454243941) (lf 891809490222497840) (lf 62129454243941) (lf 62129454243941)) (lf 13422878792)) (node (node (lf 1286173) (lf 15033172044) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 792710507210866700) (lf 40136939708425) (lf 40136939708425)) (lf 140204243271870) (lf 360472)) (node (node (lf 15235063971) (lf 1117019159478976588) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 7969885233938512265236) (lf 16040714439) (lf 16040714439)) (lf 3424565) (lf 126451354222616)))) (node (node (node (node (lf 548899) (lf 123155772080156) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 17047437424) (lf 15503581351) (lf 15503581351)) (node (lf 1794259) (lf 7969714098252183502870) (lf 1794259) (lf 1794259)) (lf 3227975)) (node (node (lf 81000833945388945089052676) (lf 126450682921004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 6051207670890045292552) (lf 12148170899) (lf 12148170899)) (node (lf 1843297) (lf 7674737335355692335136) (lf 1843297) (lf 1843297)) (lf 7516389383)) (node (node (lf 10537312403) (lf 1144040761269731380) (lf 10537312403) (lf 10537312403)) (node (lf 106115288670369) (lf 972852293282758664) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856897071) (lf 122058139566174) (lf 62129856897071) (lf 62129856897071)) (lf 109960223096904)) (node (node (lf 6375596059) (lf 17047486560) (lf 6375596059) (lf 6375596059)) (node (lf 110514274869385) (lf 7674521155976508391444) (lf 110514274869385) (lf 110514274869385)) (lf 3326217) (lf 12885426200))) (node (node (node (lf 872488965) (lf 85769423781916) (lf 872488965) (lf 872488965)) (node (lf 101166211170440) (lf 81373255860236) (lf 101166211170440) (lf 101166211170440)) (node (lf 48934106488855) (lf 8781397859094644441110) (lf 48934106488855) (lf 48934106488855)) (lf 3318163)) (node (node (lf 1433739) (lf 17046569004) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 828747002958528520) (lf 1499191) (lf 1499191)) (node (lf 1892579) (lf 7969786163542802956324) (lf 1892579) (lf 1892579)) (lf 100064618266668)) (node (node (lf 100066162565254) (lf 119858982158390) (lf 100066162565254) (lf 100066162565254)) (node (lf 14161633475) (lf 7674521151578461880332) (lf 14161633475) (lf 14161633475)) (node (lf 2023635) (lf 999906876395864132) (lf 2023635) (lf 2023635)) (lf 17046757462)) (node (node (lf 35736342732825) (lf 1008911876358930496) (lf 35736342732825) (lf 35736342732825)) (node (lf 14698504387) (lf 8191075026037589147668) (lf 14698504387) (lf 14698504387)) (lf 3408153) (lf 109956934729752))) (node (node (node (lf 11074183301) (lf 1144050655263916060) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 108862389141536) (lf 1433647) (lf 1433647)) (node (lf 66526426767385) (lf 7305793441184017317910) (lf 66526426767385) (lf 66526426767385)) (lf 3285391)) (node (node (lf 3288604689) (lf 12080513076) (lf 3288604689) (lf 3288604689)) (node (lf 106115288719541) (lf 720650714149552136) (lf 106115288719541) (lf 106115288719541)) (node (lf 131407143526599) (lf 8781587019075087368230) (lf 131407143526599) (lf 131407143526599)) (lf 864791193073483830)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (node (lf 127007083520195) (lf 7674593209172499939340) (lf 127007083520195) (lf 127007083520195)) (node (lf 25233924184) (lf 1071978764487688286) (lf 25233924184) (lf 25233924184)) (lf 810733698323546136)) (node (node (lf 864779649745649808) (lf 9150620998433449492552) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7449731147) (lf 7305703368091958116372) (lf 7449731147) (lf 7449731147)) (lf 3227943) (lf 7516897304))) (node (node (node (lf 9740205143287027277830) (lf 1785900) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040452267) (lf 630578721601978376) (lf 16040452267) (lf 16040452267)) (node (lf 53332690001999) (lf 828753601639006240) (lf 53332690001999) (lf 53332690001999)) (lf 3383707)) (node (node (lf 1234000593027235859) (lf 119858847645748) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 106115691372703) (lf 101164197412872) (lf 106115691372703) (lf 106115691372703)) (node (lf 62129454243913) (lf 104465953521726) (lf 62129454243913) (lf 62129454243913)) (lf 1785995)) (node (node (lf 1279039888305635348) (lf 1785942) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57730333745223) (lf 936849886958714892) (lf 57730333745223) (lf 57730333745223)) (lf 3187075) (lf 14630092824)) (node (node (lf 12013887651) (lf 123159932829782) (lf 12013887651) (lf 12013887651)) (node (lf 53331750395977) (lf 936830093333495828) (lf 53331750395977) (lf 53331750395977)) (lf 3359031) (lf 119857236770844)))) (node (node (node (node (lf 1204357) (lf 17046929436) (lf 1204357) (lf 1204357)) (node (lf 11879637157) (lf 1117019159478976612) (lf 11879637157) (lf 11879637157)) (node (lf 14698569875) (lf 6272631657866327261206) (lf 14698569875) (lf 14698569875)) (lf 3457353)) (node (node (lf 79174300680324) (lf 123151745466412) (lf 79174300680324) (lf 79174300680324)) (node (lf 1482805) (lf 828744803935240200) (lf 1482805) (lf 1482805)) (node (lf 1585320401457250336) (lf 936836690403262496) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 85770967023644)) (node (node (lf 12147990677) (lf 109963377180726) (lf 12147990677) (lf 12147990677)) (node (lf 869299194036617376) (lf 6051198665889813790732) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17114718415) (lf 7674737351848366751806) (lf 17114718415) (lf 17114718415)) (lf 109960223293512)) (node (node (lf 10805829787) (lf 2080868) (lf 10805829787) (lf 10805829787)) (node (lf 119311039013061) (lf 8781325800401094754324) (lf 119311039013061) (lf 119311039013061)) (lf 3326221) (lf 1785880))) (node (node (node (lf 1409392645) (lf 119857237229596) (lf 1409392645) (lf 1409392645)) (node (lf 25841543503907) (lf 84672327663636) (lf 25841543503907) (lf 25841543503907)) (node (lf 1540279456911376406) (lf 7969786155846221561878) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3440993)) (node (node (lf 1695879) (lf 819754093999734836) (lf 1695879) (lf 1695879)) (node (lf 170427993604118) (lf 7674539163777948139528) (lf 170427993604118) (lf 170427993604118)) (node (lf 1859747) (lf 972878685722574886) (lf 1859747) (lf 1859747)) (lf 136348502523948)) (node (node (lf 48929945346069) (lf 139650191360054) (lf 48929945346069) (lf 48929945346069)) (node (lf 55530505150531) (lf 828750301761896460) (lf 55530505150531) (lf 55530505150531)) (node (lf 1728691) (lf 8191291226307494019142) (lf 1728691) (lf 1728691)) (lf 1117015861950873696)) (node (node (lf 53330676293657) (lf 105560633278528) (lf 53330676293657) (lf 53330676293657)) (node (lf 42336231399437) (lf 6493992585651732906004) (lf 42336231399437) (lf 42336231399437)) (lf 3195163) (lf 1035937872303685656))) (node (node (node (lf 73735) (lf 1035926877187244076) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 12349390886) (lf 7449485359) (lf 7449485359)) (node (lf 16711950553) (lf 8191246163922941165590) (lf 16711950553) (lf 16711950553)) (lf 3539313)) (node (node (lf 11879456909) (lf 981890283963154484) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 828753600028393480) (lf 136902151184567) (lf 136902151184567)) (node (lf 135805726941351) (lf 8781650069469870669862) (lf 135805726941351) (lf 135805726941351)) (lf 1008906381149601846)) (node (node (lf 120407194837147) (lf 14631370824) (lf 120407194837147) (lf 120407194837147)) (node (lf 8486430125394151096454) (lf 7305676342096147333132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712122552) (lf 85767007469592)) (node (node (lf 1008911880453062800) (lf 17046356044) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027448523) (lf 882806691967041556) (lf 14027448523) (lf 14027448523)) (lf 3309867) (lf 17047437336))) (node (node (node (lf 106507) (lf 917548) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 6272559592575707807752) (lf 1450033) (lf 1450033)) (node (lf 12913153249393488019486) (lf 7305676353091263610912) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 9060057112)) (node (node (lf 14161191059) (lf 1008905279020646452) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833759) (lf 7969876220142187741192) (lf 140200551833759) (lf 140200551833759)) (node (lf 66527500738633) (lf 107764488405060) (lf 66527500738633) (lf 66527500738633)) (lf 15435874315)) (node (node (lf 88521223397517) (lf 917590) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729796874309) (lf 7674737324360576057356) (lf 57729796874309) (lf 57729796874309)) (lf 3293443) (lf 7516553240)) (node (node (lf 55528357404707) (lf 1117015860944044118) (lf 55528357404707) (lf 55528357404707)) (node (lf 62128917192777) (lf 828747003898052630) (lf 62128917192777) (lf 62128917192777)) (lf 3244351) (lf 139648446070812)))) (node (node (node (node (lf 1335431) (lf 1144019868937879580) (lf 1335431) (lf 1335431)) (node (lf 12416508041) (lf 1117019159479058534) (lf 12416508041) (lf 12416508041)) (node (lf 14564237461) (lf 7969732112650693017622) (lf 14564237461) (lf 14564237461)) (lf 3490125)) (node (node (lf 647199) (lf 17046356012) (lf 647199) (lf 647199)) (node (lf 101716973740197) (lf 7453160220494521352200) (lf 101716973740197) (lf 101716973740197)) (node (lf 123710025179297) (lf 999887085186564128) (lf 123710025179297) (lf 123710025179297)) (lf 900805696441352220)) (node (node (lf 47830433718291) (lf 136351656640566) (lf 47830433718291) (lf 47830433718291)) (node (lf 5033746499) (lf 7305577262904345001996) (lf 5033746499) (lf 5033746499)) (node (lf 1144045712428351662) (lf 8191327250706466537534) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 139651399606344)) (node (node (lf 10671579287) (lf 16643981424) (lf 10671579287) (lf 10671579287)) (node (lf 7969930299079227113608) (lf 7969687075554907602964) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3260687) (lf 917528))) (node (node (node (lf 4630814725) (lf 9150593952646429409308) (lf 4630814725) (lf 4630814725)) (node (lf 1342097980609806346) (lf 87970996813846) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 66526963769431) (lf 882806692101259286) (lf 66526963769431) (lf 66526963769431)) (lf 3539297)) (node (node (lf 7600842271574581133446) (lf 105565196386356) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 6125039683181291503624) (lf 101717107859607) (lf 101717107859607)) (node (lf 1603338648727093284) (lf 7305793449980110340134) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 900818890580885556)) (node (node (lf 18143619751945) (lf 139650191458358) (lf 18143619751945) (lf 18143619751945)) (node (lf 13490495621) (lf 7305649320498383061004) (lf 13490495621) (lf 13490495621)) (node (lf 16712130743) (lf 972886378143219782) (lf 16712130743) (lf 16712130743)) (lf 17046757476)) (node (node (lf 87046201075363972919787536) (lf 1008916274136924232) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1495237412451287052) (lf 8781388850795878055956) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3178785) (lf 14630354968))) (node (node (node (lf 1122439) (lf 119858981683244) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 14497022040) (lf 7449468967) (lf 7449468967)) (node (lf 122610245066955) (lf 936831192845123606) (lf 122610245066955) (lf 122610245066955)) (lf 3424633)) (node (node (lf 14026940553) (lf 864790092018352180) (lf 14026940553) (lf 14026940553)) (node (lf 16711622837) (lf 7969786148149640167432) (lf 16711622837) (lf 16711622837)) (node (lf 1108016365720846502) (lf 101166479114282) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116992772206690358)) (node (node (lf 8043492070650799079562) (lf 13422690376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1646665) (lf 765688909446594572) (lf 1646665) (lf 1646665)) (lf 140204310388927) (lf 85769423388696)) (node (node (lf 2886000675) (lf 126450683117644) (lf 2886000675) (lf 2886000675)) (node (lf 13893198023) (lf 101165002719252) (lf 13893198023) (lf 13893198023)) (lf 3309873) (lf 139653009899544))) (node (node (node (lf 1155211) (lf 105559827677228) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681342992) (lf 7305577260705321746440) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 140202833862863) (lf 891813892027105312) (lf 140202833862863) (lf 140202833862863)) (lf 105562176487448)) (node (node (lf 14161240211) (lf 139650057027636) (lf 14161240211) (lf 14161240211)) (node (lf 1144019320927797406) (lf 7969885227341442498568) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1958059) (lf 108864000032838) (lf 1958059) (lf 1958059)) (lf 2080903)) (node (node (lf 87971467575436) (lf 1785956) (lf 87971467575436) (lf 87971467575436)) (node (lf 57729259970569) (lf 8781587004781436207116) (lf 57729259970569) (lf 57729259970569)) (lf 3482023) (lf 864790088797028376)) (node (node (lf 12148056227) (lf 17046470742) (lf 12148056227) (lf 12148056227)) (node (lf 123709085573321) (lf 693636812966674454) (lf 123709085573321) (lf 123709085573321)) (lf 3375425) (lf 810733699934355484))))) (node (node (node (node (node (lf 286731) (lf 105563585773596) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 139653010899040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123159329751184) (lf 7010483406417541988374) (lf 123159329751184) (lf 123159329751184)) (lf 3547567)) (node (node (lf 42333143965709) (lf 5771984940) (lf 42333143965709) (lf 42333143965709)) (node (lf 105564995960976) (lf 8781316786604770230280) (lf 105564995960976) (lf 105564995960976)) (node (lf 9371954918371161129118) (lf 855771897110446112) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 6711083015)) (node (node (lf 29139004497941) (lf 98963563511860) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115691389105) (lf 8191291192222633558024) (lf 106115691389105) (lf 106115691389105)) (node (lf 130857051963562) (lf 1071971072872398928) (lf 130857051963562) (lf 130857051963562)) (lf 105562176880704)) (node (node (lf 2214846487) (lf 126458870415456) (lf 2214846487) (lf 2214846487)) (node (lf 99135754527527676485877828) (lf 6051207677487115059220) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 3227913) (lf 98962757812248))) (node (node (node (lf 1597587) (lf 1144024266984456220) (lf 1597587) (lf 1597587)) (node (lf 828759099600830600) (lf 87970057289736) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14497120404) (lf 828753600967917590) (lf 14497120404) (lf 14497120404)) (lf 3227993)) (node (node (lf 1433745) (lf 126451354222636) (lf 1433745) (lf 1433745)) (node (lf 101167217918100) (lf 8781325793804024987656) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709957996704) (lf 765702103586127908) (lf 123709957996704) (lf 123709957996704)) (lf 1035913685262712860)) (node (node (lf 819742003734659206) (lf 139650191163446) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624729795) (lf 6493929530858903093260) (lf 13624729795) (lf 13624729795)) (node (lf 1657386792662138928) (lf 7969930296323065118788) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 126452897726550)) (node (node (lf 14966841503) (lf 1008926176184107072) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 7305631310497920057364) (lf 1663051) (lf 1663051)) (lf 3227925) (lf 1116998268757737496))) (node (node (node (lf 10000375941) (lf 1035913683719208988) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 10067181590) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769417) (lf 101165136936982) (lf 66526963769417) (lf 66526963769417)) (lf 3359079)) (node (node (lf 2214731785) (lf 123157382692916) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 7674566185375712411656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61029808136231) (lf 8191246172719034187814) (lf 61029808136231) (lf 61029808136231)) (lf 12214255623)) (node (node (lf 10330573011789929414664) (lf 123158187999296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 56630687948871) (lf 6272640659568023879692) (lf 56630687948871) (lf 56630687948871)) (node (lf 2039929) (lf 999913473465630800) (lf 2039929) (lf 2039929)) (lf 17046757488)) (node (node (lf 123705863938193) (lf 109958679789640) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449747535) (lf 7453250299084138692628) (lf 7449747535) (lf 7449747535)) (lf 3195173) (lf 17046274072))) (node (node (node (lf 9739988966106397196292) (lf 13422362668) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040468655) (lf 14899019870) (lf 16040468655) (lf 16040468655)) (node (lf 122060489179290) (lf 1071939182069088278) (lf 122060489179290) (lf 122060489179290)) (lf 3187075)) (node (node (lf 1204243) (lf 8486403092794760036404) (lf 1204243) (lf 1204243)) (node (lf 35738356211743) (lf 936849886690279432) (lf 35738356211743) (lf 35738356211743)) (node (lf 66527500755045) (lf 972874283515314224) (lf 66527500755045) (lf 66527500755045)) (lf 13422362635)) (node (node (lf 18143888236557) (lf 917580) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852103) (lf 8781442889593360089100) (lf 48933703852103) (lf 48933703852103)) (lf 140204243140798) (lf 109955994976280)) (node (node (lf 11476983971) (lf 136347495825484) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 8191246162823429537812) (lf 16040845519) (lf 16040845519)) (lf 3473717) (lf 139653412601880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469802012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 139653009932384) (lf 15503646887) (lf 15503646887)) (node (lf 1728707) (lf 8191075027137100775446) (lf 1728707) (lf 1728707)) (lf 3293511)) (node (node (lf 81000834017446539126980612) (lf 7516815404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 6124994647185017716744) (lf 12282388643) (lf 12282388643)) (node (lf 53332689952801) (lf 7969885240535582031904) (lf 53332689952801) (lf 53332689952801)) (lf 9060614168)) (node (node (lf 12147925139) (lf 1116991671688364084) (lf 12147925139) (lf 12147925139)) (node (lf 106115624272048) (lf 8781623031379431981064) (lf 106115624272048) (lf 106115624272048)) (node (lf 17114718439) (lf 130854232637544) (lf 17114718439) (lf 17114718439)) (lf 109960223178824)) (node (node (lf 4228112407) (lf 15435874404) (lf 4228112407) (lf 4228112407)) (node (lf 119311039013063) (lf 7969669061156398088212) (lf 119311039013063) (lf 119311039013063)) (lf 3195149) (lf 13422362648))) (node (node (node (lf 1409359877) (lf 1008892084881113116) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275464) (lf 87970325725196) (lf 101166882275464) (lf 101166882275464)) (node (lf 52232641372183) (lf 6494019608349008805910) (lf 52232641372183) (lf 52232641372183)) (lf 3342687)) (node (node (lf 1695883) (lf 139654620708908) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 7010456377123196321800) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007363) (lf 792723701350400036) (lf 15504007363) (lf 15504007363)) (lf 1105964)) (node (node (lf 819742003734659206) (lf 139652607950902) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8338874188302428700867) (lf 7969669056758351577100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2023603) (lf 7969903275824812474438) (lf 2023603) (lf 2023603)) (lf 126458468032614)) (node (node (lf 53328528777241) (lf 9150593972437638709312) (lf 53328528777241) (lf 53328528777241)) (node (lf 981897982089117834) (lf 720657311219318804) (lf 981897982089117834) (lf 981897982089117834)) (lf 3424537) (lf 119860189790232))) (node (node (node (lf 13221666949) (lf 12080021548) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 114359947362336) (lf 3288719403) (lf 3288719403)) (node (lf 12691792317210438467608) (lf 882787997316579350) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3441009)) (node (node (lf 5436219409) (lf 136351522422836) (lf 5436219409) (lf 5436219409)) (node (lf 12416639157) (lf 8781370829800298774536) (lf 12416639157) (lf 12416639157)) (node (lf 131407143526567) (lf 8191327237512327004198) (lf 131407143526567) (lf 131407143526567)) (lf 900819990092513334)) (node (node (lf 10404098780955983101962) (lf 17047224384) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 127007486189767) (lf 747674510937079820) (lf 127007486189767) (lf 127007486189767)) (lf 206716307046488) (lf 819740897712504856)) (node (node (lf 1008894837821505680) (lf 1117002666804641864) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6375989319) (lf 7674638249566820237332) (lf 6375989319) (lf 6375989319)) (lf 3309863) (lf 136347495612440))) (node (node (node (lf 9731907717) (lf 15033172012) (lf 9731907717) (lf 9731907717)) (node (lf 12819226791) (lf 5534689829625983565832) (lf 12819226791) (lf 12819226791)) (node (lf 53332690001951) (lf 7305658338692754096160) (lf 53332690001951) (lf 53332690001951)) (lf 9059893259)) (node (node (lf 10134659219) (lf 98962758008884) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117047) (lf 7969849198544423469064) (lf 140200686117047) (lf 140200686117047)) (node (lf 66527500755017) (lf 891820490707484740) (lf 66527500755017) (lf 66527500755017)) (lf 15033491552)) (node (node (lf 1279039888305635340) (lf 15033172054) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 48933166964745) (lf 972878683977744396) (lf 48933166964745) (lf 48933166964745)) (lf 3195139) (lf 123151745122328)) (node (node (lf 15235113123) (lf 14630551638) (lf 15235113123) (lf 15235113123)) (node (lf 62127843418185) (lf 8781587009179482718228) (lf 62127843418185) (lf 62127843418185)) (lf 3408183) (lf 1008892084880769052)))) (node (node (node (node (lf 1335429) (lf 981890282352541724) (lf 1335429) (lf 1335429)) (node (lf 12416508069) (lf 139653412601956) (lf 12416508069) (lf 12416508069)) (node (lf 14564352197) (lf 6493992586751244533782) (lf 14564352197) (lf 14564352197)) (lf 3490121)) (node (node (lf 85771571798154) (lf 6711590956) (lf 85771571798154) (lf 85771571798154)) (node (lf 20669964324) (lf 7010438362724686807048) (lf 20669964324) (lf 20669964324)) (node (lf 12986944728738332016672) (lf 8191327234213792120864) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 85771235459100)) (node (node (lf 12147925125) (lf 123157516910646) (lf 12147925125) (lf 12147925125)) (node (lf 106115221553312) (lf 6124985642184786214924) (lf 106115221553312) (lf 106115221553312)) (node (lf 17114718383) (lf 8191246185913173721150) (lf 17114718383) (lf 17114718383)) (lf 1035937874518523976)) (node (node (lf 10805829783) (lf 15435956326) (lf 10805829783) (lf 10805829783)) (node (lf 114912455598217) (lf 828747003763834900) (lf 114912455598217) (lf 114912455598217)) (lf 3162383) (lf 15033171992))) (node (node (node (lf 2483134469) (lf 139652607737884) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 108861583835156) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12617996333166656798742) (lf 792716004769005590) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3473761)) (node (node (lf 1433759) (lf 8264961099116549947444) (lf 1433759) (lf 1433759)) (node (lf 1396149973036613654) (lf 7969687068957837836296) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 195720049893444) (lf 999900283486847014) (lf 195720049893444) (lf 195720049893444)) (lf 819754097288069172)) (node (node (lf 18143619768329) (lf 1035927977370370102) (lf 18143619768329) (lf 18143619768329)) (node (lf 55530505183301) (lf 6125057699778824273932) (lf 55530505183301) (lf 55530505183301)) (node (lf 135255098540210) (lf 936857581124190278) (lf 135255098540210) (lf 135255098540210)) (lf 126452897726564)) (node (node (lf 87045020344130017658339344) (lf 1035933474928508992) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535388872717) (lf 7305649324896429572116) (lf 44535388872717) (lf 44535388872717)) (lf 3277083) (lf 109958679560216))) (node (node (node (lf 188423) (lf 98963563118636) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 11812012080) (lf 3154468903) (lf 3154468903)) (node (lf 16711885001) (lf 891795196571336726) (lf 16711885001) (lf 16711885001)) (lf 3252619)) (node (node (lf 14026940557) (lf 8265006135112823734324) (lf 14026940557) (lf 14026940557)) (node (lf 16711622839) (lf 7969741112153366380552) (lf 16711622839) (lf 16711622839)) (node (lf 131407143297191) (lf 7305703380186586021930) (lf 131407143297191) (lf 131407143297191)) (lf 100064618643510)) (node (node (lf 120407060603027) (lf 123158724870216) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035937878814244998) (lf 7453250294686092181516) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 136905708208312) (lf 85767678558232)) (node (node (lf 1335331) (lf 14630649932) (lf 1335331) (lf 1335331)) (node (lf 14027448519) (lf 891813891221798932) (lf 14027448519) (lf 14027448519)) (lf 3391789) (lf 123152013983768))) (node (node (node (lf 221195) (lf 16643981356) (lf 221195) (lf 221195)) (node (lf 62126769446959) (lf 6493920521460625080328) (lf 62126769446959) (lf 62126769446959)) (node (lf 123710025195727) (lf 7969786161343779700768) (lf 123710025195727) (lf 123710025195727)) (lf 98965106622488)) (node (node (lf 10403111059) (lf 98962758090804) (lf 10403111059) (lf 10403111059)) (node (lf 864796144030826654) (lf 8191237149027105013768) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66528037642313) (lf 936857586492899398) (lf 66528037642313) (lf 66528037642313)) (lf 1106032)) (node (node (lf 88521223348365) (lf 16643981398) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120437257) (lf 891789699013197836) (lf 44535120437257) (lf 44535120437257)) (lf 3318163) (lf 136347495268376)) (node (node (lf 55528894275619) (lf 139653009899606) (lf 55528894275619) (lf 55528894275619)) (node (lf 101553310987325458780586000) (lf 7010456384819777716246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277119) (lf 6715425576528734748700)))) (node (node (node (node (lf 1597575) (lf 900805693153017884) (lf 1597575) (lf 1597575)) (node (lf 12416589989) (lf 139653412683878) (lf 12416589989) (lf 12416589989)) (node (lf 14497235140) (lf 738672809240461334) (lf 14497235140) (lf 14497235140)) (lf 3342673)) (node (node (lf 81605370723245044590002182) (lf 123152013983788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101716973740181) (lf 7674521149379438624776) (lf 101716973740181) (lf 101716973740181)) (node (lf 123710025113761) (lf 7674593222366639472676) (lf 123710025113761) (lf 123710025113761)) (lf 85770967367708)) (node (node (lf 47830836387863) (lf 17047142454) (lf 47830836387863) (lf 47830836387863)) (node (lf 13356277955) (lf 666609717644263436) (lf 13356277955) (lf 13356277955)) (node (lf 62129856913489) (lf 7674737355146901635140) (lf 62129856913489) (lf 62129856913489)) (lf 139651399639112)) (node (node (lf 12819095707) (lf 2080880) (lf 12819095707) (lf 12819095707)) (node (lf 936859236700815496) (lf 8191048004439824875540) (lf 936859236700815496) (lf 936859236700815496)) (lf 3293455) (lf 16643981336))) (node (node (node (lf 9463472261) (lf 1144037461124186140) (lf 9463472261) (lf 9463472261)) (node (lf 11745452195) (lf 90170020102166) (lf 11745452195) (lf 11745452195)) (node (lf 53332287348761) (lf 891813891356016662) (lf 53332287348761) (lf 53332287348761)) (lf 3391845)) (node (node (lf 1140957193) (lf 109963242962996) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 6493974564656153624584) (lf 105015642841255) (lf 105015642841255)) (node (lf 1892455) (lf 7674728331454972461094) (lf 1892455) (lf 1892455)) (lf 98965106901044)) (node (node (lf 48930482233365) (lf 109964048269376) (lf 48930482233365) (lf 48930482233365)) (node (lf 109964384813188) (lf 7453223273088327909388) (lf 109964384813188) (lf 109964384813188)) (node (lf 17114783975) (lf 8781623065464292442182) (lf 17114783975) (lf 17114783975)) (lf 126452897808486)) (node (node (lf 87046201075363972785569808) (lf 1117002666804428872) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1495239061920055308) (lf 6494001592850987663380) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3211553) (lf 123151745384472))) (node (node (node (lf 1237127) (lf 100062269456428) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 1507432) (lf 7449600047) (lf 7449600047)) (node (lf 122610245066907) (lf 8191327228716233981974) (lf 122610245066907) (lf 122610245066907)) (lf 3449251)) (node (node (lf 11879587985) (lf 1144019870548492340) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 792708308187611144) (lf 16711688377) (lf 16711688377)) (node (lf 1071983720075411622) (lf 101166881767472) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 139650191646774)) (node (node (lf 981871590655615114) (lf 136352864600136) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 44535120453701) (lf 7305703363693911605260) (lf 44535120453701) (lf 44535120453701)) (lf 140204310257855) (lf 1116978477548142616)) (node (node (lf 11208532131) (lf 7517012044) (lf 11208532131) (lf 11208532131)) (node (lf 14966972619) (lf 7305766418486741418004) (lf 14966972619) (lf 14966972619)) (lf 3326257) (lf 126450683117592))) (node (node (node (lf 1269899) (lf 1116998268757737516) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126800) (lf 7674512142180183867400) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 140202833862815) (lf 936849888300892192) (lf 140202833862815) (lf 140202833862815)) (lf 109960223064088)) (node (node (lf 7748434236364146507923) (lf 119858847940660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 8191246156226359771144) (lf 1581121) (lf 1581121)) (node (lf 1859787) (lf 1071965575314260038) (lf 1859787) (lf 1859787)) (lf 2080907)) (node (node (lf 86321998758028) (lf 1785968) (lf 86321998758028) (lf 86321998758028)) (node (lf 57730333810761) (lf 972854492306014220) (lf 57730333810761) (lf 57730333810761)) (lf 3514795) (lf 900818886352863256)) (node (node (lf 12148056197) (lf 126451354222678) (lf 12148056197) (lf 12148056197)) (node (lf 123709085524113) (lf 6051252714582900473878) (lf 123709085524113) (lf 123709085524113)) (lf 3408193) (lf 8264952078723155656732))))))
set_option maxRecDepth 524288 in
private def p20031 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x91c11b4df387ae37ba6f8c2ad05ed37be18f83529bbb00a419f4db784e614726d2c0250401199e33382f69aef0c7c1ad466d834604b2335c1e3040119a62c3806a8ccf09cc2b145db8b0e019a11ec245049e01e42ed8003047908de01b81db0116164c11b465f80f2090c0ed823c86470c9419185368caf012404a418d831a16a2329c2510c9b030c01b82490bb5192e070840285970d7422d42c3858614bc16546499b6e0d2a11ec24f0479176e03a85da8c8f01d46d2458b80b2162a2b6c05b0ad918ee0318ddc824b095c0924627870235da035c05500d5019e02a806680d30154034420580b20812047c075011d08ee03c823a829f01dc0a7415380ee054a1a5c05b0695022e03a808a8693016c1a4415180ee0542046c0750119188e32f86228be3197c2f845af8cbe16ba30cc66b0c31175e33585d68b7319ac2dc45718cae15c2303c6570c4d169e32b85a68b53199c2d4456b8cce15aa076c60701d9181630386048bd7181c2f545b38c0e16ca31cc63b0c71189631d86248c3b18ec30e46178c76185a320c6530c91186e329861a8c2b194c30a462f8ca61902315c66d0c8d17ee2fd864a8c3f17ec31745c78bf6187a2e1c64d0c55168e32685c28adf19a42b745798cd2171a076c5a301d9003e2bc800e8aeb15d400745738ae6003a2b8c571001d15be2b7800e8ad715ac00745d5818e01542ea459b80b2166a6f6c53b1b3d09ee040827a875f020c1d7409980fa026204ac07d0129084e03082128483020412041e78102079a097c05f025d01ce02e8072812701f4049409780fa025a094c05f0251355e03f8d5682bb01fc0ae415b80fe056a0b0c07f02c10d5e031835686b3018c1ac4deb8a76154a6b9c3271ae518a602286289aa301846a845d58baa019a6d6c05f1b5937a6259802a9bcf03bc095c05f0255163e064858e825b017c096427d80be065c096423d84fa08f26f2c19b093a073a1adc06306b5378e24e862d833612222fccd79091117d631685f88b9b0ba42e686570be9378629685669b9b01d40618249006e022a2e7c00f1b9a173a6efc07f0342376a6b2c0f10055167e0228d64813f027c291859e9b4b09240618da4840f0164103459d8b3a027a6eec0e307ae02f26edc0e31bb30f6405e4da7850602f232ac6090b05183632a86070c0a0c122cdc2571b4d165e06f81ce800b027c2cb859b0cce195c2c1860d000a0d226ebc06104c602f2002c00500d5176615780008b43168404f45ab813e165c333858300d516a62cb809e8b3f1764140458b8b3e081a036c05500d9000602a80010c5a173c102800b000616a2000c0550b1616ac00045f78c9a17da2f9c09f0be606f22ccc00f013e16642b74dd581de374e02f81a50251049e07781268c2317ec3084dd19b9e0c122eacd99036d08de03c82368b27175431685929b9f19743004dcd8c5a15d26d7cdaf037535ee20584928cbb197c32e45d182620a6213ec5d11af609f26e5c215058937260e483129b8f067c17e4dc589ce35820bbc0d302ed16962d286690b09370e17e8199062d37061ed80bc9b7f09d4117457781a215da093c05f03460aec0934dbd8cae17326ccc5c10b0f195c2c3458f80b2163a6bac0e10942074a328cd990a95174e0208d748b1f00bc033427f8cd2163a11cc65104fd049603c805903ba049411c85cb0cd2174a2e4c1c9062d1606061824904fd15de03e803f012515b62e485cf0ada15dc2c1860f0b0136ee2cd809e8b0316040354db98cae18326dbc5cf0c5a183a092c1dd040d000603380010249176e045827d0b1e19a42ed4db581060f5405e45dd8aee17722c0c005069505de03e81770b0116de32685b69b670e2419f4db18cce17222dac6690b69182633386088b3319a42cc4daf813e17ce2f985bc82bf01fc0af4dad81de049a2d4c12500ce16a433385829b5716fc33485a49b5315dc2e7459f8b9e027c2bb859e9b4f07741024da584fa194604f85d98bb217ce33385968b03011c049457d8afa19420b1c07f02c507ae2c085f283d307a40f5853698b3316461484c318ad368e29c8da185be15526cfc4570aa53676038839e9b3706bc2494d998cb6178e33585e28af719742bd86010601365e14482a69b2b02ec244457f8c7215fc30183029b2706d41814d91856617f62fe85ed8cda17b26c7c1b10605363609082b29b1714e42b24d8981c20c5a2d8c57f0b61361e0e484aa8c4319b431045e58cbe17926c2c43f024210ca13dc26b048106ce13d81b30609360e2958d8188aa154a6bfc4910817197432f863488031004054840a9acf0c9c6b349e585b20a924f0c0ef023127764ee89e109ca13c44f249e193ce139c4f149dd93c2277c27589dc9afb35f4582836915f935f66bb8b0906da2bea6bdc6670bb135e605480b9039d35de1bf836716010d4e03183529aeb017406c807283c7078c0f285369ae7018c1ee83529ae30f9c05e4d6f83361212314c0d900ba0e6403941d58cce18a20e8c1d5014a07426b6c4590ab135ae06f82869ad3099c28e4d6781060f741d74d6381060c846b1435587ae018c1c4831f06a9359602e80dd072e01ca6b1c3d5075d079e0f382409ac3152c6afc4b91abb196c31fc66b0c7d356e1fe83ff01793566222854c9aaf03f40ae4d55881e10440154d5384f214a26a8c1e704d2084a6a7c343070d) (ReplayFast.packedGroup 6 0x15542d2870118bf0dac1b48b1098b71b3c64b805f1b420b7c2d28c449617317c2ab8c5b193a018c02e8b0b06d634ea64ec5a50aa51a1634283f50d1d316e2ab83e918b6317c05880a300be19fc64e82df05ae074c76686cf181a325e090870e98bf155c1f4871318b7018c02e83a2897338f425c45578aae169467d471398b61c4c39184490e1d1c4e21f84430e25316e342867f08761a022d2c0b5016233522abc55705be16940308c5b199e017c62f8d031a12155c05980b10146074c64b813705ae19e41578d4d1a39316e02f8cc718b6345e05a80a3080d331e2ab82df1a0610b42d28d090276155c16b80630162018466380b30cf20abc68b8d4d9d4a0bea684c06300be01745858aa3085a2bfa681c72d0a7233ee2d285528aaf1694681805f00c601846848cfb188a32dc21685570a761c9c6a1c4c51a19340e05a80b11a05327605a80b100be32746a1813b1a0631126a1c0b501623424681c55719ab14e42444c9d816a02c402e85570a72122457546d595d204e454a45a5816a02c42d284890da92e965838ba514f2017c02e8c6582622a525d2c05f160e01745604b07960e04dc09e8b88960f2e940998c048e0f2a7c0988a7e8dab02c40518cd50e0e1b5422b8cd500ba31946698b0698cb327416f8c64993b018c09b8c9d19220dc4387812105ae1b3a66ac457016a028c2018d02990704dc6414cd3816a028c2044c6580c6017c6328c55181e0dc4766470580be0174551870515951c1e16f81d28e0b04c454147038e06334c66384c119a91c0e3818d410986350a381c4c5098e3532380c06319f51b5634985a58cf63b442d28ec505ae14e46d086cd0daa06d405a80a300be017422b87230242102454f46d59d8a14e46d082d71da21b343828707016a028c02f84570e061c04204812109e63172366c6d5036a1b32768c5a50162028c29c8da103a602d402e8ac708ae1022767c5e305313b36389867f036a1c02643c2af190d3b2e09b813d1719169605185391d8a368416b80b508ae10242d24ec98e4606d43814d478242300460884c51811169605880a303a6017c6a385a50e2619fc38086cf0e1e06d40908c0a9a8f018c030805f1a8e332c69b8c5d192a04dc33c8ec9055e138c2b08d1a8b4b02c405181d300c6017c1b8837d18a2323468f80c7026e1074342867d0cf21a045f181b1024600bc08485a500cd31f6031805f00ba30fc572813718f93b26345867f06861a02763c06100be0a241644c7f80be01746208ae7026e31fa762c5390aa93b0e030805f05de0b0a760c2510b153afe2b682069d7b03ec079817a9d77076475cc25d040d3ade01f80d100e53ad625685069d67144425684da9d630c841d74eaf81d605a40a74ead8a821592755c45f02c5097e0c9825f05d13aa6027833f083a0e8a753c1b51c4e153a3b1ce25094d1d3e3b180890e9d38e671c865a9d4b14e42a94ea38a7e158a750c53d05ae155a74fc5eb05353a762a082ef0acd3a6e19b84f5096d3a66206849f094211940478e3a9d2f05f40bd80470129187630e86429d2b0a3408782a89d27012c04c4e3d9c7a1912748c5e30535337e29f850f0ac9337666e8b71048a337a747c0af015a020c040852b0a7614e47424e8d85c61592745c08300fe119a744c53b0aa93a1e23585090ad13a1628e85069d070a642f58e818cca153273fc453083d39f62788d609cf7041c14c4e7580fa01fc73a46ed9ce61bb273cc1f91ac139de041807f08f2119a73ac1c902f939ce041807f1ce12c4e5c18b1302ce2e12738c40d08d139be2be852485670acc736c54d03d619926afcd5f0a9107be0f681ef0a6d39ae24480a5080d39a607184068ad701640ec856a879701ec1e585a894d7030c0668a6a9ccf066405e4e6588ca358a731c0df1cc3066c05e4e5f87ca0d6272ec26103c2090272dc19904ca0c2c17b4043808601ca6a5c4f509e2272a4e3c4eb09de139c4e34cd19a9633442638d3c9cb3149c72bc57d0cc139561d785068a3f147c4e54e53893e100a135c08104d602f2728c0510055393e29182809c9b067407b812e8b77067c13582f6877f02241df85bb02e1392e06a80948bcb17943004e498c7e12e2723c2df0ab1391629e85549c8703c40ad4e41881a107a71fc0d7012938f62f582969c7710342104e398c7e12da71bc40d084938d623584649c67198c2a64e31836a1262717c43d0a9938b620684629c5714b42314e298a9a389e6e783029c4b071c0e080bc9b8f04541544da985c60c0a1ddc3f10775186e03b807502df06c40b7460f84d6371a2ddc61b0b75001e02c860f1b7236a46dd8007040d0f3603d83cd0b51388e03e80d30179388618f838b06a5387e02580928c1709fc3054655869619540354e1d82d6022a70dc19d01ee056a6abc45f1aad031607d815a811f03c40ca817302b500e60628039076e023a0afc15b02be03f42314e198b0601aa6f4cdfd0a39134e25a8de8899b133426985369c2f09941434e158a82158a195c32b065214da709c289054938461c980729c1f160c1e285a89c1b017c0d180bc9c17127c0e94e098a2a158a703c02d00cd38160d382f69bb709940d38dda9ae3069c6b84e0386360d226fac3e71be938061f1835a9ae309cc6b84dff87c60d626fec4ad09c137ee6cc81b89bf30c7c6fbc3e306a537d62b08db6846f)) (q (ReplayFast.packedGroup 6 0x17c2bc4a2b8ade28a4031835d17ca3494312472384f20c122edc30d0bb51896391837706fa34da2edc0b301460a1a2d0c18f19f515be2b78063149915e6628838318ad15be5148123027a19ea23ac4310c4a38ca033c187018e019a199c5db0b8107ee0b581fa80f301e40ee856e83f7030404641b988ea16820b4c03502d20422091c35d016a028c0dc84031a5a048c031805d059607ec57842cb852a2be41af8b0883f72bec1ba8b008373048c696806300ba06e45788b0100ba018c1ba8be715f506e65f88d2d02460b2c22a81fb198e06e214ac3691a8507ee091805d145506e602f805d15320d8c552412380c601846998c4d06fa048c6644067826e37ec0334123989a0df46998c7b0372048c0ec80630022007465882a3040106e60318be882473134019837d06ee34cc5f882cb06ba018c02f80530036004462b8d370322334c692848d1926031c09b866f00ce16142c485790b4606e40b28119052a0a8c1678681196219e409181fb066615ba692c4a119a531366998d2d00c63134391c7231a3d31361ae8cd300c634b46998bf100be31342508c89026e349476684550d213b3627b868e9a4b34b469980631a493b2609b8c4e9a9b10bc3404d3386e20dac1b282cb1a5a2fc41ae80b50146017c6948c4f080610bc2508c8b026e1a02696c35d1a47007c008833e9a430dc45c9461f86d22a1223ac61f08e92fc65f38bf09a3b314c1c28c5699c7338c1c28ce499df0db41bc8af0998f10bc39484f70e552f965f28d21070a34925f2c37b17c9317e1b2837106de34aa5f8c06300ba2fc43138cc718be2bea663c36d06de2c225f8cbf119de317a5f8c06300ba35f458642cb97e2331c1658be71a130dbc677c37106d63512663c2cb17e2325e0318be70ad9317e031856c8bb3063c2ec4bf18596018c02e8be71afa2c04031805d1afa2c34031805d1afa0d9c5844be786ba1cd605a80a308090d86580836115f11c4e57e8af506c62c32328c139030e06f2271c65105310b2e16584e300c60174389873509362bfc5888363083a2bda39ac4e30e261cd45f38bf106be017420e8af897e3138c389873517ce01745844be780ba0da41b1841d15e51cd638984e300c6017457d873506ea107457847358e2601740318b008e2710e4165806300be1c4c1bb837d06ca115439a8d3518a2127464681370d22325c340473580c6126c6a0471389c60b2c389849b083a018c39a8d1f06e234a239ac06306d61c8e1c18d248e27018c389841d1a451c4e1b8841d1a590b2e62f871305960dac1b88cee85970b2c2ab873506ba02d4051806300ba1c8c2208b0d081235f25f2c37d1a791c4e62f806300ba2f943898afc97cb2f941ae80b50146018c3898d2106ee34725f2cbe509c51c4e16585570e261cd25f2c35d016a028c031805d080610745f38be50ada2bea5f3c35d016a028c201841d00c601742b68afc97cb018c02e86268adb15b41c083831a7915b669983851a6d138e031805d09c629f42b68be307062fa22b6c4e30ad91c4e22087228adb01740318a7d17ce0d7405a80a317d20e142b68be489c70d7405a80a309c60dac1b8836f17e22fb45f9856d89361022271c05d15060d7427185570e26116c54044e380ba017c537856d14e6331c2718a80998f04e421686808adb127424f8a8106ce29fa271c49b0ada29fa165c48d0aae331c16584e306ba155c22d8d089a870d8c5794d0986ba02d4051805d08062c12681c6ab03621c2267dc25b0bb133be1ae80b501460dbc67744e389c60b2c1ae80b50146018c67d8d03070a0df46848d1d880634ca684c063083a334c68f4d0386ba018c6698d3699f70d742ab836506e20dbc67d845b1a5533ee1b7837109c60b2c1ae80b501461074677c4031a89138e165835d016a028c271837108122fb2271c063146d137e271852b09bd335605880a303a531ee0318c7b17ae0dc45ee4c7b99aa018c677838506de33f261ecc3d026e31ea677ccf906e2342a66ac063083a33541be836519f93356677837119e90f3612e83cc992f153c32c862108610b2e64b838307020b2c1ae855700c6116c69e4ccf82662e9a663c44708761caa64bc2cb145301740318a2898bf0d742ab845a98b7076476042cb8aae01741b4836b06ce0b2c5864c079af6153a585c6b50d8607e439d4a258cb6178c14b470183f212f2366c0b10146074c5d2456d80c60174542836914f9155e62d8b0b0d9a155c2b6812108ae1b3c2d2c2d71c8915b63668c971615155e2d286cd01621c0405181d31616155c62f80cb016a02c4031806100be303c6088c09180212241e184c50ada195451282068cab00340018654944b097412d8c130ac2301a2d2c5a500be017451245a58d9a316c58585a50242325e22b870e8b4b1b3405887010146074c585805d192e2b2c2d28555193b0b5c22b86ce992f1b343808b0b18bf115c76646cd81621c040518c5b03a6155c62f85a50aaa327464b8ec9196e048416b86cc996f018c02f805d154a0da454d4c9d80c6017c1c1836b18ae04dc6494c9780c6017456683691589316e2ab86851616115c33f470185be316c2aa853b0b4a1a2c38080611a8632da5d2c05f00ba2e92304c5830c120d2262dcb0b05aa115c62d42d58a7a0b542aa4c5b98b60b7c64b4c5f80c6017462f8d4107062bfa64bc55700ba) (q (ReplayFast.packedGroup 6 0x319453c4ca59b5604225b1c6650a912d6e0418f3c96872d0c66c8b63048e32b25a1cb43048609245ad4b43968609146524f3182ae3cc27a1c48908cd3d061308240833b06740944f3f833e058a79ec32100552eae79e8bab150204dc5c74f3d95922a8409e8c0c959304c40998ac8865b0cb41d74f1b814a3c6a79dc15508c90a3e2a1828f0a6d1f2618f82908f5b1eb43e440f9859203e429b4f3986d20e0c572410b821600aa148c28b051a00aa147c28f052200aa79bce9505520a2c0154f359aaa00ac08684209a9f0fbc6a740f381e603d429b4f33815202e40e94f31882a1192474c8f107da23a273ec1f91cf93cbe1708a5c9e5b139c278890a8d6300043584f2b8a5a107a794c31f06ad3c9e1178043045128762748a1c9e4b04846214f239d4e22b2790cf1105493c7e1718e289e3b0b6c1884f1b8152122a78cc2d906211f5e3eb844513e13c5e21e844b0f95180e0908a40895f12bc3014eed89623bb278ac4450fb93c4e0da812118093c460fe81ff005515ee278857a9e1f0b447854f0d85c6363268cc4571d49190e0fc8d188c2f185c3214f0b822a0a9a784c2791dd1183630685288b6716cc31e4e159c2a364a2d6c5e30b593c1e6c583e71a393c16143822a9e070f7c2424f01836a1dc277fc2dd1d891e0e3c184689dfb03e40954efb8172101a77cc1b509253bde23582e31a393bd6773804b02fd3bce29785549de309e42934eef81521222776c20b09c13bae23585669dd306d41824d7f9afe1532773c17b02fe034c04a4d6f808a08aa2bdc2790af5238e000867e91c30fc41fa88e08f070f7c244477f8f061dfc21f88e28f07112421d878291eb017403180a3016a35ba3c2cee30f0a111447a4ee58622087c1894ee3889610f43c14d6f880e0e7a44dc777087e226a4dec3e71add1eb6225843d088e1eb23e4c7c9088a11344de47c98f6211043e4407d80fe01f40bf4ee182f605fc06981d29dbf115c7234edd8a5a105c2a94e6f8cc20fbc27b8e6e9db7138426e83e587ca0d4a76cc1011d0519be29f866e9daf06c42494ed58a9a196c2f182990202116c71d4ed384ba162a69ac1b11a6935ee6bd854c9abb35742a44ed1881a107c71d83211d9f013c19f4ecd8a8619ba75fc40d1d73014402684248af715ec2a5486390c6227409087789d5b14bc29984da8c5718ac32c4eab816e0732753c1f9144b28942a64e9f836206b43c24e918a72158a735ce3d097518761de861d0975394e22c85528093012404c4e4f83f20a5a719c50909bd388629684649c3b3a7c3224e159d9e17fa707c4e70a9537ee0d881ad0fad37c60418d55083e1084190810d0055189e31385489ba313c427a88e88f4b1e9440c4d658106107c21083211ac9373e16982c29afb03c408c4d57811e129250fc0010e391c6e000871a93a3274450f84e9143506460c883049a9b040414c4d4b9ba215326a1c4eb0a91350627b85489a7713c429346279d22196a2b6c56d0c4d179614c85e5060934d61828d339b9e152a698c0b703a5102e205854e9a5f065405e46bd80021af23d2c1af0f4934b60d8816c8e9b06d43a64d25871e137a68ec5390acd346627284b89a13112c7534c5f819e393a11ec3d91cd5030e061823c939b0fa44e6416981d605a203cc05900f10a561b8829497cb317c5f24cfb89ce352a672c0351c3915e60d0857883f700d40fd4ce3832e04a2535c0c914d503f60d080fc84d306846ab41e784d2079a32ac4c70ca933861f3826d0179334e1f18e2089230fc42484cc988a6128a32ec65d0a95331e0e484a6996f11842834cb188a6390264bc53b1b4131ee2878d8a989b0bbc7564bf18a6613825f3c5291cae153a588c0c90ca92bde06b80968cab195475f498f89e213ac4c74ac381c6037c2544a1589e613b427b8a14939b0dac31247b58f7213ac3da456d8ada35f2313c56d1612189c586456d9a1215b24e4c4e509e613c44e649c59392271c4e240fd81fa3aaa54cc1d904b60812515c40d08c928a60d08e428cdf14dc1918603896200aa17cc2f91c2a0bda2edc1df0425172e27382cb9c72152a091c4c71d7100065f3805f00ba048c0008cb7153d0006000812300be0dac1b88c5c82470004091836506d60dc46968be71a51048e6968bf1024600042e58131059517660ba809285970d7402e82cb07d234942ec83631585172e5f8800106ba176c2e5845a8bb734b45f8800100ba0b2c340849b085e2bdc1b18b108bb301745848d25159915be2b786628b9735342ab458f8b96081a2bcc46102b915be31c849888070c1424c81918c72180a000c1911452018c000856f06ba02d40518cfd070633dc25084028323325c51440018ade28a403185db0002338c0008a2b0ade048c514857902660324080835d016a028c031806100a615b42ec866f070a332469882510b1e160c72981911a8119be09980c9016a028c031806100a6331469782510b1e160c72981911a75176671d8d62832306441e5457980c6017c68e400186ba048c514856f1a4a176c05980b100c601842bc81330cde17641848cd5093a2a641c18cc319c234d412880c9032237c40004a998266018c0308053199234dc6728d4104a2032c2c781911c1d17662bc806300c22a646648d3719ca346412880cb0bb12a6603180610706330c6708d1504a203242ec457980c6) (ReplayFast.packedGroup 6 0x2d9c5b28b49030e0f0c1b484c104ba001a01dc1a9103a0374255804508a6220411182d3043a034420e84a719a6036c17f848d110e0c4c2b08f1b0c1e11840928df5097e0cfc18c859300762c8459f8b3916822cec59b818700f6077201dc03b0cbe2c9c5a98b4901d2076c12b80788cbf197c5ac8b55164a2d5c5a383c3030e01ec62d459396362c5432f8b18824b0bfc092423b90c6022449387c702422752092cdf5097e04940b583c10b2608ec6118653185d164e60a80c3182d0f06074887a8477076c123823b0b26338a092c0750e66222c1e0865f048e04945df488b97920ecc5e3473391162ecc5e28bcb04921cca445c0750782197c123873317a10f065c38bb117762ee45da818703bb07741e08ec0910f06a440e80dd0956129c20b80db0626158478d84fb08d1208e0148027104522060d4881d01b60c5a43dc187026205ac01a8ca50379208e1498322903b06a42c5c0450b3e01cc1cc84aa833b208c2798846832f3b840cb817a81ef03dc0ce43dd81b2074a006c12d0256029400a807280130f74193835a800f001c1a58009001a162a3eec7dd13621ea40d7881c8fbb21ec41f81ad0fb921ee0da81b10ec1163e02b8059056901e603c858e8997139c265485b88f21192399c7331122223c278888a8ed301441004733910e1ccc44484550ed11cce39984570ed33a9444947338e662204446876905ae216a3b4c7690e66048416f887b112623d41718c7a91eb36446c94881910213b444747339d8a224a385c4f11abd1c2608a8d968e0b045471d46f185123c3a375cd55083d1b361d684628d8b0b346cb46bb859a384a357c05116b519f626384c319f9189e1288b108b5701542d5459b81ba01740d38dd881d703ac0c2814e8567143c54c403180621baa0c9c137183900c637e86271d4a166c00086fd00621bbc0c986af0e3619fc6ac81210cb20acc310867c8d7332d41578cea832710f40c946af8e66189e313800108ae1b92313c6270cf519f6171856708d610ca313c6270d7119ce1718eea8c4f116c31388f506621cec5858e6a8c4f166c37e8121087200c43778d590566196417186210ace11ac6c2459b8b3611ac2ab86ef0c4e19ec37c843f1ab2198c31c8ef90dc1189e37e86c905a63b0a2cdc6fd0d5e19ec377867d0dc2189c05180b103a61aec37786fd0cf619cc21f800100c60174362842f158a31f40998ba7083a32240198c9d0b3603246a586f88b37018c02e8ac50166007403585831b62166c1208c748d8b028c05881d300be28f235dc06300c2017c600842f18dd19ce33986af9d3a1b22339c6ef087e02c405181d30ce619f60da86e08ce7018c02f8c0d085e323a313c67b0aae1bf437c86b90dde10fc2a686c90cb6178c05880a31d3a074c6a6843580be1c1421a8bad026e2e4221ac133027a303a018c6ef006210d429c8693087e1cb221ac6ef006210d421e8d990e5910d6018872b0dde064e21f8690806300c40c9872b0a721cb20c9c4350062064c37780b10146017c31387490a821b7434881d305c23c4a338c42f1481189e21a8031032614f437785390dbe02c4051805f03a61a4c0da8121180a154460641938e1214e43854031886a00c433e86bb0a8e1c2c2a082e11db21b32018c0310dde06d433d403180621ae421a8192868b1b7c29f86d883271bbc2a686650c0a0c0c1828253032619c43318639000201740298499078a033c2d48583144a3a0c01d806b19aa289a08ecc4519062baa018c547086a00c408e82e1068a1b3434043458062040474186be823b15043964031886a028c05881d30dde02d4031806100be017435785430a821d0c38584890d8a19cc34981b50002303c6388c911596352c08e84c5068a04cc06480310c4d1abe377867b0a9a19643108d850d91048e1e881d9024510d621a86fc8ab701840318e32886b156c21a8d990d5e3a9c3784d998a7e1bbc21e872700021c3c031805d08720e8419885cb0e491b6e2258f548d831b6c1f886d0886b1afc37786c50ab610f42a686590bda366421a8541056a1ada21ac621087a1b0421a4d998a821adc09086768d8314fc36084c51ec506de06381b71a0f36640344cb39c321d121cec33107d20e7238ec3651a51156e000855b0a723b7c38e4733816a028c031805d080e0e8a2adc72b19660b4c36e86910242018402f87490a7e1d042ad8d071eca1ccc6164f6580c2017c26084c7185538661f887209a0f018c030805f18b11cce02f84c7098a319a2adc52d0ab61ccc674c4fb08c532ce3a485410dba14fc3a087450dde02d4051806300c2017c390840707e233dc6598c41055e131c674855d1a0d15ae0998131159900c6018856b1c313d8e02f8a469ec30f3c2394e6d9cda0ad27afc53708320aa2672c5431d8d2a66031806109bd173e0ec85cf1531317e12a8c5e99c70304672464981de338a091c4c70c92048a7aec04100e53d6e22984a48cbb14fc28d85648c9f19743274f5983963d4a7abce270a953d560838e829cc7099c7314f5385e60bc405e4f5188f2129a5edcbdb15d204cc621471397ca1c4a7a7c52d0a5e03fa7a6c0d101293d2e09e813115253d2605584889e8f122c2524f4589aa14da79ec1c9030136ae58387a09a63150c2704cd981ba08ba656c0a71a6131960ca8162914706640bc489b9136228a583cb071582)))) (q (q (ReplayFast.packedGroup 6 0x334c0a78185030e027c07b81ab1719053e01681a9094e12ac66980c105fe12340dd85bf0b6a059c0ec80f71ba6053c04f416785fe17520a8c0c1001600ec0d480790956114c07484a719a60772074c0851e7a06a44138f51104101e6060800b010a3cf401d807901d200b40a88167030a062c0de80f7173d059e060800b0076021479e807901d200b417f848d037619a42e0415185fe05440d4849b013a09a45c78b83028606140db4151830e04dc0db40e98352054424d809d150203a4537813914fa0e243a94151894a2a0c2298df3103e29f42178a6f01ee28ac41040798352030400580851e7a00ec17f848d00f203dc134849b02a206f40dd81670b7a29bc54181d5079e19420b3c15106e203dc0b38757030704dc5c9416786e203dc1ae8df303722e4a0a8c0f706ba37cc53e8b8b005a019a0a7c0e7029d03a65408a6f027210b43ab407985fe030401d848d001601e40c281bb0b7e16d40a8409d893606942108411025101e61ae8df30b2500ee0d4816502ce05ac04e803b06ba03a46f98079030609a45ce836f1731060e03c809d00760d740748df302ce05ac246849b0a3e05ac07b8183037b062c0c38b90830705ac0c141b997e610bc5f4418381ee0d746f982ff030634845c54183805a03041754079813a00ec1ae80e91be606a4060800b030605940b3816b05fe123453e8a7101ee29bc0c3826909362a0c1e7842f037201e40de85bd03aa11c20dcc35d1be629f424d8a83079e016c03a848d060e29dc0dc824f04aa29d427e8a86864b141c192833e81d306a420e84a502ca28a404e803b06ba0304005816703060f6412b82ff091a0c5c09383c70b86061c0de85c10b0e37cc70380e91561170e5fd8a89070a2ff21e3c3c7156e04dc5fd4269894a09a421041838182002c0b2803b06ba02740d48183094a105c20e8df30c3e170c12b80b907aa118c068815c8b8706a40c184a5091a0304005809d007610741ae8df30c3e03dc0b582ff0ca606242e18a7d171600b4175c13705d5170e06080750be629bc5418a77079e094c2e145f380b60624060807506e22fcc5c98bd1079e04dc12985f28ca729ec5ef837117c1170e02d81890b5216742de85c3037a04dc5418651885e11c230fc16702d6164e538851f97320dc45d042eb866606f20c1c03b013a0d741ec825703520c4a08dc33f004e0462074c0e906de0db455d40e9956e0dc4635403b835200ec78c80e90076043c20e80c10016046c0c1425781c610120c1c1a9094a059c17f848d03060bac2c9825685d712940d381288307069c0b28e42823706a4074841d094a069c01d810f013a0594060800b0712390c0d484a5034e059c246812905fe060c08d82d917e9046e060813905d500ee0d480e902ce046c01d8313062e049c51d80e9009e05946be403b891a0bfc060800b01d2013c20e861f023602740d484a507b2059c0b280e30ca201a42c48d7d05fe168c0de818900760c1c28f403b80762fd230fc1651afa187a328c1a9094a28a44f08a8882370274074841d009e0594060800b05fe12346be811a889f10b4227411b830e046c02781670182187c0c181bd0b82161c3038069089e10b45588647871237ca175c6510b82161c3038069089e10b4558403b834a0bfc2d181bd031236b463481a505de0bac01d8e0c8c3f059c0b2811901de164e1e381828a3f27845fb434b863a0f241a54069805a01a21e3c14302722a220c1c0c1156e2fec0168187026e341c0de40e98306108422980c10016095c0b5816701d10c6605280b90809095e3d580890ecd060e0d480c1001605ac0b38165010a0bfc2468417082212941348a71173a00b40a180690b12168c32881bd1626060c09441dd94fa187c53f41db81121dda0ecc1371d9606ae1b58b8a813b06a4255841d08a6129c669816b02ce030400580e901390496068815a81d3288c51a813701ee28ca04ec16b03520272068c027002a0cfa04fcb9917360dac538409d947228dc511836b0f763d443d7407980f203dc5cb407b834a04b203cc1a9160d00ee0578e730915002e0d4881d01ba036c2558453001600341698316801706a440e80dd0956114c068841d1e7a129c66980db05fe1234440821d044600ec26f8079001601ec04e8187186e30cc6188c25098a0da428f409d80ea02745e78bb517a22efc5e683c303b21314769409d82d60f040dd8c371862305c61285c1098a36f475d407b98720f045e9400b80f6027c02c8251001603a404e8bea81d305ac1e08653184102765f78bbd0786191a005c25100b201d407484c707a23b0404e86470016306c43d8bba81d3094402c80e902d60f043298c1881d32edc5f183c70c8d027e04f80e917820f0461440e984aa01d402d83d10c8e027464f409f985a0f045e1409d84aa027a03dc4df013a061c09280e918be148c2ef81ab0b8e01ec1fd8369185506ae26f8b8b18b205ac42340e9830e026c60d80e9171904960c3809b18422e54074c16b0c9901ee2638523108e06ac3f2407989be01e4092825101d201ec0c38b2d16662cc42918369098e272a092cb4d162e2c8c5a78b4b16a2148c1b481310f6d01ee03d83c307a22df2074cb2b163a2dd45bb8b790262148c26187e480f701ec58f8b7b1702148c26387e502622cc203dc4c50dea001c62d8369168101e65938b5f16c2) (q (ReplayFast.packedGroup 6 0x3842102c20519b6091c657420584920914653406d833e228a02ac267050d00164e28cfb1392273a001c0550b5236ec2d580050b0636f4001806d024208121e7c36b00d50f0607183c0879b0f6424d848487970abc10243c989a2136429b43c7899e3d121e0c2671b810d2e00c807285030d7c701425584aa1484140433380ba036c05e432386463942035c0cb00d50c96707862b09950c762ed823085d73204560813b18090af609d814102862e12134cc3d15c509666088c8718e5095e1b28c8a840f121c10380bc84a303747ae41bd837a08aa0c8c1b50322124a127c04500e509361b5835f15f1090608a807c846f0fc424c423588a61082103c0af0156020c03f8f4283f7020c0408eb483df31e409b8c3a83cb0dc431241e18a7236020eec52f17e102b605780ad0106020474241d9815e3d220eac543041e138429982c481eb14fc25680f4837f00a40138292837b005c03941bb820a0a620dcc4e70fc906de796890509d6241a0d5c1c90949064e0fc84b883171f7c27587e0831332e462382af19d9061e0ca8596830b03cc0154169841e059e28784ad02cd03e616282c9034603e409441678a7e1372084c3010a123a3207ac50f09b503ae00b8ddc808f011c04c40e983e63582066c3e71cc50326229833e8183032406680cf158d02762788840807f00fc7a6409b809e107a046c0f101ea1192003c251098a001a034c3d10ca9015e1eb835880773d4c2b34037866e12da01ac64f0a51002e0d482ff091a0214060800b007600d420e84a5013a01a403a8057022a05f404680e9029e00dc183809b02a100de060800b006a107404e80690076015c08a81a9094a02140be808d01d2053c01b84ab1cea0f6402782ff091a0c4c12b835d06760e2408481a107b2038c6eb80c101d6377c029818509fa05a409c8aef02ce2b620c2c185154a2a6c54b8a8f153a2a9c260818904b60f240034185830e04e40dd8b03161e2b5c1e685bc82d32a5c548816784b208da084c13702cd03ae059826704c23cd425a850681d306a473a8ee5035212ac252804f0ed2007401481e503c20cfc1ff8d710a0d015e060800b006a107404e806900ea015c0c2814e80eb1b540a181371885015e0b481a9006a107425284ab01d6123417f80c1001600ec01a841d035212ac252809d00d205a401b818b048e03a402780750712064c02b8187026e04e40dd8ad915d216f41838aef0436140456b825b0211064e0b38a91152a0b6408c80251e81059e17f814318860c1c0358c490b1206240b3418b81821a5434b808b1bb616442d181bb0312061c54b8143189105a6034809d006a107401d80c100160bfc246815102d206a418b8185806a013c1518119004a1da2074c1a90182002c01a841d013a01a425584a500760d740c28df301d105460a88143026e30d20a8c151152506161ae80eb87b2095a074c0eb06ba06a417f848d062e03a40b4c09b029f053c0a18192813703046e6864d0b22026c0b3c5a3037503ae075813702a304e456e414f95a204e45464069807601a43a84103804a0462075cc3515260dbc61840e9809e0a8c08d40e780460cfa034c06901ce06a401a841d095612941ec841b009e02140868e7502fa068412b87351b920c5c074833f080a00a4053827b064a36dc17e82b91d9903a60d0847902c501a607382ff091a00ec06081bf0b82161c04e81a9006a1074255804f0016021403a835d06760e24034848d05fe06fc2e0860706ba03a40d485c50bba36f46dc85bd094a12ac0758e7502fa0684081868f0d1a1f8479a8d5b03ae0934084845109ce081c3f28281041a0a0c56941039cea12341ae80e9035212ac1ff84a502061a243438f351ab60934084845109d61f7c141820b09be35c4189410995422bf45818187079216a2081c4f109ca114457e834b160503ae3ad875d09e2391c3af40e9954a2c342278b0081cf06a401a841d094a12ac6b1803b010a11840be84790ec102760d48035083a3754252407983de090201ac0c1001606a403c8109027e00d425584a5013a2eaa01ac07902120304005803b091a0bfc1e080e900ea039c24d8cd3006a03dc03d80eb15622ab455a805b07860aec15e8aaf1552062412d8dae806b030404281a905fe123454f8a9b160e0f0c01a8189030a2a5c544830700fe03947a5808d153a0ecc0fd85950b8e0fdc1fc80010a4635c4553408d87be11847584035806a03040dd85bf0b6a09fc04683b3153a0f7c75884611d5e2a22073c45300f20304005803b091a0bfc1e080e90352129c6f980e715462a6c0c583cf037616f40ea818b08e5039e22981a9094e37cc20b8079018200ec24682ff01ee399407380eb830a06ec2df85b501d5039e060800b01ee01e408480e9006a021479e803b00ea0bfc2468ab915622ab4559818b00b60c740dd85c10b7e16f413f83cb01160934073857103ae08d41208aaa81cf039c081812b059a1fe2084c0c1001600ec0428f3d00f200d424682ff078203a40d481bf0b8216fc2d3827f021205a404680e7029e114c0a884a71be6059c0d2c3190251059e17f80c1037e16f40ea8aa31536062c7b041518936374c54f8a89076615e454e414f89561294134809d151103a624682ff018201e401a803b027a027e19981be80f306a4060800b007601e4255845301d205440d484a70956) (ReplayFast.packedGroup 6 0x16142c6827f0b8e0fec2758723011609dc595807701a62fe222cc4c5068a1b7c05880a300be114c0e98c10819f1b7c216834500ea1b8405880a300c6018402f80cf08b21a4422989c90dde074c39582cf036a351c36e44598dbe0d1422c8074819f11643a040038162028c0e686df085a0d1421c807500021b84031806100be017422b845313921bbc16780030db21a2c3938741024206d46008a8b1812352c6bd846d0c4d000e1a286df08a61bbc4e484570162028c0e6807500c6018402f82cf00061b74348872b1a06351a001c3450dbe272403a82cf0d9202c405181cd0d360d1421c86e10dbe114c377854d0cc618e432d85b90002186c0d88ed71c52352c24c82e705ca033c1e2806300c2017c02e8a49149a28f40018a26891314d4212445985ba1162216c2b30df90d16216862b056626c43a480b300c6018426f80b51bd21d1c1a284890d250d162a1805f0d260d14396812118c213c439e462b885a1d0c31586b30352129423c872e8d673a943a086e10e7e1a2c3938d590cca181439186b28c57017403180010e2e345c1d1442d8c563a9439e862b1d4a1a4c3158ea5016612fc05a851d0d6e3a94030805f12ce1be42168c2b098e319a216c42d0e591be6031806100be0174580813b18b11ade27287468c5718ac37c413580be017415e8a8b026a29ca315c0010c561c54315873909d6152c330857d00c601741d183e90d1214942848967088a1c92315ce0f0cb618fc2738001096e0cc43158e410e2118ae031805d0741179621e8d7a873b13ac39b430389e213943a041ef8b961ce208ec4eb00c601742e5839d006901d633d81ef023a1b7c370805f00ba27240a0807502020c0c2f2862b0d7d1796370806100ba1792181c05f00ba0504080807500c2017c18186b70d7e0b0c6ac82e31c4d0c0e14c806100be17ac2f186650bfe356418186d305c60b0a4e4c453006107be0f786f88dcb1ae46214489888a1cb208ec6df0162028c02f805d023a074c0e68453022a050208ec6df03de1b8405a80b100c2017c02e82eb174a31f422981150dde06d460286e50e56048421786dd023a0b0c763855f09111b9602f86ef036a301402e82eb087231f403085db138a1b942a686630c721b4c34c842f1b3527161578e28938704544dfc4250a6a0a9a372cf1f058509a602f805d04d117966df85e48dbf0004372445988b200c20f7ce4503dd0bee22a803083df1b8405980b10146018402f805d1d8a0bec4df8d6d0dde1b7c34981d3036a176c0f782af180926fe7628a1e9363018c030853b1bf9259e031806119a1249e171890f80c2017c0c448f588a61bba451c43d1afd22462178c628e3b3d4c066424d849a2c2438e8d36849b27341268b00911b22344a883f112b922361f683f512cd222e21e8952910f01ec3368d1c91033bdc21b4657933a13cc4af445d80fe34ba17ec56305f90cb622e83df065919362298426882b35542124413882a104c015460b8ace129432684a285030294053847905f215a20c6c13b193503fe32b8180818b105407f40398502182c01c40818102338203bc077031902fe0cf80c480d302fc034487b814a02e4204486399462d041228caa830b01740208184904f11e475144ff8a6213fc234482181c6102240fc7ad138610fc3dc481d8a6a103c2088f111b8d20363d687cf137e11244fa47c98a5e14cc26e403789d200da3e3c54108f2159a3d7c4531cfe109c20881188b87170c181452987e214a2073c01301cd19ce31985ff036a364c33984928ecf2024083878e8ebb04e45374021804204623abc5cb1309121e24387e88b43031c2d04753975e15ac6084751836a06b44064735829a38d2399c16108d1184e30c86128c0f12b4303464d81c219321e5c25b079509361b4824c8deb066c705428187860a0202ac0e300a91b561cd82508d2f035c70f4695826a2b22346c31f065210922ecc31d045d034e06985d888e3118423846878232013c720466987aa1012333c455094515e629585330af1143618f8db284ef09dc2868526880706c4201465f85a60332265c1210995195614281c5062d194e1d28d77074517e60cd85f88ca31154210464f9cb2152a326c3db07f118ae2228f248c4b11e474841ef83de2b820afc15f08cd187e30480bd090600ea304c4811c11181e28781e70a0d17f6250864a8be706fc19542b582420ad22c3c1210b0d176e6368c27026e2b522eac26f0425171622a8558897b0bbc25e40cd819a159a2e1c5fd0561170632785248b7f07e472443c7841e13541e385bd83d20a4a2dac285062d16b6222870e8b5714fc23e85190ac50336188830f019a15922d4c0630f9105860ad81610342118a2d3c32b06a5168e1378e048b2f029c755459581a6025a2c9c53f0acd164633385668b13255c0da893e879f0f3c1e186088b0f041c0a285ad053115e619583568a3f0a4429b4005800a285428f84f509de284a28fca150a3e2862291c47b1e75147e50a8a1c889f113c27a8d5c89a30fc429244cb8a9e05142d88662897b0a2435d82cd1b960c3a25cc0270032046225ac08307be3982102c20516ca2d141218b5c890f2124083890e88e731045ec813315cd11c60d08f0282832f6c2388b8902822a52238c13b026a29e2175c07505d5114621083950849113e27a84bc87f309cc73343f78082))) (q (ReplayFast.packedGroup 6 0x257468e82e300c222fc13c83010c0217c46c6891505a23b12030c06100c501ae29c8f3b0b21018e3c7806312ae2584035895f0a7219cc21f895280c7255420685e30f1e0a640808e3b084a10e4198861912ae0bfc2c4895300ea11ac031407592c201ac4af86e30dce124c0c886350c7a188c3028431086636146c9811f05c6094c6c582e90a1e25742fb895b03660d1c2ce406b92aa151c3c7806112ae112c76a40698a4a2572031c9551c5a0e9c4a8888d07710186000806112be25544b084790dd21e3c2068e2d12a60e9c1d584451ab225447408e830cb6181408087670c32109419883b907d21d8c2538517035236a42b44061800225544b084790dd214e431284550c15017e2bf849880bb143c751403998ca0602018c19502e6073200fc42f0071007600081110215006e7378d408023038c6eb40039de60a92000c00300220b7c00885590022115400e84570002348c4e140018022155c23580b10036056c0008a2b0e21007600882fb0ab200460348003003e028c008801d13862724018841f039206ac07e8e96803b0044034800300c6017416c89c9074100460348003019e018c02f805d0662004416c830d05a6087c4e483a307d200743488b0b0dba1cac0a7812117fd00760678275003a0acc37b827f0069007600e81ef0e7d0076067827504ee00d2008c06100ba004400e82cd019e000c00880a3012a007c05a806300c2017c02e81150d8a0a9c0c08f3d03ba0c2c3778e6900d611cc3608cb300c2017c09a818880d71a44091890f0cf101a6001801f014601a40e480b300ea01ac08a80ff055501ae03580b381961c6a03ac00305b201ae35e80010e3601ac35840698e36000c377806905b2000447186b10d7a112c035cea70e2901a6377871b019e09d4034868f0cfe1a1427b844717cd01a600080cf016a000c41086ef0e3201a41858c7f07e21c32034c6ef0e36112c02f806105861b3c22d806100be1b9200fc003019e01ac008801b00d2046403a8ba50616017c02e81410146379400f89c90166159c296833f084902ce02f806b0022006c034811900ea01740a089c9143d01d603a80690d1e19d433b8e7d0d1101ae03a8011003601a408c806b0cea02cc21c8e3b0d0502ce33b8ea70d1101ae03a8003019e0c34008801b00d20464035803080ef11147aa406b80be017403b869f0d7e3d54083806a80ef0004222834500ee114c34e4077888a3d544e486bc80eb004400d80690232028c04986910d6a1aac3618107023a28b2034c0cf0006018c030805f05b201a436282a703ba01d434887450e561b7439d8ba502420c0c1858927189501d6067800305b201a4155806100c60a9c0ee81f30d8a04d403a830b19da249c6b086d680eb2e9433d406980060b6405a80b300ee01d4672851d0e9204d468780770006018402f8dcf05b2033c1858ce500ea04d400880a301261a4c02e8145000231f45b8806915d90516030805f00ba176a034c25d00d1048e34784f10d1101de008800305b2028c049805f00ee1a4435a86ab0e561b740908b29023b0224390407780060b640678275024610e406581450d1e1a2408e84f10d16156c03b41458872033c001806100be017422282eb0da61ca4185872509e20622091c0010022000c16c80a30126153433086590cc615f42f685b10c72048c33c86cf0d321ab4369814508a62dbc04486d0828b02c4051805f0dde073c6cd867118f9048e000800305b2033c13a806300c205143478a5d083a1a2452d8a5514b234ec385831b02450516080800305b2033c13483c30002000c03081a906160514090870f08a61ae21e1c0030002017c02e82eb0622114c1718d8d0e1d09a600080110202000c16c80a3012602c4030805f00ba1bbc0e782eb0bb631f420e826906360f0c0d78c05166a052c24c8121005a0f3a1e1c0cf04ea1aa43528d3b0a12131c54c86a6873b111426543458006017c02e8141061a2eaa166c201045909fe39e84f10e8d04d609a873904ef0e7409ac4e709e21cfa067c06300ba04d4030822b04ee0e8400e80cf0ed109de06789c9026b033c030805d045607cc38d86bd01962892069c5e31cf5033e001806100ba0b6411740cb819611342208680819716b433f40c189120aa2045c1150912371a03bc6910c9e1a3a03ac003059a3b0a035c2bd0eba04d2029c115084900be55f8c03027631da003cd8108aa14b421040038cf61b7c1a28453000e1b8437781b50162028c0e9802f00061b7c05a803100a6114403a806b081a01da003c6e10dde06d405880a303a600bc0678003068a10e4018805300ea38bc331863900d610bc003849680d7018c02e8ccf1589001e06786ef0dc206d4018800300a601d471786650c0a00bc08f80b10146074c035800100ba0f0c18280c1000e15ac5d7407580d600bc0678345087201d437082cf138a1b4a03bc485085e10d2035c02f00061b8405880a300c2017403586ef03a606d455e81331746014e08a8030805f018402f802f0dbe0d1405880a300a6300422981d280a71b8436f8053068900be216802f0de501ae36f8453068900be1a286df0dc200bc029c1b511e900be067834508721b842a686650c0a198c2d886610afa000c0b280010162028c031805f00a600440a28149005e116460481d31aea12742468c5118aa032c1e2806b0b06) (q (ReplayFast.packedGroup 6 0x42477844118b0e0acc15540a385b214d4208840f014519e619e833b0b0e062411a467783923cf4078817c8ceb265c27389908ce73c5c3eb467188a612f2337ccc7072a06aa2d5c2d90b55197e4da84e7136d193e0958de7082210822fbc9fb09ce27fa0dcc1b90fc116ae29f85ab0bed027632784eb0139193e42384e7108518ce0b4893309ce24da1fec3fd07fe0bec0a2847f0cba0642298c1af0931146e1ec83db05f90fe622986ed0a7e0fe423f81910a361974137863309be14c43238e7e8c7b1bb42968eed031118ce26f8d2509ba191c795462b867a0134213462785c21762312c44b0fc5188e0d38310817f02fc0cf8e43054d187e3b28d8d10d5187608a89c3054e044619e833b0521007608881ff03fa0072088c2a505560444148401d803a0a4415342f583860bd2305c74f0f15181e4b784450f2d12161a78484807f2bdc01f429588f20a52300cf1b094d0a5605f856683cb079414a8af106ea2bea223cf3915ce0dc467b4155888e055423c85908bef03341fd82e90b6917c6053820d1e4d176e3da87b68ba311f405e447b9cd2362420342f588f6129a0bfc54105ea05fa01fce93007e0e922e3c33b059916b600a8094824b38dc0928a2a8b3b103439980f108d103be07782c88b1b029477742bb867a0e94020842681df0a2415d812901de0a9a13bc09b04ed161e08b85868137026c210405180a235ba2abc55713ee112c3e84557887a3c5220ac191082a02f20b4c1690aae162627384f1132d05a62ab84f102d2267a129c25313e611143ec4253889610f43e6423984a608e2195c32b0741161e087802a8b0b11143f1439187220e4c255447788ee0eac2314211842234c2062c1570189160e2068425067a0cec147c4ad051d15fe0e88a4a8ab70acc35d4557932a26440b4898e8a3f072c2da44d3835e08da265c33102021092158c5ed05610f3e12083ce897b045412083cf084112d62888513017912be0d88497811228ba244c0d1000111ce0d7843f0b0d0fe61fc856288db103471d885b08f2355a22ece3b08f2023434343b5835a1c8a15fc56903320be200fccfd16e234346828c47003e33d2113c2bf044d0ece065850687630ed422e83b307622da222eccf1076e2daa1dacb6d1a020ed467944598dda0bea223cf3f02c605fe23f8566807300e40bf44358ace26f42b2443382c605f2218ced11c5901b62c8806d0acd08a6116822901b7036c03941979c9a065a0dfc1bf0b4d0cce1148333045910b63148eb703010f061e081ef017a035c0c04303850a0c0a20ac1cb0955035606a80968003000420a408180020202209c00108b90fee000871c87f3000430543cf800220721e2c0010c3d033600080cc8787000425a43c180021d8a1dcc001095d0e8e000851e868f00046da432380020c8a1a2c0010d5d0c6e00083c0861700041fc428f80020a3a103c001040d0c0e0008da68077000401d430180021baa17dc0011ea50ba60008f5885a300045ad42cd80023cd2148c00105210ade0008f3685670004788427f800219ba13bc0011ac909ae0008df084d30004135425d8002388a0f7c0011c4902f600080bc832300046ad402b800200aa0c4c0011aa9053e71580b0828315040a04145800214fc2d5803a82830004177865e826b150425e412f81ea059c091cd670c0d047e256850f0a0d047604481f90c39042e00084130d9a00aa07fc4790a6214ac23185030161033e0658536816b14e422a80b48197000426940b5800211e473b860b016102ce2068536816311e42b140a380023c82034c81f1019018e0908a4480c325844aa80a312ae11e403181a9094a018422a895e80c3018c0d4895512c2028c4ab8f5107d211e4252843901621524330857d00c21424034406192c2018449f89550146255c23c80630352129421c80b10a9219642f68a6700ba256c74e89151ea215a4534895300ae0b8c53184c7085e0ada058c05d12b613ac4ae40a392ba25844a8888d014602d44af80b3111602c2059c9610ad211ac05940b580c606a4030893f12c2347478e846b117e254c05a84910c6618d42f18623086617443c740a392a6028c05ac43f0f1d028e030893f12c20bbc48a80a308d6254c4a8895d092218d43118d850f1d02ce4a988a312bd02c6284850f12b613ac6a18e5709a1028e446848d08022584030893f05de2454179806312aa1e3c0d788091e6204bc521812112a5022e0908a3c80c72584030893f00c6368c4af406392c225544ae808b12b213c44a980a3016602c4031843d12ad02ce296846308ca299c6b98e1b14c610bc52340b192ba256427885490cc215f4320870b03e6018449f896112a6028c2b185670a12143c69d895b04ea13245288203061208a2051c95512c211ac23c8957087a301a045c959011622fc2788e7910cd022e4aa895909e2022c2a484390e09022e4ac865b0c7e392425b81f30662022a030c06112be028c4ae895910ce13c46998722814706a44aa806112be25844ae895910ce13c413c803507d222347a8895680d711e4252406388f210e42528e990945018603088bf05fe25543c780630b1201ac0e88a4b05a224544a98121147a01d603d8e4d145501ae4aa840d0f1e018c4ab896100c222fc17f8115084a1bc448a806b12a6034444684010242374c521406390ce25544b0847912a6) (ReplayFast.packedGroup 6 0x33420842ed932a26846e2899a85b306bc0d689ae837313c40dc408b8f4207443ee89790116247a162c1cd1e8d0a9624584a8852339044c1422189e2094a05fc4a7017e3c6a051c6ff014504d671d898281df029c10940a3814607f40ff82910312260c066c027017d02be05b80a5050d028e15282ab0516161c1958982812702bc09a86ed0126028c0fe80ee8147028c05782d90dda024c2d582ab13ca14bc299828b019a0614178837881471bb4049802901dd024e00182d90b9e0dfc05782d903fe028c29782a701260bb40fe80030dda3bfc148833b0a7e08842ae827b088e00241d482fb08f63672110c9dd06220c3c6bc822108f60e7c19383b0814702bc1bf82d900061bb416281fd05b202bc37680cd04f60bc40ff80030522028c19d84b30a6e0a841bd8e3705f604bc14285d885db000c16c85cf05da0dfc05782d903fe0c8c29782a703fa1bb477f829106562602176c37f05b207fc191852f054e07f400186ed05220cec195852d03e60bb420f432b875a1672191c2d9015e0dfc0018eff06461bb40fe81ff0522028c19d84b30a6e0a8471b898086470b64376837f03fa07fc0f980030522028c19d84b30a6e0a842118e3705db10e4164c5490cb639244be42c580e208841b983fa842b042c4c140bf875a1cca057c0af017e07f437680ef800619e40518e7e817f02bc00189e50a6a0a2c3768682815f0b640578003054e1bb40888e37130502be08a83b3021e08541bf80af0a5a0b6405f40af85b203bc1bf82a100060b1417681290592086419180a1015e101c329432383fa000c2ad83230655085620c810f05b20ecc1bf80bf842a0bb405f82c38772260a10ac44905860854187444981ee374c163ca2b13050b161628649058d111e259850687731e0c23243b38dda0dfc15081fd05b2028c087841107660ee4723844687730ecc00184570a8a043c376837f01460a840ff80ce8767043c376837f03fa0b642088003069a028c19d81ff07720eca223c545096614da1bfc2d9054a14bc14586ed06fe000c0388447019a0fec13d837a888f0b643768003054a044429a841f00060b64152837f055614bc299828b0dda0614088853500e20fdc1d9c32f075a260a1bfc2d904620b6435d828306f20a94145828d0dda000c2088111069a0e7c75683db1cd10dee299852f0a2a158c1ef8506862b195c4c942c5858a085418a4379854a08b4145821286e735e418b41838ea604f40c142db86e60b6c1c2837906fe2bca1b0c71317ca33bc1b042b7856e2a921b9c2db07660dec1b98b0887672be41c08d2886fb322c7648af886ef11244e142db85b60df41ba837716190df6582837d1a89000e16c800286a315ac55242c18f6e1eac1f887b0856f31741bb8c4e849b0adc27d84de8007000c021828501b20c5a001c0030cf6093474a82a5055608c4376828b0b5201847a0841d05060a141a8856c849b1bb400181fd076608bc33d8291063e0b0412685f101ea370c18742c1804e0a2416083228767000c14182850dda07f433d8291063e009c0308e5d02ee0d4618c83b28007000c35d82a5055608c411686ed0a6a0a2c030811705060a14148821306a235cc1d4840503c9000e0ff81fd0006111c126822f026a135c01180a1015e0d5c20281e50e3d135e362810f0512028c065853705830b041874447800608bc0fe81ff0be21bb4051829106a235cc1d4851f0d590d46256832f09b2135c03c85068007000c0fe81ff01060a441d48d73050a10143564003850a0a0c10a81fd03fe000c37680a3052212cc19783511e821aaa1a8c4b3065e18ec1a880bd083e116c0e18623094d000e00185c50aaa3a24762844903fe07f4200852d0a563a3c4df8291021e111c6b983ad03ca2702223c32f1bfe042c4e08401088d1ac635987d907de1efa355cd730d6111262aa85590a5e107415340ef841e03ba034c44900d10a4614886aa8d670fb41fa87c288931eb4224451f8802147c20243e59ae60f9428343b3880a0f6c1a380af076518ee20283190c760f6c26f46b19cbe141a356c1e500c116d664c8b0d026e318216dcd2b1a4e0e0c57a400385b6000a26bc4d71cbd16ce05380b7039d03be1448543058a0bb4144854301dd093611785d5061d07960f2824c86c32f941b044478b66111c1c1837515c5111e576837719e9010e0218073022e0aaa0bbc4470d59024e0bb85b501251126358844908761f3a358c7db088627d2357c4010ad91ab65768d0506d633f2355c587054d1aa66ff8e5f1d2119b6336807b0acd1a9e27687de8d4b33fc65d84c51a1d0d7e223835e8b673414573837d19e5052e2d9814a8d3f1de4222889c8b0b16144fe469d8f4611144d2469b8a8202c2348c6911c711a6613885648d273b5c39a8d2c8d230cc471b468f8a7e165e14a8536879f1f7464c425d8b2e0972131c2630425014e1e7805289c33a7c270468b9a9e0182342c6851bf61e944d6461d86ae0ca420f42958a5e0a522e7c2410c39031e07086f480b301642e7409f818e027a344cde7032d1a1640c875b036a20e2270c74d0ffd0d7e67a8cfd06be341215bc32f0a5a138214ac535052a216a13fc33d06763a5408882b7083609fa341c6791cfd1a0622080608cff0c1433f87a08883110422687d08cff06b440a467b83fe013c15541098cca1814330857d04f2))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec0b6403d8482014c08a833b02220acc154402b859e024c2a38043000202b4739802b0a7e12b405580b3053e38ec71b827f08b500ae2a686650c0a00f4015816c807b15343318639128e201c4a0878d09a6252a015c54d0cb6162471c8e49066238dc080803d00561e7448d839d12e900f61988e37020200f42a686650c0a198c31c815d066a03040a68a2b08d612443cb815910dd03062a686650c0a198c31c86610afa196c2dc81350ea2030407781b3046e03b2056c1d102e202b43d14043859e00040498181022a19c4029824101d6034477a81550a5e371c0ff804308f2042a0c0c181019b11e423680ff081a0334232868f08a607d4047ce43011e0c647a841f59c6e0494075833f016e02bc109805083bb19cc12984f10a961994302869d12fe1e544368f0912f506064a281718a9a1994302897f10161e541da886c82db1e644a48991130a3c24438415d90d22594784879082b31d4439140ed8fde201435086a3105e20ec0fa8ef105ca0b9c090850b01da166209ac1350ede1d640b880890f7d04d6696874b1aa60fc43aa40ef835a05b2073c6850afd03062788d091eae15ec0d687ee817f0fc42b740ad9356269c40b89a909e206bc52840ab842e059a04ac1b5035a20f2045c0cb0165017e3d382d9103501560da805e8003007416e8001134100ae3ce81ad102100064cf80930002266c275854b0cca181443c894f132a172c13c833100a619fa000c02b00aa01f4000801d0126022c14e867100a61a2419d82b3018a260a045c02b00aa01f400082a90222014a038c5230179015601584ad00020074049805508a6074403881fd03fe088c10f8217053a012404585130a22260c739840d019a01d4059845105663d3c27d80e502b2081c716408b83f6137c0c4838b084901c6000802b095a01c404584d5130639cc20680cd1c6e0cf41d1408b800200ac02a84530126025411580af011502561c981dd055101c60fd82a90222030202ac1350057045400e829f054612b4000802b00e2087402a839907ee137c12684fd03e21bb42c3405580020074151802b043a0b7411280bf0aee0a441c684df10f22d0c4c185050b3900ae00e829f054612b400080930056043c08b8055012a106c1c482610a6d01560158093003a0004256829f022e043c1518453071e3d7c11e8055041613540fd8214812b024c1d08e41069a0d3c04a83ff015602b42c340ab81560b12056c4ad041607c411f8f04812b39a4203822b0142082c2c3402b8126007414f82a3095a000416e810f022e025419d841d08363aa41e484cd068208ac0fd802b03e208fc1198287015e056c05680bf93421e842228978815b02bc13a82c3158611ac4d0854d0cb619642eb862110f220544bc824b047610da04ac01d053e043c04982a300020e7c1d2845308320f2411580af02b60b0a000c061003a0b7400080050432265419b896a804715e4355400181ce007404a8223043a000475b811503020aa403e81c1038e12d43e44001803a0b7407380950446087405682a90a5e0a2c0ee8001008a0572000c4ad1db6008c00c8000815b01042e9825100e602b420e84a91e363b442ce40ad80c202a40528e9501de10e420c80bf09be142405689a0817f02a405f835281df390415240ad92d6006c4cf4095803a0b7405684bd08720b441988061012a007416e8061015a12f407382ed00fa0b441548e950a5e0a2c01c812b041a042c24e82ab01de0c52106c4ad00fa00640258edb030208340f381ef07ca3aca176c11501590b4602980ac858f0d9462b40ad815a007416e89a08557060c3d040ad803a02b403080ef0a96196c31f82ab066212dc4ca42ab895a1094296840f1db6085c06040ad812612b400e806105460a7c08b810f015a107420d853702ba15b4130c26100ab01541154261895a082c0f384d505a2141a02ac05509bd057618f833e815b007414f82a300c2039c05682610872126c2a6865b063218fc7218a2b02b909861b0841f07ae14b42d340ad895a024c16d81e51ebe10646b984cd09b21674283822b04c202b4143415d93b23a6c50540e7803a0b74049815d01ce3adc15584bd022a014c31481808557116c4d08061000a11040e883ce85430d9c030415d803a039c111821d02ba371c029824103ba01142d4415d803a0b74073822302ba0aa422d853508410576020807302ba1634163415d81e202940ae845b0b1a10c2073c01d05ba08a4073418383060d4454240ef89ee13d44c8403981de012c01c40e7803a0b7422d8093003a074416e82a101d6039c068806100d21e84357831f0256161c5d542a188020b6c030422988b612f210cc9a10f42265425b844d1ab9022e096808a815b35ac300409583e60252051c0dd0bb102564ca844f1341010e04a8038803b028c7858535064e00741508651043200740f982ec803b0aac05182190a6602b400e8019051614d41938043045a01c44c183ad08d205cc2c58391065503be14680391dce025604a80a502c5010e116822901de010a10cc0a31e16028c10c86ed003908661b9868d06e60c9c05182ab03ba0864756827100460a34095851103de36aa1b9c11501450c9e193837701450cbe05380a90a390cae29a8533065e02b400e4327814612f405185cf08b5098e02a822e84630dd4030422d8462098c11643239ce6) (ReplayFast.packedGroup 6 0x1fe43bd81af046e233204ec01b013a283c4228625000224247aa87e2813b006c2ab809d09e203144258f550fd503160008910813b006c04780010a9e3a0c71c8101066238dc0c0409782ba20a2049c40b046d023e00088d0811313c47914081847e07c200dc01b05a601260b48a5e808f39e4436403f9cf221e200dc001003600dc01f84eb09ee018402380350b0a08542a64047836e02744fc80770fbd00fe2a387e1120e210c4ef893313f6011c4528107088a39b404482031436059c002804908a628b46f38b2e806f13d40308453007e193c040803509e200dc3f58445140500de3f589e91406212c49e80371159020627384f10a8e277404e85f7037218cc4538445006f04840448b2e806b03d40b380930245006e01a801b000223242a5865b0bc6082404c87d31cf620d2014c7e1005227ec2f5844516c500d600d803509c639e408080370132014c21c8043084d014e3f68f550ed900de3fa869f1eaa1de201ac01b000200d404c88c4806b000400ec54b1c7223cc19883371202007472040298fc2210c73d8906803b114c030401b94be00a42848035011e006c21c84ab02ee129408583e908fe046c01b83ff0102170400e403780a6152a00dc029006a023c28480010a9e196c33085e30afa006c7ad845308fe11f4255810b02360fa41ff852501022d0c08f401b806a00a428480370035023e0e181cb0dda03b2029c0490cc215f432d85e30a1200041f483db06321014292811b01ba047c062822a806f11e45158037011e0c6409240379cee3d4417a81cb01d900d6014832f012e00d421c81770a3a35a41368216806b00a419780970a1200042a385490cb619842f1857d041a114c0bb851d1ad202dc1368b43023e14941f48cc9006e122a014c001005200d40de847f08fa046c120845308ba014a00ec2050039090601a80290002114c22e810b10da0b245bf824919cd06f62b483091eb5046e14282830dda02f201ac0290002151c08d8275061a114c01b84ab07d200d4506411b8052114c53280490d3e294c52b8249146100de71d85450d0e03c427f80f280530004014828505060c1c37680370ad211fc2e8402980c20004120811b05e20c24376802908f237fc0de84ab087221b42a4865b12fa16fc46241bd8936166c115836101d6084a014c2f305e2158c253852b049606f405480dd0456354410980291ca906f61a385071aa206f413d424b83fe023c092411b800215a42b2852d023612741894241800200de34080368237108404d811b083d08ee32284ba846700041e34229800219aa10fc399085908667398582842f081434f4037842e152432d863f006d08362a4865b0bc6000410485490cb618fc0008037806e16fc106403791e6243401b8060841b22a41068884842f152410ac65b0bc60822106c037112508263f188451cf62422103c0d71c7e077400a8f3e83ff38842b140719cea11dc03841fd866e01820fac1f503b907ee139831283eb3cfc0f2c5ad036507760e48e968367072433b8432834f0c640ad41978942321204ac0950a9d060641b8901140e1b6c3ea417787b60f9c251415d91da3d543de415592f225841a1899a828b068405e411f90ae1fcc73d8774822f029477d411583ca0e7c030407380e6226a087c05d065a047a085c59515ee12aa07cc3db07b215a200fccdd003d03b628b85150179035629f8ea30aca136c0d38484819b13447438490817f0bc432e4099881a03fc34740939cee0ff40494095835e02fa045c08b0c0d024e23c8f5103960512045c44b087a1e4a039c073089610f43b540738ede111444a401d8eea111444c4001803a00042a1828900e6083c25680f88003024c000801c80e7024c00e82cf00030444000404792661f8409089fa807b115c7504039814201ca015c17700c1007600e803d01261c2408a89c30b9e000415380d100720554762801d007a173c114401d807a011c00e85a5008e00ac4d0405f87c2158a023c047051a0a2c29a803d06460262023c099007a00ac0498e7301aa011c0878117011603b429c80cd03a2017c43b8181102602544b440d5807a0a9a062cd510409026601e8ec502b901f603d8590807b035408a80d50132024c167807d032e042c14e80c50079042e06a807d05520a3401e407d813203541678001012601f40aa82a880fb035404c82cf000211e4798807d03fa07fc085415588f23cc429a852f02a900f616e803d04510626765870682db084c2ea8698812b025424b40d5859e012404982dd005603540b6805e83031ddc3e2875f095e1f6a0b6c1d1133a05b40c0879e80bf074402f4181812a29420b8c99d02db264c272899882bb00ac4c040d5859e000404980cd013300ac16e89808093012406a8577012e026411580a7002e084a02fc05f10fd05560aa885a80bf206c4d1805f092d05662418f3a826b1ac4160401b92fe018400d896281db1504065853701f208240c4408b9ce6022a015c0ed02d200ac52f40ed8126000407681118a7e143c25684dd0a1e14fc02e85a30ac903b601580ad14bd030632f84f109d626ca056c98f0ce9010e19882ca80570b3c000802b008610e423680538f2a11144b64043812600ac0ee84391c820cc4129867309e20b2a015c02b022a014c0218093048212f4198854708b61534088865b0cca0aa431f860503e6)) (q (ReplayFast.packedGroup 6 0x3472082c13902762b3207bc1f9097503be0df835281d3029c05282f680fb068c03e40e78332066c68e40d597560af406a8695027e2a2a06ac2bd0eba29ca066cd8b0b463a42060c87b079a164205fcf330c95026e1328d8a81332ea456381331815025e1ac835701520d2a04ac7bb0fce0d0c3e8409381ee05e2044cdff1cbe158a034c5a508b601a452e408790fa3c0444f404982820b541698049134101de6ff800906ae0ca42314073848e335a02fc8d9036a1e1a021c6a70f6500fe25a84dc806b171c180401b8002006c01f84f5006a07243768061008610e40d58d8707b20ffc0ee81a1082a01cc134827303ea03f40ab84610a0e026c0654043808600d401f84f500c2006c0e486ed023e12b42298f5b1b0e0f641ff81dd0342122c03984b504d232da021c03f09ea018400d8043006b00fc2788253007e13c400d86ed09ea018408f8077095a14fc05f850f01ea00d40b38565078a082c0e2827b021e0f2475e805e80ef0224488407386060c4a02fc5bd0a6d01661e1805e807f021c00d803f00b210e403b85471cf201ca043c01b00b200fc21c878500ef07240d58d8700d611f423f811b1b92081c0d940598a9e196c03b80590b7e21a202cc03f0a9e196c03b85bf00b221642a7865b0b7e198c31c86590bda19842be8875010e0b8c30f4087819a21ba03bc8c10a9e016445886610afa19642f686630c722334463877b0a5208dc13a81a906263c34461405b87de018202cc01b007e153c32d863f00863a6c03040438392114c7ad8d8708da11fc1ff8036807f00fc468403783ba07940b140358a1e12b406a401b8002006c01a800f03e635842788036806b003c00d81f31ac213d40308a25087218ac14b85e70c5e12ec19887ae803700d417f801b0086006c278800f1e5a374448883f908a6059c15d81df040100d600d84f1001e07cc02c803500b6248c060829702ce01dc66f405b89e226e201ac059003613c401a805a80ef178410182e30561016e00781f3006f094c5124035803613d401b806109ce13c401a8996806f016400d84f1001e07cc01b8a25142210f45014037806e006a02cc01b009b13c44664029809a369408c401d81d61da200dc0e9001f000400d800f11de006c007882b13a601dc3e0401b8002003c00d801d00b225240b48029101e016c50281b1087a024c504405b8036003c02c81691292232440784e3020e040471d843900b606c404987e080b7003c00e898480b3006c007801d0a8e0b840734029801e00744f8883111ee1b6c3e5401d801e007402c805b00ee00a43f187d308f201740c54029803a0164007805b00ee1f4c007854b0cc2185400e805900b601dc3f184e3020211e402e8e37081a38ec1988235087200a434587de80b7003c4fe89fb00b613ac4fc805d08f227ba02dc00f09c6041c3e54059801e232200ec80f001f000400e800f02d2016200ec0010039014e20680ff0b2d007600e800f02d20b2c19884e3020238dc02981070f29014e271810100b50076007801d02d21fe41658331066e01842a588c50cb6198c2068e411c6e16e431c8e7f0872040434988c6803b006c00788bd02d20b2c27183310202014a007c01d0002003c04384f113b623c441686db0f85021e007800100b32304271810105960cc471b8962801f006c00e8001001e13c40218059010e1b6c3ce408789e2204202cc4f11311010e2788f2d1206200446e81b1122223e421e85e51c5211ac1718592801f006c00e8001059635841988339066a003c2a586590bda163c02184e303ee0404029809d00b2016e71b880a80b3152c33286050cc618e4330857d0cb6178c2dc81bb1a6a06c430d8d8f0aea15cc2b882e705ca17742db815302de021c2c083b71b7613441e9849480a738dc4a240438036151c02181d105c21384525404391ba235446b87fb1c8210e404a877c801f006c00e82cb066e01846b0833506720cc400080970086138c0808053001e026402c81b100b612b42878e3701a9016e49b8093087a24a202cc9311c6e04ba007c10103ee383c32d86610cca16e43208605013a02640d881050c36363c02c83250992016c1e88575001e17d4308825f0bca0d2204cce371005010e00088b9116e1fdc0d880430125025e45984e3020238dc4904053820238dc4974043887a22d200ec043003a014c27889e90132275a029c01d0002014c271810105960cc404b405380360074000854b0cb616e4165833100a50076021801d09ea0184278801b08a603bc4cf83f919be02640b384ab05c626ac10181a90b8503be278893d013224b200ec00100360b2c198833700c2193408084e3003a152a021c54700862774000801b0a96196c2dc82cb0662014c2718101012f109c71b8439012d014e46987fd11e623b423c8a2b1c6e053408080ef0f01010e2c480010212014c03088cb09c60404021864c8213172c198833700c20424198800108a63904462410989c60404326401d824a00742298e7f1c8214b447f810910a1049665888d480a70cdc165401b8036014c339800111921e647aa880e80a7006c0458052824700043c2409d9c6e25ea029c09d0002014c278811f00ba03d4235834108ea25d208fc4e709e206dc75388a6821707e471e870080a7042c6af81f909c6153402981010d21042e000801b118e152433186391182) (q (ReplayFast.packedGroup 6 0x40471b886c809b21a4010c01100420134717854b09e2280a026c0010042196c2f1804d09e2393c488404d8002008473c88d0804300840fc8a25044239e2010c001009a000401088bd0022048c2a780010cca18144668723036a1dea010c0110002006c0b48e7900423b8c2a740218002006c6268509002205a473c88cd0cc215f426888c08027004c010409983120262051c5d3084902762da81050139027e60481431535027655281431821026e2b68f2905b5025e12d818f055e17341e5408d89d20182045c0ad02e10226133809a80fb039c1ee4077959e063460940698f4200ae034879300ee01843ce83f500561e6c1a180710a720224246840114c101de03881e31d4900ae01585a500e100ae038850f192e00aa038c0710f4101d60b4854a80e31e643cf80010ef601c4045807500ee006c797407782d239e43b2407583c6116a034c7950012004201ec2d7007a01a2038c0090f2901ae70e80f680cf048460440598172016202ec4b10421016605d851a80a71154723402d82663172015c0cd02cd007e25080be8023004400088c7130a007c4c58ea710dd00464c2802b011600444c5402b8056262c01e801c805705a4015801d020225ec04e821906621d5c4c3402b8002138c463401f930a1694008401d803e262c2d2801f13162614008c01d0021007e4ab8965130a0cdc27a82ca80231e5c4c3801108ae255c274896f130e245c4ab8343012d00764c68ec51bda255c00f80ab0039007e2798988803b325c3cb8917131a01f44b780010242231c60f81f910dd0046752898c801311e402e80b50011002e005819d1081002e27484ed10850026000801100123d44016801f001639dc23c801d02fe15043e3831b036e03fc05e80dd081a28ac7168e37016603ec08f8226803b002c0008011003e00247a88e7708f20b8400e8f5b04e200ac71b831b0b3e0c7200ec0091ea211e400e8f5b005702943348e2c803b000400582e1002200247a8802d1cee0c6c00e8cd90179007628b801180123d44016806b08f23a4434d80b10ad214b4231885b033e00440538405073600aa008c4790ad21a6c00580b10a5a216c748800105c2118c73b80091ea200b40cf8011003e064419983c1003a076a008c01104de028c1a3403789da0182016c47907aa0f6c0a7401f88f200240358f51011a007c22981a71455007e004806b1ea21b5423c801f0a5a14e42a084630a4600ae000800b08f213ec2b4828105f2385c13782e1045d007e23c80b1081a33a2004ce7708f2007c00481c702e6216c233852d036e01640dc4009803e000423c808d0d0e11e4029852d08c6002400f802d016a00040468181001612841708453005500b623c801f02fe390c515401f803e1a6c2a08e77005a14540dc402d803e0a542a080ff0165007e00f802d08f215a42b3852d10b6065473b80ec805b007c23c85670a5a118c0048d1d0002002c07080d905c23324015401f805a007c0538036803f0664005801f04e60bda00fc199005a002c058852d10b616ec03380bb04de07340388e9908f2002c748800105c208bc23c84a31d22000400582e1016214b442d8e4d08c6002410f81ab003e02b44cc406788f2002c73b8067017900b672d80df08f2159c2b4852d04ce118c1f0802c80e305d412e406781760afa01bc0d9016a00040058626805b39dc23c84130616378442d400b9cee11e401b800b03860ba40e580bd0a2e15a2005c03708f23d44016800b016207fc2b4852d05e61164231815b1c860ffc09d400b88f201747a8806707fe00b423c80a502be0e9c00180dd014e0fa403584391d3a01d46d18a2b00a605340ad8e430aba009471b82130662002c0c18071138e018427b890b108e278c08488a680e3266403884ed104a23ac4418109137501c645589e71092121c1df400b8016176c038899909da1fa2038c4f709de1f92005c33100e2152432d800b0c320ef43c84071933206f43e287cf0fd21ee46a786130779019e01b8f5100d6114c202402d9ea211e40168dc90ace15a413380e300e100b60b28f5100d600dc23c82ff1cee1234179845905e20f041ff80e301ba035c2e48127083a03e40f28e91104e01dc016403392ee1e7c090891c805b14040308005005a2b7c53680c315b500b60168033013e019c163837c8067095c649402d805a00cc5b941e589f603e623c8e2c806f11e474e80bb015202e40f28f5107aa03e41ed803702bd079605c847903920eac0af41e383c6115c3cf41e38f3a10e42a68799000213c43bd865b0b7e1d920efc8231d9d076e20684651c6e3afc6be41d3958a04c454d400b8016096430541bf80020b820dec7c503b61d7a0ddc001117100de17e803700e314b403841b983de06de23c80b104e6159a0d5c1ab14a906ce6658d49098e34da0d8cccd098a34e20d5c67d0d4906861c58d7283170da403041818082000408c417786e201820b7c36f00c1058e1c1806082bb14e47488e050ac9054e07381d2827f178414c413b804e034471b83ae812f04841ae813b012e3ca41ab8057004e04ac15b413b98ae09f46f3800d19262fa409e8b008207040c47384e511c9040e27984ed1209005e00b8102825f1bb40244125885210bc6304039802600e208fc2b905c1043e662842b1851042608383be81f714dc0f180fb068901f629c807b00fa) (ReplayFast.packedGroup 6 0x2e40138dad083a013c2cf8069000a0f5c1ed84df015212fc376820b059a1a5c0e78019004a0bac17f821b005e1484535825501fa17ec2ef40278b3e01a400283d707b6137c05c86ed004e100419e812d01aa35e41058034804f0e5422d401980d207440df82eb083a035a00ac015004d001604580050802001401e8019072a3a941568117025a284450187eb087e018a01ec019007a24cc00c803d00ee02341ca8ea5127901de00c8937007b001401e4019800a10041ca8ea5003213944cd4025815a01dc6318137161d00667528994800b0d541988005072e0e540508019004a027c00080471211027e02384e500022432012c047018900660458025000e04040238a17027e0ab40038de7008e014c4fe80190fc5009606484e50049006609085ed056a0064262809f18a503260038101008e01ac45640a1800a0e540508ea10115028602380a1126a011c272893c8143011c49c4025808e266a002c005000e360429e8de704a211540238355004a25cc49c87e7012705140908c5302ee2a82012c08d006e011c50d4019893e0384018808e802b1714049811f004a006400a40258dda128420e859f00d22c1c01281a4812717140468008802b128420e859f00d22c1c32380c9002a04a409581a303a9009e2cf802701262ba40bb864719f1024e2cf8027029a055c3238ae4804f009c2cf8aed0126342c0b7864719f9024e2cf8aed02d2065a013cd0501262bb40a781591a1633f40138f288127093c06c8c8500023adc68285c500d2057c67e82a11a16009c20e811f17ba050c09880a10126311a013c417083a01a45ee8165093637e424e8d0519fa32140ac813115da311c02280391ba60034013828e82cb05b4576816502d206846428cfd094205c60ac8d0482db18a42cf84a682bf37bc6b98df902ca057a0b4c41d00d204f45ee4165882e01320afc0a91a0a342c0a7824f15d9056e023802081fb0d7407e4061870e01820acc36b00c1055e1b6806082a70d8c030415187ea01820a7c38100c105361c28060828b110c03041438686018209dc43b00c1049e2798060803b119400e412588ce0072087c469003901f6023807c816b011c0a940b180fe02c2039c12700e62d541218b5e80e702d403940e781ce04940878c58824b130409240e781ce31642158d3e821f043c21584c31a7904e67ae8424826707a40b6412799422cf41228ca882470fb403040098012264a050c009014100ee004803a80670024019411f8012266208dc00914010426004894c820b002442440ff8012233a07ec00909f103ee00488ae81f3002451040f7801227aa076c00913410396004887681c700244ce4071801224ea024c009109900860048912801f1bec004c009001e00842a386731d021814008804912923ba40384009803a00840048994801f003c01089948197103400e4075830601a2026c46300390086026802100ea39f4023899e811f28ac00e4075809a0084023808e809b21e4026800910d90136000804d02d201d432d863f0bc6213c00e840d096e132c14c40c39c76007205ecda31bc5009601284888017002c03040b38a7200042d280ee80d707e403540a58002005a050c8fb020e20ca048ce370039021675c8228808f002400ec047003a25f2023c97f008e02f2037c0c300210126438899104f2252201dc99303f2233a016c02d1611006e07181b2801f003c00d80750cc215f4626850905de05a400782d302820c3c13a85270e6100ae13381fa8037006c4be400f9ce6000401580090092006c00781f3016500ae0158009090200ec241846b08b201bc0d48e730282006c339854d0cc618e4249801080df046c189403b805611ac00480010142029c0e2828506260bbc2b0801b0abe19cc2a6865b0bc6186401d8e7108be055c03c85070196024403780e507d235fc008403b874e11c40be817b010a040414c801111de0eec466402b81ee00ec0e28e8b01f20294181831305c63a7400d80090ce63a040f58919005636344b8403b81f23a2c17d803b0ad214b40ac80ec81f30eac715860881ef003c0f980091d3a006c00080b38ce602ca073c4291121038e0d884c30982330a06fc0fd02f1035e5838068805f054401740c391c223a2060c31b09bd02ee31085ed024222046c6401d8f2a02f44c18ec505be035c16b80df12fe02ec27989830a7200744f689a5018603040718133086a0b8c70a401d8176035c4c182d701be25fc279801d1d4a02ec1fa80c1026e0484490860d04f22172060c0bb07ea260c29c866d06ba030462e401d8176035c1ae801c81bf0b5c06b898312fe02ec27982df01be01f444380e314a2291c090892b036a2482071c9830a72154c05d835d13da26941fa81b50182325206fc2df01ae02ec4bf84f306ba260c4438aa501c604844f680df1349038e1ae892b1242037e1fa81b5161202fc56640d783c2260a061cea5130502ee4bf8983017a02ec023c97d130213c402340bd8002231205dcd1900c102d61228249194102ce51288c881630f640a240ad80ee04e40a18aa68137026c03040ab86be0182026c04d00360084432404d804221ac0268021002238bc21e86630cca18e430280ab0d961b1c3c481b51c6208dc2f283eb07e6364c182846f047102ae00880210156006c439811110f102ae2a384e70b960cc403881b5073a)))) (q (q (ReplayFast.packedGroup 6 0xf9200fc00b004a039400580b9015a007c25680d301e20094000809f01de136c6f4821d0d5a105c0688232807f027c256803e8077034c31680c30096023a01bc51907c602f2011c03b0165002e013800b025a008c04f80b7006e02bc2ec4037801602ac049800c8017002c073806300b6015c044801101f606d401b814301ee24d40468c8501ea33f201bc9fd01ce015c031803701f2064c44e40fb81f2039c03187e3011a064c3bc4037806e274207cc0e700c6016c02b8089000222ec3bd8011000206d447e80f78286048461f8c0501eb034c1ac40e7812602aa031c0570016266a02dc08b00b6002c031405b8c06002c02d40b391120544447408980b202aa042c99b12f2039c381402980520212004c0b3001101b604480088007000c03640bf800602fa078c003195901f6001807d0011007e001801e816b002400180b481db000c0ae800881d3000c07440878006021a066c003019a002202fc00300bd03960018110815f000c05740e38d52002206ec8870011036e0018d6a8063000c01840d78cce002206acd810011031e00180c681a7000c79940c99ca60022062cd9f0011030676e8008817b3a4400440bb9d4a002205ccded001102c66c18008815b37ac00440ab8ab20022051c553001102862a88008813f14ec00440958a720022049c4570011022e0018942810b000c3fd407780060a1a038c0030399019e00181d080c7000c3d440618006237202ec0031165016e001892480b3115400440559996325462e85a11a35014e0a584988097000c025401d80120b5c726807b003900d66fc804880573ca430e402991a2000c3bd8029035a011c0e8802b001237b4023840100de293a015c04d0012011c00885390ef606b43bf86a9005623e448581430b4a06ec33680668057002402380110a7205447188055080618dc17182790afa1594284802b006e2152015c04700560042014c0030ef6250c46e88df008e00440e881af0052236c02680370069013668c8008806b00243548143192500a6001800912861dec0238011087e06bc6f681510a6218d431885af0b4a000c00489430ef6011c008843f0a7222cc3368121017630440bb8148800f001c00440278b4a0022012c2d70011008e2aa8008802b002429c80591e0d002e76280088007002416f80091c8e00a400180230d2e115c75b800a80070024723805d0005002e00480291c8e115c74480348007002400580150b4a1dd400480231c8e115c001805310c22264450885708e61fca00ac0090016325c097800900520cc4723845700a610e401387730ee21dac3b780150286054401240278012391c01184570006014c013812700c20042013c89f10a6217c3f88473112d002e00482d5009a002472384570006325c014841d0662008c0298ec5004e016c00581070022040c030400b80123b14005883f00c30544682405b80b6002c421810b1001016e08389108087010c3f0808d0fc9010e0938042809b0024723802300a6016c6bc80bd001200a472386290046014c2d98c97009a176202dc0091c8e115c0118029192e3ca420e805300b6368c004405b826a1d8404a8be316ea05ac646403b8246016c450402980120b7c01d83170012391c22b828500523d7404840298122002416a82df192e008c72384570006005c014822c8077002416f802300a600ec0048ec50bf201360c3808e80770024723802300a616cc6d0852d192e0b7c16a845701461762011c00905be0024030804d0aaa14b421281131d123b1416a8e4708ae00ec188831701b6392c0be860f004602aa01dc009009a155429684251d8a014c01d40618012391c02ec45700a61002026c00905be00240298e4708ae3a2432a824f080200d6794805d006a013467e405d95da2b94002803480af3a24004404d82c633da025c17303a101266b9803c80130024076403b819605cc0e2808f021e00ec1e1403d8196013201dc0b71b2900ce0b0810e801f140c0874009801204240238011000203fc07180e5007a06d4034400981ca000407f800f01c60504004803b0c86047c29f80cb0cda02140198a3e807b1c8c2ff85e3052e07e40044035806a05dc0c58ae6806b05c4576402f94fe2fb40bb8be280570544292401d9dfa0072013cbdd004e2f547948bd702ee062c53c8bd901ba093a013c23102a62f6402b8bd6804b12dc30b8060804300846468c9502ee2b1a010c02102b2062c5664021958a058c64940198132060c0b1818b03a500563ba81270ee1001600c8005002a0e546f54019802a001429d8d8108010056002801900420cf4027804b063200243238001024e046c4668069004a080c1078071002a3cf415a810501a617ba012c6ed0182014200ac019037e0052010c0210032001428680f5074e002419880250002056c07b8049023a03ea012c0210642009c19f4021801200840938389000a009c00481270c7a11440008024804f0e2419d839500320ffc1cb80050dda0b3402e820b09be009c0e481dd0cde00ac0584027837e098a012c11901e2043a010c50d000a03d407c401988020e2419e80050c7a00647348389072a0e5c0048005066203d411e804d011e09dc21081010002082c11581f3047617ac14d8020803300141eb83db09be083c1eb80b9001201a42cf8027083a36b400c812700e2024c08d40198676) (q (ReplayFast.packedGroup 5 0x3740718001012a077c41180c1067e04cc028804500da036c03b801901d2010c09a80551611004e00c8068801f001c05d800b01c6009c0238001012a100400e841d0832004c25c80170d5a061409c8041014e35f400780ec803b001c013800b0002025406580910266208c068833f01d600cc028829300da14dc28180ec80370cc400380950176002c071800d0d5a032c09c80a70122040475b805b00c6019421c807900360074102815300e50076023889f010e1dc40118052803707f443481f9040a08c4431400d800e011c200400b809a001e013899512d6002c00f899b000e123400680d304fa1e846bb801b012617f420e8629011a048c016802e8037001c005848d00750036003848d0016007c069803102aa048c0fe80bf06b2347a005c007091a002c049801d03b2032c061841f0676006c25e800d0b0d006e00580930196107c19880c30202006a00ec00b0126032c061808f007a107c08082770662003425e801b80d621e2006c0a50185002e0058007091a1002005c007091a002c2c680cb001a093c09c400d803a019c0058007091a006c03d858d0d5a10740068068803700042f98df6801b032c2128035049e0062005c0cb003a01243d0800d0d5a107400580198032012c04c400d803a0034024806700fe37f2006c01d00ce000400685f306ad003600e800700561094006802102aa1e8400d8afb027a2f8a00dc48f009604f457f400d80ce001c006801b049d00ae03380071bce107408a8139003701fc05380a91bd225e44cd81550f42006c62c812102a224f200ec007091a028c296809f084200ac6f3801d013601fc7ae80a70152163428e8084803b028c04f802b0a5a107c003800512f2055409d8d3c800f263400e805700e2001c1288de700b2028c296841f000a013a038c98d003a015c02c80a3000e14b46f38e7f000a0e5c027c09d0f4100764c68059003a263402c80a3000e14b4027841e803b007420f852d0145015e02c84aa8063024c79580c4803b030c19d801f003a0d6c1aa8e0101ae034a00ec41b067a015c02d807f00fa0364018801c80d7265403588d0803b023c087819b07be18b41e1807101620324135852f0101002e00e800a80ff087400540678142002a031c2250015016e111800a80af013c19d8ea901c2031c018808e809f013c00080570ba6007c04780c70135015e0b98d7c803f027c00f80d500cd012e025818b02c629f2025ca8502b22fa201fc03f0462054c68a403f9a26062c6884025997a32fc0c58cc0803f02b404f801f0192127401f81c70382009201fc07f01060492012c00b095a0094000809f096a00fc26d81e70be6) (ReplayFast.packedGroup 3 0x1dec3368005003e005a002c019000a060a005c01d0016001c0008027012a208c0078013808a0cfa007c007004e025400e800f003e19b405d841d0026001403a4013800e009c04a866d0016003c00d801d0176107400f8012803b003c0038027012a00740658091019a08cc26780f2803b001c0b3800e8037001c004c0370011003e0058007004e011c000809501c602ec21c801b001e100400b86ad00ca01f40318eb700b600e403f80250006040420c810d02263d7406780e9052607b414c81d70bd216c400e8043007e025c0a3401d808e100469482050045000e0038027012a109406f8002802f001c0238401004e))) (q (ReplayFast.packedGroup 2 0x230c45888cd119204840938c108013001c0008027000a02544118012800b001c00080270012002c3bd80950cda003405a800f0d5a028c20e80048013001c00480e2801f009c0238015081100360038001004e025405480ef001e0034356400f800e0254007841d0145003e00380950002009c05480ef0016) (q (ReplayFast.packedGroup 1 0x4401380950cda1dec002807d1d6e0024037800d00be06d4045805d005201840908003024e094462e400d800e0004013800500fa002c3bd80950cda) (ReplayFast.packedGroup 0 0x7009a001c00080470016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20031 : (runProg 6 (evenMask 217) (s20031,get4 s20031 0) p20031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6171 := (m.poolC false [10, 12] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s20031 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4949 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R Z5814 u107 107) u120 120),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R (R Z2077 u102 102) u120 120),Z7189,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3616⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5247 u86 86) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u20 20),Z6744,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2441,(R Z7449 u28 28),Z2441,Z2441⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z440,(R (R Z5396 u45 45) u63 63),Z440,Z440⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6867 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u118 (R u117 Z2755 117) 118),(R Z7754 u28 28),(R u118 (R u117 Z2755 117) 118),(R u118 (R u117 Z2755 117) 118)⟩,Z4422⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5564 u29 29) u45 45) u93 93),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1836,(R Z7036 u116 116),Z1836,Z1836⟩,Z3339,(R (R Z4788 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4994 u45 45),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),(R (R Z5872 u63 63) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7214,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3716⟩,⟨⟨(R u71 Z318 71),(R (R Z5295 u86 86) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1322,Z6760,Z1322,Z1322⟩,⟨Z2498,Z7505,Z2498,Z2498⟩,Z4093⟩,⟨⟨Z503,(R Z5435 u45 45),Z503,Z503⟩,⟨(R u65 Z1692 65),Z6903,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2885,Z7799,Z2885,Z2885⟩,(R Z4546 u102 102)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5586 u29 29) u63 63) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1868 u116 116),(R Z7066 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3390,(R (R (R (R Z4825 u29 29) u63 63) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5042 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R u61 (R Z6195 u28 28) 61),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2250,(R Z7252 u28 28),Z2250,Z2250⟩,Z3780⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5329 u29 29) u93 93) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1385,(R Z6783 u28 28),Z1385,Z1385⟩,⟨Z2619,(R Z7610 u116 116),Z2619,Z2619⟩,Z4294⟩,⟨⟨Z561,(R (R (R Z5510 u29 29) u93 93) u102 102),Z561,Z561⟩,⟨Z1765,Z6954,Z1765,Z1765⟩,⟨(R u121 Z3057 121),(R Z7830 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4702⟩,⟨⟨Z788,(R (R Z5686 u45 45) u63 63),Z788,Z788⟩,⟨(R u7 Z1981 7),Z7100,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3471,(R (R (R Z4853 u76 76) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5219 u86 86) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R u61 Z6635 61),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2336,(R Z7288 u116 116),Z2336,Z2336⟩,Z3862⟩,⟨⟨(R u71 Z369 71),(R Z5352 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1443 u76 76),(R Z6839 u28 28),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2663 u116 116),Z7713,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4370 u29 29) u93 93)⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5531 u29 29) u63 63) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1820,Z6987,Z1820,Z1820⟩,Z3257,(R (R Z4750 u63 63) u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5741 u102 102) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2019 71),(R Z7143 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3563,(R (R (R Z4891 u76 76) u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4967 u29 29) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5825 u45 45) u114 114) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2081 u120 120),Z7195,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3642⟩,⟨⟨Z267,(R (R Z5261 u86 86) u102 102),Z267,Z267⟩,⟨(R u121 Z1265 121),Z6748,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2452 u107 107),Z7461,(R Z2452 u107 107),(R Z2452 u107 107)⟩,(R (R Z4026 u76 76) u114 114)⟩,⟨⟨(R Z462 u42 42),(R (R Z5407 u63 63) u114 114),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1638,(R Z6876 u116 116),Z1638,Z1638⟩,⟨Z2825,(R Z7763 u28 28),Z2825,Z2825⟩,Z4462⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5569 u29 29) u93 93) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1845,(R Z7043 u28 28),Z1845,Z1845⟩,Z3355,(R (R (R Z4799 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5004 u45 45) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R u61 Z6003 61),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2194,Z7220,Z2194,Z2194⟩,Z3750⟩,⟨⟨(R u71 Z322 71),(R (R Z5306 u63 63) u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6766,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2505 u128 128),Z7515,(R Z2505 u128 128),(R Z2505 u128 128)⟩,(R Z4110 u120 120)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5476 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1700 65),(R Z6907 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7810 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4610 u107 107) u120 120)⟩,⟨⟨Z758,(R (R Z5626 u45 45) u114 114),Z758,Z758⟩,⟨(R u117 Z1909 117),Z7077,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3422,(R (R Z4837 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5054 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R u61 Z6299 61),Z1088,Z1088⟩,⟨Z2260,Z7261,Z2260,Z2260⟩,Z3789⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5334 u29 29) u93 93) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,Z6789,Z1391,Z1391⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z7616 u116 116),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,(R (R Z4314 u29 29) u93 93)⟩,⟨⟨(R Z571 u28 28),(R (R (R Z5515 u29 29) u93 93) u114 114),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1787,Z6960,Z1787,Z1787⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z7848 u116 116),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,(R Z4730 u63 63)⟩,⟨⟨Z800,(R Z5696 u114 114),Z800,Z800⟩,⟨(R u7 Z1990 7),Z7113,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3498,(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z5224 u29 29) u86 86) u93 93) u102 102),Z163,Z163⟩,⟨(R u71 Z1167 71),(R (R u61 Z6711 61) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7353 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3868⟩,⟨⟨(R u1 Z389 1),(R Z5360 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z6844 u28 28),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2669,(R Z7736 u28 28),Z2669,Z2669⟩,(R (R Z4376 u29 29) u93 93)⟩,⟨⟨Z657,(R (R (R Z5540 u29 29) u93 93) u102 102),Z657,Z657⟩,⟨Z1824,(R Z6993 u28 28),Z1824,Z1824⟩,(R (R Z3261 u125 125) u128 128),(R (R (R Z4773 u76 76) u86 86) u102 102)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5751 u63 63) u102 102) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2030,(R Z7156 u116 116),Z2030,Z2030⟩,Z3569,(R (R Z4901 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4976 u29 29) u93 93) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R (R Z5851 u63 63) u120 120),Z958,Z958⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7200 u116 116),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3651⟩,⟨⟨Z284,(R (R Z5266 u86 86) u102 102),Z284,Z284⟩,⟨(R u121 Z1277 121),Z6752,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7471,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R Z4042 u76 76)⟩,⟨⟨Z483,(R (R Z5416 u63 63) u120 120),Z483,Z483⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6881 u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u117 Z2863 117),Z7769,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4482 u45 45)⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5574 u29 29) u93 93) u114 114) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1851,Z7050,Z1851,Z1851⟩,Z3376,(R (R (R (R Z4815 u29 29) u76 76) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5023 u107 107) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R u61 Z6095 61) u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z2210 u41 41) u59 59),Z7241,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3758⟩,⟨⟨(R u71 Z327 71),(R (R Z5313 u29 29) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6772,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2548 121),(R Z7550 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4206 u86 86)⟩,⟨⟨Z547,Z5489,Z547,Z547⟩,⟨Z1712,(R Z6915 u116 116),Z1712,Z1712⟩,⟨(R u121 Z2961 121),(R Z7821 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4640 u45 45) u120 120)⟩,⟨⟨Z774,(R Z5637 u63 63),Z774,Z774⟩,⟨Z1925,Z7082,Z1925,Z1925⟩,Z3437,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5200 u45 45) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R (R u61 Z6343 61) u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2268 u42 42),Z7273,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3829⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5339 u29 29) u63 63) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1424,Z6802,Z1424,Z1424⟩,⟨Z2655,(R Z7628 u116 116),Z2655,Z2655⟩,(R Z4326 u102 102)⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R (R (R Z5521 u29 29) u93 93) u102 102),(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1803,Z6970,Z1803,Z1803⟩,Z3107,(R (R (R Z4737 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z807 u76 76),(R (R Z5706 u63 63) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1996 7),(R Z7126 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3517,(R (R (R Z4875 u63 63) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R (R Z5229 u29 29) u86 86) u93 93) u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1174 71),Z6732,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2423 u45 45),Z7420,(R Z2423 u45 45),(R Z2423 u45 45)⟩,(R (R Z3919 u29 29) u93 93)⟩,⟨⟨(R u65 Z418 65),(R (R Z5370 u102 102) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1588,Z6856,Z1588,Z1588⟩,⟨Z2677,(R Z7742 u28 28),Z2677,Z2677⟩,(R (R (R Z4398 u29 29) u93 93) u114 114)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5553 u29 29) u93 93) u107 107) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1828,(R (R Z6999 u28 28) u116 116),Z1828,Z1828⟩,Z3321,(R (R (R Z4778 u76 76) u86 86) u114 114)⟩,⟨⟨Z859,(R (R Z5796 u107 107) u114 114),Z859,Z859⟩,⟨Z2044,(R Z7168 u116 116),Z2044,Z2044⟩,Z3575,(R (R Z4931 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4985 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),(R (R Z5860 u114 114) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u106 Z2166 106),Z7208,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3672⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5282 u86 86) u107 107) u120 120),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z6756,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7484 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z4062⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5425 u29 29) u93 93) u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1659,Z6889,Z1659,Z1659⟩,⟨Z2868,(R Z7780 u116 116),Z2868,Z2868⟩,(R Z4502 u120 120)⟩,⟨⟨(R u71 Z739 71),(R (R Z5579 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1859,Z7061,Z1859,Z1859⟩,Z3384,(R (R (R (R Z4820 u29 29) u76 76) u93 93) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5036 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),(R u61 Z6151 61),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2242,Z7247,Z2242,Z2242⟩,Z3762⟩,⟨⟨(R u71 Z331 71),(R Z5324 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,Z6776,Z1368,Z1368⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R Z7595 u28 28) u116 116),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,(R (R Z4258 u29 29) u93 93)⟩,⟨⟨Z553,(R Z5502 u63 63),Z553,Z553⟩,⟨Z1731,Z6947,Z1731,Z1731⟩,⟨(R u121 Z3045 121),Z7826,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4682 u114 114) u120 120)⟩,⟨⟨Z780,(R (R Z5651 u63 63) u120 120),Z780,Z780⟩,⟨(R (R Z1945 u46 46) u54 54),Z7089,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3452,(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5208 u29 29) u86 86) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R u61 (R Z6539 u28 28) 61),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2285,Z7277,Z2285,Z2285⟩,Z3858⟩,⟨⟨(R u71 Z365 71),(R Z5346 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1431 84),Z6825,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2659,Z7639,Z2659,Z2659⟩,Z4350⟩,⟨⟨Z638,(R (R (R Z5526 u29 29) u93 93) u114 114),Z638,Z638⟩,⟨(R Z1816 u107 107),Z6977,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z4744 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5731 u45 45) u63 63) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2012 71),(R Z7132 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3545,(R (R Z4886 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5234 u29 29) u63 63) u86 86) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R Z6738 u28 28),Z1197,Z1197⟩,⟨Z2430,(R Z7444 u28 28),Z2430,Z2430⟩,(R Z3990 u76 76)⟩,⟨⟨(R u65 Z428 65),(R (R Z5387 u107 107) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1603 u93 93),(R Z6861 u116 116),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2691 u20 20),(R Z7750 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R (R Z4414 u29 29) u93 93)⟩,⟨⟨(R Z700 u110 110),(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1832,Z7021,Z1832,Z1832⟩,Z3327,(R (R (R Z4783 u63 63) u76 76) u86 86)⟩,⟨⟨Z882,(R (R Z5802 u107 107) u114 114),Z882,Z882⟩,⟨Z2054,Z7181,Z2054,Z2054⟩,Z3611,(R (R Z4938 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4958 u45 45),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R (R Z5815 u63 63) u107 107) u120 120),Z917,Z917⟩,⟨(R Z2078 u102 102),Z7191,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3618⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5256 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1213 84),Z6745,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2443,(R Z7450 u28 28),Z2443,Z2443⟩,(R (R Z4018 u45 45) u76 76)⟩,⟨⟨Z443,(R Z5400 u120 120),Z443,Z443⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6870,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2757 117),(R Z7760 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4434 u107 107)⟩,⟨⟨Z705,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93),Z705,Z705⟩,⟨Z1837,Z7037,Z1837,Z1837⟩,Z3351,(R (R Z4790 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4997,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1010 84),(R u61 Z5959 61),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7215,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3719⟩,⟨⟨(R u71 Z319 71),(R Z5296 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1328,Z6761,Z1328,Z1328⟩,⟨(R (R Z2501 u110 110) u128 128),Z7507,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z4095⟩,⟨⟨Z509,(R Z5440 u120 120),Z509,Z509⟩,⟨(R u65 Z1694 65),Z6904,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2888,Z7800,Z2888,Z2888⟩,(R Z4594 u107 107)⟩,⟨⟨(R u71 Z748 71),(R Z5606 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1869 u116 116),Z7069,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3410,(R (R Z4830 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5044 u114 114) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R u61 Z6215 61),Z1077,Z1077⟩,⟨Z2251,(R Z7253 u28 28),Z2251,Z2251⟩,Z3782⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5331 u29 29) u93 93) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,Z6785,Z1388,Z1388⟩,⟨Z2620,Z7613,Z2620,Z2620⟩,Z4306⟩,⟨⟨Z564,(R (R (R Z5512 u29 29) u93 93) u107 107),Z564,Z564⟩,⟨Z1773,Z6955,Z1773,Z1773⟩,⟨(R u121 Z3059 121),Z7831,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4706 u63 63)⟩,⟨⟨Z794,Z5691,Z794,Z794⟩,⟨(R u7 Z1984 7),Z7106,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3472,(R (R (R Z4856 u76 76) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5221 u63 63) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),(R (R u61 Z6647 61) u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7289,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3863⟩,⟨⟨(R u71 Z370 71),(R Z5354 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1553,(R Z6840 u28 28),Z1553,Z1553⟩,⟨(R Z2664 u116 116),Z7714,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4373 u29 29) u93 93)⟩,⟨⟨(R Z651 u93 93),(R (R (R (R Z5534 u29 29) u45 45) u93 93) u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1821,Z6988,Z1821,Z1821⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4769 u76 76) u86 86)⟩,⟨⟨(R u65 Z845 65),(R (R Z5744 u102 102) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2021 71),Z7153,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3564,(R (R (R Z4893 u63 63) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4971 u29 29) u45 45) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5827 u45 45) u63 63) u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2082 u102 102) u120 120),Z7197,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3644⟩,⟨⟨Z268,(R (R (R Z5262 u86 86) u102 102) u114 114),Z268,Z268⟩,⟨(R u121 Z1270 121),Z6749,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2453 u107 107),(R Z7466 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,(R Z4030 u76 76)⟩,⟨⟨Z472,(R Z5409 u120 120),Z472,Z472⟩,⟨Z1640,Z6878,Z1640,Z1640⟩,⟨Z2831,(R (R Z7764 u28 28) u116 116),Z2831,Z2831⟩,(R Z4466 u63 63)⟩,⟨⟨(R u7 Z714 7),(R (R Z5570 u29 29) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1846,Z7046,Z1846,Z1846⟩,Z3357,(R (R Z4802 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5006 u102 102) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R u61 Z6023 61) u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2196,(R Z7225 u116 116),Z2196,Z2196⟩,Z3754⟩,⟨⟨(R u71 Z324 71),(R (R Z5310 u86 86) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6767,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7517,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z4114⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5481 u45 45),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1701 65),Z6910,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2955 121),(R Z7813 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4614 u107 107)⟩,⟨⟨Z759,(R (R Z5629 u45 45) u120 120),Z759,Z759⟩,⟨(R u117 Z1911 117),Z7078,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3428,(R (R Z4838 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5055 u63 63) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u61 (R Z6311 u28 28) 61),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2261,(R Z7263 u116 116),Z2261,Z2261⟩,Z3800⟩,⟨⟨(R u7 Z341 7),(R (R Z5335 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1392,Z6790,Z1392,Z1392⟩,⟨(R (R Z2637 u49 49) u59 59),(R Z7625 u116 116),(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩,(R (R Z4315 u29 29) u93 93)⟩,⟨⟨(R Z572 u28 28),(R (R (R Z5518 u29 29) u93 93) u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1788,Z6964,Z1788,Z1788⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z7851 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,(R (R Z4734 u76 76) u86 86)⟩,⟨⟨Z804,(R Z5699 u120 120),Z804,Z804⟩,⟨(R u7 Z1992 7),(R Z7116 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3500,(R (R (R Z4870 u76 76) u107 107) u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R (R Z5226 u29 29) u86 86) u93 93) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1169 71),Z6716,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2401,(R Z7393 u116 116),Z2401,Z2401⟩,Z3875⟩,⟨⟨(R u1 Z392 1),Z5361,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1584,(R Z6845 u28 28),Z1584,Z1584⟩,⟨Z2671,(R Z7737 u28 28),Z2671,Z2671⟩,(R (R (R Z4386 u29 29) u93 93) u107 107)⟩,⟨⟨Z663,(R (R (R (R Z5541 u29 29) u63 63) u93 93) u102 102),Z663,Z663⟩,⟨Z1825,(R Z6995 u28 28),Z1825,Z1825⟩,Z3317,(R (R (R Z4775 u76 76) u86 86) u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R Z5752 u63 63) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2032,Z7157,Z2032,Z2032⟩,Z3570,(R (R (R Z4902 u63 63) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4977 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R (R Z5854 u114 114) u120 120),Z969,Z969⟩,⟨(R u121 Z2126 121),Z7201,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3653⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5267 u63 63) u86 86) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1282 u93 93),Z6753,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7472 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R (R Z4046 u63 63) u76 76)⟩,⟨⟨(R u106 Z484 106),(R Z5417 u63 63),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6884,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u117 Z2864 117),Z7771,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4486⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5575 u29 29) u93 93) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1853,(R Z7051 u116 116),Z1853,Z1853⟩,Z3378,(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5027 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R u61 Z6103 61),Z1023,Z1023⟩,⟨(R (R Z2212 u41 41) u59 59),Z7243,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3759⟩,⟨⟨(R u71 Z328 71),Z5314,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6773,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7592 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z4234 u86 86)⟩,⟨⟨Z548,(R (R Z5496 u114 114) u120 120),Z548,Z548⟩,⟨Z1715,Z6916,Z1715,Z1715⟩,⟨(R u121 Z2962 121),Z7823,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4642 u45 45)⟩,⟨⟨Z775,(R Z5638 u114 114),Z775,Z775⟩,⟨Z1928,Z7083,Z1928,Z1928⟩,Z3439,(R (R Z4843 u76 76) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R Z5202 u86 86) u114 114),Z88,Z88⟩,⟨(R u7 Z1137 7),(R (R u61 Z6395 61) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2279 106),Z7274,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3830⟩,⟨⟨(R u71 Z362 71),(R Z5341 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1425 84),Z6807,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2656,(R Z7630 u116 116),Z2656,Z2656⟩,(R Z4334 u107 107)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R (R Z5523 u29 29) u93 93) u107 107),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R Z1813 u107 107),Z6971,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4739 u76 76)⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5719 u102 102) u107 107) u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1997 7),Z7127,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3519,(R (R (R Z4877 u45 45) u76 76) u114 114)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z5230 u29 29) u86 86) u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1175 71),Z6733,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z7421 u116 116),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,(R Z3971 u63 63)⟩,⟨⟨(R u65 Z421 65),(R (R Z5372 u63 63) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1589,Z6858,Z1589,Z1589⟩,⟨Z2678,(R Z7743 u28 28),Z2678,Z2678⟩,(R (R Z4402 u29 29) u93 93)⟩,⟨⟨Z679,(R (R (R Z5554 u29 29) u93 93) u107 107),Z679,Z679⟩,⟨Z1829,(R Z7014 u116 116),Z1829,Z1829⟩,Z3323,(R (R Z4779 u76 76) u86 86)⟩,⟨⟨Z864,(R (R Z5799 u107 107) u120 120),Z864,Z864⟩,⟨Z2045,(R Z7170 u116 116),Z2045,Z2045⟩,Z3579,(R (R Z4934 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4989,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z5861 u63 63) u114 114) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u106 Z2171 106),Z7210,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3675⟩,⟨⟨(R u7 Z314 7),(R (R Z5283 u86 86) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z6757,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2485,Z7485,Z2485,Z2485⟩,(R (R Z4066 u29 29) u93 93)⟩,⟨⟨Z493,(R (R (R Z5428 u29 29) u93 93) u120 120),Z493,Z493⟩,⟨(R u1 Z1663 1),Z6890,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2869,(R Z7789 u116 116),Z2869,Z2869⟩,Z4506⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5580 u29 29) u63 63) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1862,Z7063,Z1862,Z1862⟩,Z3385,(R (R (R Z4821 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5037,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1048 u29 29) u53 53),(R u61 Z6171 61),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z2247,(R Z7248 u28 28),Z2247,Z2247⟩,Z3763⟩,⟨⟨(R u71 Z332 71),(R Z5326 u63 63),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,(R Z6777 u116 116),Z1373,Z1373⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z7596 u28 28),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z4262⟩,⟨⟨Z555,(R Z5506 u120 120),Z555,Z555⟩,⟨(R u106 Z1740 106),Z6948,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z3046 121),Z7827,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4686 u114 114)⟩,⟨⟨Z782,(R Z5661 u102 102),Z782,Z782⟩,⟨(R (R Z1948 u46 46) u54 54),Z7090,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3455,(R (R Z4848 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5211 u86 86) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R u61 (R Z6543 u28 28) 61),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7284,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3859⟩,⟨⟨(R u71 Z366 71),Z5347,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1433,(R Z6827 u116 116),Z1433,Z1433⟩,⟨(R Z2660 u116 116),(R Z7641 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4358 u120 120)⟩,⟨⟨(R Z646 u93 93),(R (R Z5527 u29 29) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1817 u107 107),Z6978,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3254,(R (R Z4745 u76 76) u114 114)⟩,⟨⟨(R u1 Z817 1),(R (R Z5735 u102 102) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2013 71),(R Z7133 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3546,(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5236 u86 86) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1202,Z6739,Z1202,Z1202⟩,⟨Z2431,(R Z7445 u28 28),Z2431,Z2431⟩,(R (R (R Z3994 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z430 65),(R Z5388 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1604,Z6864,Z1604,Z1604⟩,⟨(R u118 (R u117 Z2748 117) 118),(R Z7751 u28 28),(R u118 (R u117 Z2748 117) 118),(R u118 (R u117 Z2748 117) 118)⟩,(R (R Z4416 u29 29) u93 93)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5559 u29 29) u45 45) u93 93),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1833,(R Z7029 u116 116),Z1833,Z1833⟩,Z3333,(R (R (R Z4785 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5804 u107 107) u114 114) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2055,Z7184,Z2055,Z2055⟩,Z3613,Z4939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4959,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),(R (R Z5817 u45 45) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z7192 u28 28),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3619⟩,⟨⟨Z247,(R (R Z5257 u63 63) u86 86),Z247,Z247⟩,⟨(R u84 Z1225 84),(R Z6746 u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2449 u107 107),(R (R Z7451 u28 28) u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4022 u76 76)⟩,⟨⟨Z446,(R Z5403 u114 114),Z446,Z446⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6874,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2761 117),(R (R Z7761 u28 28) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4446 u114 114)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5566 u29 29) u93 93) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1838,Z7038,Z1838,Z1838⟩,Z3352,(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5000,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),(R u61 Z5963 61),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7216,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3722⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5300 u86 86) u114 114) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6762 u116 116),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7508,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4098 u114 114)⟩,⟨⟨Z514,(R Z5442 u63 63),Z514,Z514⟩,⟨(R u65 Z1695 65),Z6905,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7801 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R u71 Z749 71),(R (R Z5617 u45 45) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1870 u116 116),(R Z7072 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3413,(R (R Z4832 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5046 u63 63) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R u61 Z6219 61),Z1079,Z1079⟩,⟨Z2252,(R Z7254 u28 28),Z2252,Z2252⟩,Z3783⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5332 u29 29) u45 45) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,Z6786,Z1389,Z1389⟩,⟨Z2623,Z7614,Z2623,Z2623⟩,(R Z4310 u63 63)⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5513 u29 29) u45 45) u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1779,(R Z6957 u116 116),Z1779,Z1779⟩,⟨(R Z3069 u107 107),(R Z7844 u116 116),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4722 u120 120)⟩,⟨⟨Z798,(R Z5693 u114 114),Z798,Z798⟩,⟨(R u7 Z1986 7),Z7107,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3473,(R (R Z4857 u76 76) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5222 u29 29) u86 86) u93 93),Z141,Z141⟩,⟨(R u71 Z1163 71),(R (R u61 Z6695 61) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7290 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3864⟩,⟨⟨Z386,(R Z5357 u114 114),Z386,Z386⟩,⟨Z1558,(R Z6841 u28 28),Z1558,Z1558⟩,⟨Z2667,(R Z7716 u116 116),Z2667,Z2667⟩,(R (R Z4374 u29 29) u93 93)⟩,⟨⟨Z652,(R (R (R Z5535 u29 29) u93 93) u102 102),Z652,Z652⟩,⟨Z1822,(R Z6990 u116 116),Z1822,Z1822⟩,(R (R Z3259 u125 125) u128 128),(R (R (R (R Z4770 u29 29) u76 76) u86 86) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5745 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2022 71),Z7154,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3566,(R (R Z4895 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4972 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5836 u45 45) u63 63) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7198,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3645⟩,⟨⟨Z269,(R (R Z5263 u86 86) u102 102),Z269,Z269⟩,⟨(R u121 Z1271 121),Z6750,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2454,Z7469,Z2454,Z2454⟩,(R (R Z4037 u76 76) u120 120)⟩,⟨⟨(R u106 Z473 106),(R Z5411 u63 63),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1649,(R Z6879 u116 116),Z1649,Z1649⟩,⟨Z2832,(R (R Z7766 u28 28) u116 116),Z2832,Z2832⟩,(R Z4470 u102 102)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5571 u29 29) u63 63) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1848,Z7048,Z1848,Z1848⟩,Z3359,(R (R (R Z4813 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5009 u102 102) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R u61 Z6031 61),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2198,Z7226,Z2198,Z2198⟩,Z3756⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5311 u63 63) u86 86) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z6769 u28 28),Z1341,Z1341⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7518,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z4194 u86 86)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5485 u45 45) u120 120),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1703 65),Z6912,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2956 121),(R Z7815 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4618 u63 63) u107 107)⟩,⟨⟨Z770,(R Z5632 u114 114),Z770,Z770⟩,⟨(R u117 Z1914 117),Z7079,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3433,(R (R Z4840 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5056 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R u61 Z6323 61),Z1129,Z1129⟩,⟨Z2262,Z7265,Z2262,Z2262⟩,Z3823⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5337 u29 29) u93 93) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1421,(R Z6791 u116 116),Z1421,Z1421⟩,⟨Z2651,Z7626,Z2651,Z2651⟩,Z4318⟩,⟨⟨Z599,(R (R Z5519 u29 29) u93 93),Z599,Z599⟩,⟨Z1794,Z6966,Z1794,Z1794⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7852 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,(R Z4735 u76 76)⟩,⟨⟨(R Z805 u76 76),Z5700,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1993 7),Z7121,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3501,(R (R (R Z4873 u76 76) u107 107) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R (R Z5227 u29 29) u45 45) u86 86) u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1171 71),(R Z6729 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2406,(R Z7413 u28 28),Z2406,Z2406⟩,Z3881⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R (R Z5365 u45 45) u102 102),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,⟨Z1585,(R (R Z6846 u28 28) u116 116),Z1585,Z1585⟩,⟨Z2672,(R (R Z7739 u28 28) u116 116),Z2672,Z2672⟩,(R (R (R Z4392 u29 29) u45 45) u93 93)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R (R Z5551 u29 29) u45 45) u93 93) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1826,(R Z6996 u28 28),Z1826,Z1826⟩,Z3318,(R (R (R Z4776 u45 45) u76 76) u86 86)⟩,⟨⟨(R u65 Z854 65),(R (R Z5789 u45 45) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2041,(R Z7165 u116 116),Z2041,Z2041⟩,Z3572,(R (R Z4929 u45 45) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4978 u29 29) u63 63) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z997 84),(R Z5855 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2128 121),Z7203,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3656⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5278 u86 86) u107 107),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1288,(R Z6754 u28 28),Z1288,Z1288⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7481 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R Z4054 u86 86)⟩,⟨⟨(R u106 Z485 106),(R (R Z5419 u29 29) u93 93),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1657 u128 128),Z6887,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u117 Z2865 117),Z7777,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4490 u114 114)⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5576 u29 29) u63 63) u93 93) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1855,Z7052,Z1855,Z1855⟩,Z3380,(R (R (R (R Z4818 u29 29) u45 45) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5030 u45 45) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,(R u61 Z6107 61),Z1024,Z1024⟩,⟨(R (R Z2213 u41 41) u59 59),Z7244,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,Z3760⟩,⟨⟨(R u71 Z329 71),(R Z5318 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z6774,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7593 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z4246 u86 86)⟩,⟨⟨Z550,(R (R Z5498 u63 63) u114 114),Z550,Z550⟩,⟨Z1718,(R Z6936 u28 28),Z1718,Z1718⟩,⟨(R u121 Z2963 121),Z7824,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4666⟩,⟨⟨Z777,(R (R Z5640 u114 114) u120 120),Z777,Z777⟩,⟨Z1931,Z7084,Z1931,Z1931⟩,Z3443,(R Z4844 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5203 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R u61 (R Z6411 u28 28) 61),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2280 106),Z7275,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3832⟩,⟨⟨(R u71 Z363 71),(R Z5344 u45 45),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R Z6808 u28 28),Z1427,Z1427⟩,⟨Z2657,Z7631,Z2657,Z2657⟩,Z4342⟩,⟨⟨Z629,(R (R (R Z5524 u29 29) u45 45) u93 93),Z629,Z629⟩,⟨Z1814,Z6975,Z1814,Z1814⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4740 u76 76) u102 102)⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5724 u63 63) u102 102) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z2007 71),(R Z7129 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3524,(R (R (R Z4882 u45 45) u63 63) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5232 u29 29) u86 86) u93 93) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z6736,Z1182,Z1182⟩,⟨(R Z2426 u63 63),Z7427,(R Z2426 u63 63),(R Z2426 u63 63)⟩,(R (R Z3982 u76 76) u86 86)⟩,⟨⟨(R u65 Z422 65),(R Z5383 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1598,Z6859,Z1598,Z1598⟩,⟨Z2680,(R (R Z7746 u28 28) u116 116),Z2680,Z2680⟩,(R (R Z4403 u29 29) u93 93)⟩,⟨⟨Z680,(R (R (R (R Z5556 u29 29) u93 93) u107 107) u120 120),Z680,Z680⟩,⟨Z1830,Z7017,Z1830,Z1830⟩,Z3325,(R (R (R Z4781 u76 76) u86 86) u120 120)⟩,⟨⟨Z871,(R Z5800 u107 107),Z871,Z871⟩,⟨Z2047,(R Z7178 u28 28),Z2047,Z2047⟩,Z3609,(R (R Z4936 u63 63) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4990 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1004 84),(R Z5866 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u106 Z2177 106),Z7211,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3677⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5284 u63 63) u86 86) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1316,Z6758,Z1316,Z1316⟩,⟨Z2487,(R Z7486 u116 116),Z2487,Z2487⟩,Z4074⟩,⟨⟨Z497,(R (R Z5429 u29 29) u93 93),Z497,Z497⟩,⟨(R u1 Z1672 1),Z6894,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2876 u120 120),Z7791,(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4510 u63 63)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5584 u29 29) u93 93) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1866,Z7064,Z1866,Z1866⟩,Z3386,(R (R (R (R Z4823 u29 29) u76 76) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5040,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1049 u29 29) u53 53),(R u61 Z6175 61),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z2248,(R Z7249 u28 28),Z2248,Z2248⟩,Z3764⟩,⟨⟨(R u71 Z333 71),(R (R Z5327 u29 29) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1375,Z6780,Z1375,Z1375⟩,⟨(R (R Z2586 u54 54) u58 58),Z7605,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4266⟩,⟨⟨Z557,(R (R Z5507 u63 63) u120 120),Z557,Z557⟩,⟨(R u106 Z1753 106),Z6952,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 Z3048 121),(R Z7828 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4690 u63 63) u114 114)⟩,⟨⟨Z783,(R Z5673 u107 107),Z783,Z783⟩,⟨(R (R Z1949 u46 46) u54 54),Z7094,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3469,(R (R (R Z4851 u45 45) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5214 u45 45) u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R u61 (R Z6555 u28 28) 61),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2332,(R Z7285 u116 116),Z2332,Z2332⟩,Z3860⟩,⟨⟨(R u71 Z367 71),(R Z5349 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1435 84),Z6835,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2661 u116 116),(R (R Z7650 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4362⟩,⟨⟨Z647,(R (R (R Z5529 u29 29) u93 93) u120 120),Z647,Z647⟩,⟨Z1818,(R Z6980 u116 116),Z1818,Z1818⟩,Z3255,(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R u1 Z823 1),(R (R Z5738 u102 102) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2016 71),(R (R Z7135 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3550,(R (R Z4888 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5241 u86 86) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1203 u20 20),Z6741,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2435,(R Z7446 u28 28),Z2435,Z2435⟩,(R Z3998 u76 76)⟩,⟨⟨(R u65 Z431 65),(R (R Z5389 u63 63) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1605 u93 93),Z6865,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u118 (R u117 Z2749 117) 118),(R (R Z7752 u28 28) u116 116),(R u118 (R u117 Z2749 117) 118),(R u118 (R u117 Z2749 117) 118)⟩,(R (R (R Z4418 u29 29) u63 63) u93 93)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R (R Z5560 u29 29) u45 45) u93 93) u114 114),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1834,Z7030,Z1834,Z1834⟩,Z3335,(R Z4786 u76 76)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5806 u63 63) u107 107) u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2061,(R Z7186 u116 116),Z2061,Z2061⟩,Z3614,(R Z4941 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4966 u29 29) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),(R (R Z5822 u45 45) u63 63),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2080 u102 102) u120 120),Z7193,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3620⟩,⟨⟨Z262,(R (R (R Z5259 u86 86) u102 102) u107 107),Z262,Z262⟩,⟨(R (R Z1232 u86 86) u120 120),Z6747,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2451,(R Z7459 u116 116),Z2451,Z2451⟩,(R (R Z4025 u76 76) u114 114)⟩,⟨⟨Z452,(R (R Z5405 u114 114) u120 120),Z452,Z452⟩,⟨Z1637,Z6875,Z1637,Z1637⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7762 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4458 u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R Z5567 u29 29) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1839,Z7039,Z1839,Z1839⟩,Z3353,(R (R Z4793 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5001 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),(R u61 Z5971 61),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7217 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3727⟩,⟨⟨(R u71 Z321 71),(R (R Z5304 u86 86) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6763,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7510 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z4102⟩,⟨⟨(R Z540 u76 76),(R (R Z5463 u63 63) u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1698 65),Z6906,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7808,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4602 u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z5625 u45 45),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z7075,Z1871,Z1871⟩,Z3415,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5048 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R u61 Z6227 61) u116 116),Z1082,Z1082⟩,⟨Z2259,(R (R Z7255 u28 28) u116 116),Z2259,Z2259⟩,Z3784⟩,⟨⟨(R u7 Z339 7),(R (R Z5333 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,Z6788,Z1390,Z1390⟩,⟨Z2632,Z7615,Z2632,Z2632⟩,(R (R Z4313 u29 29) u93 93)⟩,⟨⟨(R Z570 u28 28),(R (R Z5514 u29 29) u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1782,Z6959,Z1782,Z1782⟩,⟨Z3071,(R Z7846 u116 116),Z3071,Z3071⟩,(R (R Z4726 u63 63) u120 120)⟩,⟨⟨Z799,(R (R Z5695 u114 114) u120 120),Z799,Z799⟩,⟨(R u7 Z1987 7),Z7112,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3489,(R (R (R Z4858 u63 63) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5223 u29 29) u86 86) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1165 71),(R (R u61 Z6703 61) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7292 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3866⟩,⟨⟨Z387,Z5358,Z387,Z387⟩,⟨Z1559,(R Z6843 u28 28),Z1559,Z1559⟩,⟨Z2668,(R Z7728 u116 116),Z2668,Z2668⟩,(R (R Z4375 u29 29) u93 93)⟩,⟨⟨Z654,(R (R (R (R Z5539 u29 29) u93 93) u102 102) u120 120),Z654,Z654⟩,⟨Z1823,Z6991,Z1823,Z1823⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4772 u76 76) u86 86)⟩,⟨⟨(R u65 Z849 65),(R (R Z5750 u102 102) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),Z7155,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3568,(R (R Z4897 u63 63) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4973 u29 29) u93 93) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),(R (R Z5842 u63 63) u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7199,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3649⟩,⟨⟨Z270,(R (R (R Z5265 u86 86) u102 102) u120 120),Z270,Z270⟩,⟨(R u121 Z1276 121),Z6751,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2463,Z7470,Z2463,Z2463⟩,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R u106 Z476 106),(R Z5415 u120 120),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6880,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u117 Z2862 117),(R (R Z7768 u28 28) u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4478 u107 107)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5572 u29 29) u93 93) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1849,Z7049,Z1849,Z1849⟩,Z3373,(R (R (R Z4814 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5022 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R u61 Z6043 61),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2207,Z7227,Z2207,Z2207⟩,Z3757⟩,⟨⟨(R u71 Z326 71),(R (R Z5312 u63 63) u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z6770,Z1358,Z1358⟩,⟨(R u121 Z2547 121),(R Z7520 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R (R Z4198 u29 29) u86 86) u93 93)⟩,⟨⟨(R Z545 u107 107),(R (R Z5487 u45 45) u63 63),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1706,Z6913,Z1706,Z1706⟩,⟨(R u121 Z2957 121),Z7819,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4630 u45 45)⟩,⟨⟨Z771,Z5636,Z771,Z771⟩,⟨(R Z1919 u102 102),(R Z7080 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3434,(R (R Z4841 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5194 u29 29) u86 86) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R u61 Z6331 61),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2264 u42 42),(R Z7270 u116 116),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3828⟩,⟨⟨(R u7 Z344 7),(R (R Z5338 u29 29) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1422 84),Z6792,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2652,Z7627,Z2652,Z2652⟩,Z4322⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5520 u29 29) u63 63) u93 93),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1797,(R Z6969 u116 116),Z1797,Z1797⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4736 u76 76)⟩,⟨⟨(R Z806 u76 76),(R Z5705 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1995 7),Z7123,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3505,(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z5228 u29 29) u86 86) u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1172 71),Z6731,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2408,Z7416,Z2408,Z2408⟩,(R Z3895 u76 76)⟩,⟨⟨(R u65 Z415 65),(R (R Z5367 u102 102) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1586,Z6852,Z1586,Z1586⟩,⟨Z2674,(R Z7741 u28 28),Z2674,Z2674⟩,(R (R Z4394 u29 29) u93 93)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5552 u29 29) u93 93) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1827,(R Z6997 u28 28),Z1827,Z1827⟩,Z3319,(R (R Z4777 u76 76) u86 86)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5790 u45 45) u107 107) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2042,Z7166,Z2042,Z2042⟩,Z3574,(R Z4930 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4983 u45 45),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z998 84),(R (R Z5856 u63 63) u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u106 Z2164 106),Z7204,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3658⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z5279 u86 86) u107 107) u114 114),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z6755,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2479 u64 64),Z7483,(R Z2479 u64 64),(R Z2479 u64 64)⟩,(R Z4056 u86 86)⟩,⟨⟨(R u106 Z486 106),(R (R Z5424 u29 29) u93 93),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6888,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u117 Z2866 117),Z7779,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z4494⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5578 u29 29) u93 93) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1857,(R Z7058 u28 28),Z1857,Z1857⟩,Z3382,(R (R (R Z4819 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5035 u45 45) u63 63),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),(R u61 Z6143 61),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2214 u59 59),(R Z7246 u116 116),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3761⟩,⟨⟨(R u71 Z330 71),Z5320,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1367 u25 25) u59 59),Z6775,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z7594 u28 28),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,Z4254⟩,⟨⟨Z551,(R Z5500 u120 120),Z551,Z551⟩,⟨Z1724,Z6946,Z1724,Z1724⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7825 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4674 u114 114)⟩,⟨⟨Z779,(R Z5644 u120 120),Z779,Z779⟩,⟨Z1937,Z7088,Z1937,Z1937⟩,Z3446,(R (R Z4846 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5205 u86 86) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R (R u61 Z6527 61) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2282 106),(R Z7276 u116 116),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3854⟩,⟨⟨(R u71 Z364 71),Z5345,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1429 84),Z6814,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2658,Z7636,Z2658,Z2658⟩,(R Z4346 u114 114)⟩,⟨⟨Z632,(R (R Z5525 u29 29) u93 93),Z632,Z632⟩,⟨(R Z1815 u107 107),Z6976,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨Z811,(R (R (R Z5729 u45 45) u102 102) u120 120),Z811,Z811⟩,⟨(R u71 Z2010 71),(R Z7130 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3528,(R (R Z4883 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5233 u29 29) u86 86) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1191,Z6737,Z1191,Z1191⟩,⟨Z2429,Z7440,Z2429,Z2429⟩,(R Z3986 u76 76)⟩,⟨⟨(R u65 Z424 65),(R (R Z5384 u107 107) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1600 u93 93),Z6860,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2683,(R Z7749 u28 28),Z2683,Z2683⟩,(R (R (R Z4410 u29 29) u93 93) u120 120)⟩,⟨⟨Z689,(R (R (R Z5557 u29 29) u93 93) u107 107),Z689,Z689⟩,⟨Z1831,(R Z7020 u116 116),Z1831,Z1831⟩,Z3326,(R (R Z4782 u76 76) u86 86)⟩,⟨⟨Z873,(R (R Z5801 u63 63) u107 107),Z873,Z873⟩,⟨Z2052,Z7179,Z2052,Z2052⟩,Z3610,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4993 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1007 84),(R (R Z5867 u63 63) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7213 u116 116),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3696⟩,⟨⟨(R u7 Z317 7),(R (R Z5292 u86 86) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1317,Z6759,Z1317,Z1317⟩,⟨Z2489,Z7496,Z2489,Z2489⟩,(R Z4086 u107 107)⟩,⟨⟨Z500,(R (R (R Z5430 u29 29) u63 63) u93 93),Z500,Z500⟩,⟨(R u65 Z1689 65),(R Z6899 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2884,Z7798,Z2884,Z2884⟩,(R Z4512 u63 63)⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5585 u29 29) u63 63) u93 93) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1867 u116 116),Z7065,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3388,(R (R (R Z4824 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5041 u63 63),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1062 117),(R u61 Z6179 61),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2249,(R Z7250 u28 28),Z2249,Z2249⟩,Z3776⟩,⟨⟨(R u7 Z335 7),(R (R Z5328 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,Z6782,Z1378,Z1378⟩,⟨Z2613,Z7607,Z2613,Z2613⟩,(R Z4278 u107 107)⟩,⟨⟨Z559,(R (R Z5509 u29 29) u93 93),Z559,Z559⟩,⟨(R (R Z1761 u102 102) u114 114),Z6953,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u121 Z3055 121),Z7829,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4698 u120 120)⟩,⟨⟨Z784,(R Z5678 u107 107),Z784,Z784⟩,⟨(R (R Z1950 u46 46) u54 54),Z7096,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3470,(R (R Z4852 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5216 u86 86) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2334,Z7287,Z2334,Z2334⟩,Z3861⟩,⟨⟨(R u71 Z368 71),(R Z5351 u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1438 84),(R Z6837 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2662 u116 116),(R (R Z7695 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4366 u63 63)⟩,⟨⟨(R Z649 u93 93),(R (R Z5530 u29 29) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1819,Z6985,Z1819,Z1819⟩,Z3256,(R Z4749 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5740 u102 102) u114 114) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2018 71),Z7138,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3551,(R (R Z4889 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5245 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u20 20),Z6743,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2437,(R Z7448 u28 28),Z2437,Z2437⟩,(R Z4002 u76 76)⟩,⟨⟨Z436,(R (R Z5394 u45 45) u120 120),Z436,Z436⟩,⟨Z1606,Z6866,Z1606,Z1606⟩,⟨(R u118 (R u117 Z2751 117) 118),(R Z7753 u28 28),(R u118 (R u117 Z2751 117) 118),(R u118 (R u117 Z2751 117) 118)⟩,(R (R (R Z4420 u29 29) u63 63) u93 93)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R (R Z5563 u29 29) u45 45) u93 93) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1835,(R Z7032 u116 116),Z1835,Z1835⟩,Z3337,(R Z4787 u76 76)⟩,⟨⟨(R u84 Z904 84),(R (R Z5808 u107 107) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2074,Z7188,Z2074,Z2074⟩,Z3615,Z4945⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20031 ok20031)
