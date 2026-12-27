import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s36366 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 5903633724897170210836) (lf 90117)) (node (lf 2214846491) (lf 8412417942723020161048) (lf 936856486981271620) (lf 2214846491)) (node (lf 1564735) (lf 17047289928) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 104465013653546) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 13490135177) (lf 3449251) (lf 8191291198819703324692) (lf 13490135177)) (node (lf 12013887651) (lf 8486313007608072929308) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 125359358771296) (lf 55531042054213) (lf 55531042054213)) (node (lf 1974501) (lf 122059347443786) (lf 1974501) (lf 1974501))) (node (node (lf 11879456909) (lf 94567060373548) (lf 1071975468637208598) (lf 11879456909)) (node (lf 783720904639398026) (lf 1008926174841929772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981896882577490058) (lf 1103473177566429196) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16577781943) (lf 7010483398720960593928) (lf 16577781943) (lf 16577781943))) (node (node (lf 819738705199775878) (lf 13691314252) (lf 972885282657959972) (lf 819738705199775878)) (node (lf 106114751766673) (lf 100063611879478) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298454544) (lf 1103478676064174106) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227927) (lf 7674737322161552801800) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1138823) (lf 3391821) (lf 7674566191972782178324) (lf 1138823)) (node (lf 14966579355) (lf 98966247473176) (lf 7305793463174249873470) (lf 14966579355)) (node (lf 12819292319) (lf 1008918474770874444) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490641) (lf 1103496269726875696) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000834017453136196747268) (lf 9060401163) (lf 7674566193072293806102) (lf 81000834017453136196747268)) (node (lf 15369281699) (lf 8855355975473992138780) (lf 15369281699) (lf 15369281699)) (node (lf 1026932878448541828) (lf 139654083838064) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13503521126143398363182) (lf 6493884492663606050824) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403111059) (lf 1026919680147488820) (lf 6493992592248802672672) (lf 10403111059)) (node (lf 97318390243469) (lf 900818887158333492) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 1103464382010146836) (lf 130305886871693) (lf 130305886871693)) (node (lf 140204310388927) (lf 6272640657369000624136) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715631349911) (lf 9060679764) (lf 7305766428382346068006) (lf 101715631349911)) (node (lf 20669964324) (lf 8855337980866691924032) (lf 20669964324) (lf 20669964324)) (node (lf 8855446076609906966728) (lf 1103489671583268896) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3178785) (lf 7231790286609372577804) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 8781397857995132813332) (lf 1409392645)) (node (lf 87046200935750735069642768) (lf 918817892505059352) (lf 972888583474593862) (lf 87046200935750735069642768)) (node (lf 106115691323553) (lf 123153356161108) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 1769656) (lf 15504007331) (lf 15504007331))) (node (node (lf 385055) (lf 918817895927611416) (lf 7674593214670058078230) (lf 385055)) (node (lf 56628540203047) (lf 8855464061865049227292) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035937878814244998) (lf 1103464381204840456) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1657386792661942320) (lf 7453151213295266594824) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 29139004465157) (lf 1008906381149601846) (lf 8191147090228696973344) (lf 29139004465157)) (node (lf 4228243495) (lf 12080283700) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 122055723565076) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 7674611221371986198536) (lf 3187075) (lf 3187075))) (node (node (lf 7969822190145161560200) (lf 131956026204272) (lf 891813892698193962) (lf 7969822190145161560200)) (node (lf 170427993604118) (lf 119859653312576) (lf 170427993604118) (lf 170427993604118)) (node (lf 188022797295638) (lf 1103486373316771876) (lf 188022797295638) (lf 188022797295638)) (node (lf 3195179) (lf 6051252709085342334988) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3506533) (lf 1071957876316946452) (lf 73735)) (node (lf 106113677861009) (lf 8855446045267516456984) (lf 106113677861009) (lf 106113677861009)) (node (lf 13356277955) (lf 16107044950) (lf 13356277955) (lf 13356277955)) (node (lf 196819964190758) (lf 1103492972534120516) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 1695903) (lf 864776899422322716) (lf 7305766419586253045782) (lf 1695903)) (node (lf 1450149) (lf 900814489246040108) (lf 1450149) (lf 1450149)) (node (lf 14027399365) (lf 108860778528776) (lf 14027399365) (lf 14027399365)) (node (lf 9445818464107209818288) (lf 972859992011096072) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 810731505810817156) (lf 105562176946240) (lf 999917875270238240) (lf 810731505810817156)) (node (lf 35737416605713) (lf 12080578612) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 1103489670912180246) (lf 1712209) (lf 1712209)) (node (lf 3326217) (lf 118759604944904) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 139653278654564) (lf 7674728336952530599984) (lf 15944730714125)) (node (lf 12953526455) (lf 119860189888584) (lf 12953526455) (lf 12953526455)) (node (lf 122060489179290) (lf 1103486373450989606) (lf 122060489179290) (lf 122060489179290)) (node (lf 3473717) (lf 828759097855049740) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 828744804740546580) (lf 155659)) (node (lf 2080595991) (lf 702645112806801432) (lf 909835988728627270) (lf 2080595991)) (node (lf 1432179870104207390) (lf 1008918473160163404) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 9371954918371161129118) (lf 14496907306) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 221195) (lf 3187075) (lf 828747003898052630) (lf 221195)) (node (lf 29140078338083) (lf 1144013271868014620) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681079912863791333380) (lf 1080987063925211232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177957) (lf 130855843250256) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940553) (lf 11543830572) (lf 7305658335394219212826) (lf 14026940553)) (node (lf 24741897609229) (lf 119858311135276) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 134702523580428) (lf 44535388921869) (lf 44535388921869)) (node (lf 3080313) (lf 7674566185375712411656) (lf 3080313) (lf 3080313))) (node (node (lf 18143619768341) (lf 112159246712908) (lf 8191246171619522560036) (lf 18143619768341)) (node (lf 16174817457) (lf 14631223350) (lf 16174817457) (lf 16174817457)) (node (lf 132505178595533) (lf 1103492969715548186) (lf 132505178595533) (lf 132505178595533)) (node (lf 3408153) (lf 972888579313844232) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3539277) (lf 6272631656766815633428) (lf 1204363)) (node (lf 1318945) (lf 819738700702728216) (lf 972886383914434622) (lf 1318945)) (node (lf 140200551833775) (lf 13691191372) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709622460577) (lf 1103503966308384816) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552868493) (lf 1105931) (lf 6125057705276382412822) (lf 112711552868493)) (node (lf 11611185285) (lf 1035913683047972892) (lf 11611185285) (lf 11611185285)) (node (lf 56629748359235) (lf 16443031590) (lf 56629748359235) (lf 56629748359235)) (node (lf 140203773452495) (lf 7453115184498247565320) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7748434236364146507923) (lf 12080701492) (lf 6494001599448057430048) (lf 7748434236364146507923)) (node (lf 1062946280693907620) (lf 8855337974269622157364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 1103473178103300116) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153061708850118846) (lf 7231871349203642138632) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 101715631349909) (lf 125353386082390) (lf 972885282792177702) (lf 101715631349909)) (node (lf 101716973740181) (lf 112163071557696) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609906933904) (lf 1103492970118201376) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3326241) (lf 6051207673089068548108) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630683653) (lf 3293535) (lf 7231916391796985692180) (lf 4630683653)) (node (lf 88521357631641) (lf 1144026465739309080) (lf 8191291226307494019142) (lf 88521357631641)) (node (lf 141300197695665) (lf 139653278367828) (lf 141300197695665) (lf 141300197695665)) (node (lf 23891583012) (lf 15973417070) (lf 23891583012) (lf 23891583012))) (node (node (lf 1187979) (lf 119856969080856) (lf 8781415873493153955862) (lf 1187979)) (node (lf 10847144912193109417990) (lf 10469965852) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453701) (lf 87970057289736) (lf 44535120453701) (lf 44535120453701)) (node (lf 17248952559) (lf 8781316786604770230280) (lf 17248952559) (lf 17248952559))) (node (node (lf 83417800140907063963435012) (lf 12214951990) (lf 118759605141536) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 12080300084) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 1103472078725873686) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 7010555456314998652936) (lf 3318163) (lf 3318163))) (node (node (lf 1270030489893355530) (lf 1035951068658057312) (lf 7453376411968333201450) (lf 1270030489893355530)) (node (lf 135802505339063) (lf 1026926276210622528) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034163400) (lf 1103492970386636836) (lf 15034163400) (lf 15034163400)) (node (lf 3440941) (lf 7231844329804901122060) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122439) (lf 3285391) (lf 7453367392674450538516) (lf 1122439)) (node (lf 7084274890716363292816) (lf 131951596797976) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13624729795) (lf 15034171488) (lf 13624729795) (lf 13624729795)) (node (lf 16040911047) (lf 1103503967650562116) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957193) (lf 85770967367708) (lf 7453367393773962166294) (lf 1140957193)) (node (lf 1515697) (lf 981896880496148524) (lf 1515697) (lf 1515697)) (node (lf 7969930299079227113608) (lf 114358336749576) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2007219) (lf 6125012661583527231496) (lf 2007219) (lf 2007219))) (node (node (lf 47830433718291) (lf 109960223178824) (lf 7305676355290286866468) (lf 47830433718291)) (node (lf 11215908654132681342992) (lf 139650057306164) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192783) (lf 1103496267982045206) (lf 62128917192783) (lf 62128917192783)) (node (lf 3293453) (lf 7305766411889671651336) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635340) (lf 126452897874022) (lf 7674737344151785357360) (lf 1279039888305635340)) (node (lf 106115288703129) (lf 109959216529480) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690001999) (lf 1103492970520854566) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424567) (lf 8191147079233580695564) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 972859992816402452) (lf 548883)) (node (lf 6375596055) (lf 94568200896536) (lf 1071965575314260038) (lf 6375596055)) (node (lf 12953575599) (lf 139651667624012) (lf 12953575599) (lf 12953575599)) (node (lf 193520556818512) (lf 134702523875376) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1269899) (lf 83571943604235) (lf 8191048005539336503318) (lf 1269899)) (node (lf 55528894275589) (lf 864776898415689756) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840344261) (lf 15301804132) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676909) (lf 1103512765488545886) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638256168252833928) (lf 819754097288069172) (lf 118759605092378) (lf 7674638256168252833928)) (node (lf 1351104630041640972) (lf 125355869110316) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920104460) (lf 1103490769752735756) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007277) (lf 6272631650169745866760) (lf 2007277) (lf 2007277))) (node (node (lf 1261025489527685140) (lf 125353386082388) (lf 7305703377987562766374) (lf 1261025489527685140)) (node (lf 12282405043) (lf 8855464076158700388406) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 130852219371546) (lf 132505178579145) (lf 132505178579145)) (node (lf 3195163) (lf 8191291192222633558024) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3293521) (lf 8191093040436098662420) (lf 1597587)) (node (lf 53330676293663) (lf 8855301930079440338968) (lf 972886384317087812) (lf 53330676293663)) (node (lf 35738356162593) (lf 704596) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976446263456) (lf 134703329247300) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 112711552966797) (lf 702645113813434392) (lf 7231862349700968775702) (lf 112711552966797)) (node (lf 99517413499013) (lf 139648446398492) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687883331) (lf 16443375696) (lf 56630687883331) (lf 56630687883331)) (node (lf 1080995317645164718) (lf 5534689829625983565832) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46730922074131) (lf 98965107179572) (lf 7453232291282698944544) (lf 46730922074131)) (node (lf 1433647) (lf 8265060178308352278580) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1103486372243030036) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17249067249) (lf 972868788104249352) (lf 17249067249) (lf 17249067249))) (node (node (lf 119307817394313) (lf 17046757462) (lf 972886382303821862) (lf 119307817394313)) (node (lf 1098979476296319124) (lf 119859653034048) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119860928987282) (lf 14496825376) (lf 119860928987282) (lf 119860928987282)) (node (lf 3309861) (lf 828744804203675660) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 972874286467776532) (lf 11074084997)) (node (lf 123705863954585) (lf 1080947480969510936) (lf 999917878088810570) (lf 123705863954585)) (node (lf 1153027620231119024) (lf 2080852) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 125909316706469) (lf 1103496270666399806) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695889) (lf 10201653272) (lf 7674638250666331865110) (lf 1695889)) (node (lf 8486322024707295297670) (lf 139648446693404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477224663142154308) (lf 93467615510536) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 132507191877809) (lf 6272568599774962565128) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516339626131) (lf 900825487650652224) (lf 972885282389524512) (lf 99516339626131)) (node (lf 16040452267) (lf 139652607934516) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 1103475377260806166) (lf 16040730831) (lf 16040730831)) (node (lf 3482023) (lf 7674638242969750470664) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603027) (lf 123154362990688) (lf 882806693846089776) (lf 120407060603027)) (node (lf 9076653869361651925158) (lf 131954281152576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866572952) (lf 14496858148) (lf 123159866572952) (lf 123159866572952)) (node (lf 3178801) (lf 8191075021639542636556) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133852209157) (lf 3441009) (lf 7453376399873705295892) (lf 40133852209157)) (node (lf 8265006124671624741008) (lf 1144046256948903960) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15235375299) (lf 1080989269525135460) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 1103496271203270726) (lf 15503777959) (lf 15503777959))) (node (node (lf 2214731785) (lf 10470088732) (lf 7453376400973216923670) (lf 2214731785)) (node (lf 1400875) (lf 119858310840364) (lf 1400875) (lf 1400875)) (node (lf 1486230763019452426) (lf 122054918258696) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1859795) (lf 7453178234893030866952) (lf 1859795) (lf 1859795))) (node (node (lf 47832447049751) (lf 13422878792) (lf 855785095276511268) (lf 47832447049751)) (node (lf 106114751783085) (lf 864791192066850870) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395921) (lf 1103503964563554326) (lf 53331750395921) (lf 53331750395921)) (node (lf 3244303) (lf 8191210127429340741640) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397517) (lf 1106040) (lf 972891880533131312) (lf 88521223397517)) (node (lf 12819259547) (lf 119860190183496) (lf 12819259547) (lf 12819259547)) (node (lf 12913153249393488019486) (lf 14496874534) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277119) (lf 7305793435686459179020) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 6493974571253223391252) (lf 1138821)) (node (lf 12819112095) (lf 7527082313574408159256) (lf 118761215950928) (lf 12819112095)) (node (lf 140200686117047) (lf 14631403596) (lf 140200686117047) (lf 140200686117047)) (node (lf 193520556703776) (lf 1103489672657010736) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 42334217805837) (lf 100064618266635) (lf 828750302432985110) (lf 42334217805837)) (node (lf 10773348927598900822020) (lf 8855337961075482624028) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026932878649893058) (lf 15436021862) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129856897103) (lf 5903588682303826657288) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1812127763) (lf 98965106884660) (lf 7674737332057157451802) (lf 1812127763)) (node (lf 130304007577771) (lf 7379517383576880857140) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 114358605185036) (lf 130306155323595) (lf 130306155323595)) (node (lf 141304358953151) (lf 7231862342004387381256) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88520954929301) (lf 1106004) (lf 891813892429758502) (lf 88520954929301)) (node (lf 1499315) (lf 17047142454) (lf 1499315) (lf 1499315)) (node (lf 132505178579089) (lf 1103475377931894816) (lf 132505178579089) (lf 132505178579089)) (node (lf 3391773) (lf 5534689831825006821388) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3424597) (lf 7305658332095684329492) (lf 872488965)) (node (lf 35736342700049) (lf 981894680130682904) (lf 8191291225207982391364) (lf 35736342700049)) (node (lf 1441187619047604256) (lf 131956025983060) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 134703731900490) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046286980976582794) (lf 810731505138958360) (lf 6494001593950499291158) (lf 7527046286980976582794)) (node (lf 8412526040113556504708) (lf 14631010332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 1103458883646619656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974385) (lf 828743704423596040) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 900819985864507399) (lf 7231916398394055458848) (lf 46731190542357)) (node (lf 7449485359) (lf 1144026467618357300) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 1103496267847827476) (lf 5436465223) (lf 5436465223)) (node (lf 17248952513) (lf 828755799051681800) (lf 17248952513) (lf 17248952513))) (node (node (lf 7969714099905612644488) (lf 125358956118027) (lf 999917875672891430) (lf 7969714099905612644488)) (node (lf 34638307581975) (lf 1008926176184107072) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681532436) (lf 1103475378200330276) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260711) (lf 7674521151578461880332) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 909828289731313684) (lf 11074183301)) (node (lf 123705863938201) (lf 1026940572009267224) (lf 123705863938201) (lf 123705863938201)) (node (lf 1597507) (lf 17047437398) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 1103512763341062206) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302663) (lf 139648178380824) (lf 936849887629803542) (lf 1302663)) (node (lf 1450151) (lf 7379517379178834346028) (lf 1450151) (lf 1450151)) (node (lf 13490512069) (lf 1103486371437723656) (lf 13490512069) (lf 13490512069)) (node (lf 17248952529) (lf 7231799291609604079624) (lf 17248952529) (lf 17248952529))) (node (node (lf 99516339626117) (lf 119859653435456) (lf 972886381901168672) (lf 99516339626117)) (node (lf 8781505959783715651750) (lf 1144039661758087220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972615) (lf 134702523662358) (lf 14966972615) (lf 14966972615)) (node (lf 3211529) (lf 882806691161735176) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 15301640203) (lf 999900284157935664) (lf 8043492070650799079562)) (node (lf 9076653868811560468630) (lf 8265060189303468556360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 1103475378334548006) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 7231871351402665394188) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 8781541973183208931348) (lf 9740205138888510980100)) (node (lf 2885984291) (lf 774704905868115996) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 1785976) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892581) (lf 1103512763877933126) (lf 1892581) (lf 1892581))) (node (node (lf 5436088337) (lf 139648446816284) (lf 7674755344256643710998) (lf 5436088337)) (node (lf 1342097980609806346) (lf 94566053740588) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 120410416439491) (lf 1103466580496564236) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007269) (lf 6125039683181291503624) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546408279781031942) (lf 139651399606344) (lf 7305766427282834440228) (lf 84023517546408279781031942)) (node (lf 132504104607919) (lf 900819989085880374) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192721) (lf 90170288537626) (lf 62128917192721) (lf 62128917192721)) (node (lf 3178773) (lf 972885280778911752) (lf 3178773) (lf 3178773))) (node (node (lf 87971467575436) (lf 2080779) (lf 891817192172601406) (lf 87971467575436)) (node (lf 12752142490) (lf 125357748158536) (lf 12752142490) (lf 12752142490)) (node (lf 123710025195679) (lf 1103478677137915946) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440961) (lf 7674737324360576057356) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 6051207677487115059220) (lf 155653)) (node (lf 2214846487) (lf 8486204919017992585240) (lf 118760410644548) (lf 2214846487)) (node (lf 35738356211759) (lf 1080973869785677896) (lf 35738356211759) (lf 35738356211759)) (node (lf 1144037465621479630) (lf 108863060230186) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 7379382255801213173892) (lf 3473785) (lf 8781587009179482718228) (lf 7379382255801213173892)) (node (lf 15235113123) (lf 98966515908636) (lf 15235113123) (lf 15235113123)) (node (lf 46734143692805) (lf 131956428636256) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876169) (lf 1103512764146368586) (lf 1876169) (lf 1876169))) (node (node (lf 14026940557) (lf 94567060389932) (lf 6051252716781923729434) (lf 14026940557)) (node (lf 1417261) (lf 1026940573351444524) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 91268860657676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139654554501302) (lf 7231844327605877866504) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 819742003801809030) (lf 13690830859) (lf 8191237164420267802660) (lf 819742003801809030)) (node (lf 132504104607917) (lf 139650191228982) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901350691461164236816) (lf 96767358402586) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3277079) (lf 972886380290555912) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3440973) (lf 972865490374623252) (lf 1204359)) (node (lf 12819095703) (lf 8855247886883911794712) (lf 972885284402790462) (lf 12819095703)) (node (lf 17114325175) (lf 125358016593996) (lf 17114325175) (lf 17114325175)) (node (lf 123710025113761) (lf 114361021104176) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112709673787525) (lf 14630838283) (lf 972865490508840982) (lf 112709673787525)) (node (lf 125905692565667) (lf 918820093944234012) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878649892996) (lf 16442785800) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 140203907735783) (lf 828739306377019400) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 1026919677798285323) (lf 7010501426313609642016) (lf 12013723795)) (node (lf 130304007577741) (lf 900818887292551220) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 1103469879568367636) (lf 130306155323589) (lf 130306155323589)) (node (lf 140204310257855) (lf 6494001586253917896712) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 119307817394327) (lf 17046757460) (lf 8191210143922015158310) (lf 119307817394327)) (node (lf 20669964308) (lf 900825486644019264) (lf 20669964308) (lf 20669964308)) (node (lf 8265082710607389065360) (lf 107762877497376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211553) (lf 7305577262904345001996) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 6494019607249497178132) (lf 2483134469)) (node (lf 87046201075363972919820304) (lf 8265060162915189489688) (lf 8191264204709729747014) (lf 87046201075363972919820304)) (node (lf 141300197744817) (lf 15301640276) (lf 141300197744817) (lf 141300197744817)) (node (lf 1035953273856082082) (lf 134705074077790) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 647199) (lf 83571944095768) (lf 972868789043773462) (lf 647199)) (node (lf 10846928735012479320070) (lf 1144039660147474460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177416278150) (lf 82472499068936) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 202317723467824) (lf 7674512142180183867400) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 46731190509573) (lf 1026920779659116598) (lf 882806692772347936) (lf 46731190509573)) (node (lf 7449468967) (lf 1080962874132299828) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 1103512760522489876) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 972870987127537672) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 14630838392) (lf 118759605223466) (lf 1269787)) (node (lf 1396149973036613654) (lf 123158187999296) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 188022327394326) (lf 104464611000356) (lf 188022327394326) (lf 188022327394326)) (node (lf 3244331) (lf 6125039685380314759180) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3539301) (lf 7674701299961603538964) (lf 188423)) (node (lf 123705863905425) (lf 1008889887468552216) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624713411) (lf 983126) (lf 13624713411) (lf 13624713411)) (node (lf 196819494158374) (lf 1103496271069052996) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 1695919) (lf 900805696441352220) (lf 972881983183503382) (lf 1695919)) (node (lf 12416491657) (lf 109962706092076) (lf 12416491657) (lf 12416491657)) (node (lf 14564270277) (lf 1103492968507588616) (lf 14564270277) (lf 14564270277)) (node (lf 2023669) (lf 8191029983444245594120) (lf 2023669) (lf 2023669))) (node (node (lf 810733704834072708) (lf 139650862735424) (lf 828753601907441700) (lf 810733704834072708)) (node (lf 62126769446957) (lf 17047126068) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523156041) (lf 107762206408726) (lf 44535523156041) (lf 44535523156041)) (node (lf 3178765) (lf 999900281473581064) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 139653278367755) (lf 972885283463266352) (lf 18143888187405)) (node (lf 106115288719513) (lf 1008916274136907848) (lf 106115288719513) (lf 106115288719513)) (node (lf 120410617757850) (lf 104464745218086) (lf 120410617757850) (lf 120410617757850)) (node (lf 3506485) (lf 7231916387398939181068) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 7231799298206673846292) (lf 286731)) (node (lf 4228112411) (lf 1144000077459849240) (lf 936857586492899398) (lf 4228112411)) (node (lf 1432179870104141854) (lf 13690896460) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1144037465621381278) (lf 1103503965905731626) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 352267) (lf 3219847) (lf 7010456384819777716246) (lf 352267)) (node (lf 55528357404707) (lf 7379517370382741323804) (lf 55528357404707) (lf 55528357404707)) (node (lf 112713432342723) (lf 139653010096224) (lf 112713432342723) (lf 112713432342723)) (node (lf 16175177933) (lf 134705074339934) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 11543085067) (lf 8191102050933888303130) (lf 11879587985)) (node (lf 26941055082509) (lf 8412724198492798189612) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 12349177868) (lf 42336231399437) (lf 42336231399437)) (node (lf 3080313) (lf 972865489569316872) (lf 3080313) (lf 3080313))) (node (node (lf 13745439023113) (lf 9060401236) (lf 972891879727824932) (lf 13745439023113)) (node (lf 16174686353) (lf 123157516910646) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573321) (lf 114359544709146) (lf 123709085573321) (lf 123709085573321)) (node (lf 3490073) (lf 8191264170624869285896) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3178833) (lf 6493992585651732906004) (lf 1335435)) (node (lf 18144022470681) (lf 100065759117336) (lf 8191246185913173721150) (lf 18144022470681)) (node (lf 140200551833759) (lf 17047322700) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345441441) (lf 1103512762401538096) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 95118293049477) (lf 131950455947275) (lf 6272631657866327261206) (lf 95118293049477)) (node (lf 15369347237) (lf 10469670940) (lf 15369347237) (lf 15369347237)) (node (lf 47834058006599) (lf 16443113520) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203773452463) (lf 7674476113383164837896) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 12080021515) (lf 828753601639006240) (lf 1220629)) (node (lf 1062946280693907596) (lf 900818889574252596) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062963875027697860) (lf 1103475377126588436) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153061708849987774) (lf 7305658325498614562824) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 119307817394325) (lf 126452897726550) (lf 8191237165519779430438) (lf 119307817394325)) (node (lf 99517816152213) (lf 918839885153534016) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609772716176) (lf 1103496268653133856) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3178789) (lf 6124994649384040972300) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 7305703368091958116372) (lf 4630814725)) (node (lf 106113677910173) (lf 1026904284635758616) (lf 999917877820375110) (lf 106113677910173)) (node (lf 141300197695649) (lf 15435874388) (lf 141300197695649) (lf 141300197695649)) (node (lf 195719848296484) (lf 1103489673596534846) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1187975) (lf 1008889888475185176) (lf 828759098526138390) (lf 1187975)) (node (lf 15503515811) (lf 17046929436) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 1103472077786349576) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194321) (lf 5903633718300100444168) (lf 16175194321) (lf 16175194321))) (node (node (lf 83418980732527781374738436) (lf 1080963975187660854) (lf 999900283084193824) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 139650057027636) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 90170020102166) (lf 14027448523) (lf 14027448523)) (node (lf 3326211) (lf 7231916385199915925512) (lf 3326211) (lf 3326211))) (node (node (lf 1270031589404983306) (lf 15033491552) (lf 7674737340853250474026) (lf 1270031589404983306)) (node (lf 135802102669463) (lf 1144039662563393600) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866572952) (lf 1103496268921569316) (lf 123159866572952) (lf 123159866572952)) (node (lf 3457325) (lf 7305631306099873546252) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3309935) (lf 7674728321559367811092) (lf 1237127)) (node (lf 8264866511433774596240) (lf 10201530392) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14161600707) (lf 1080987070501879904) (lf 14161600707) (lf 14161600707)) (node (lf 16040911015) (lf 1103512763743715396) (lf 16040911015) (lf 16040911015))) (node (node (lf 2214731789) (lf 1026906486007955484) (lf 7674728322658879438870) (lf 2214731789)) (node (lf 1450121) (lf 8265060173910305767468) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 134704671031304) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 828747002958528520) (lf 2023651) (lf 2023651))) (node (node (lf 47830836387863) (lf 119860190306376) (lf 972870989006585892) (lf 47830836387863)) (node (lf 11216124826914795126800) (lf 864791189650931766) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395977) (lf 114359276273686) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326221) (lf 7453340364479616499720) (lf 3326221) (lf 3326221))) (node (node (lf 1279038238836817932) (lf 139653412872294) (lf 972886382974910512) (lf 1279038238836817932)) (node (lf 12416622745) (lf 13422477384) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 1103496269055787046) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522871) (lf 891813890684928012) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548899) (lf 3408201) (lf 8191029990041315360788) (lf 548899)) (node (lf 6375858207) (lf 8855211858086892765208) (lf 936859785516154954) (lf 6375858207)) (node (lf 12953575583) (lf 13690912844) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818464) (lf 12349472816) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1400971) (lf 85770966892555) (lf 6051252714582900473878) (lf 1400971)) (node (lf 10773132750418740527108) (lf 900805693153017884) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342661) (lf 17047519332) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906480301) (lf 5460866824533992112136) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 864790093561856052) (lf 8191210137324945391642) (lf 1204243)) (node (lf 1351106279510409228) (lf 131952938975276) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 108861046964236) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17181868268) (lf 6493992579054663139336) (lf 17181868268) (lf 17181868268))) (node (node (lf 1261021641035644936) (lf 125351037141003) (lf 7674638259462424887334) (lf 1261021641035644936)) (node (lf 1482931) (lf 126456051843126) (lf 1482931) (lf 1482931)) (node (lf 114912724066449) (lf 1103472079396962336) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244315) (lf 8781587002582412951560) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3342673) (lf 6494001592850987663380) (lf 1597603)) (node (lf 35736342732825) (lf 864774699392434200) (lf 8191246189211708604484) (lf 35736342732825)) (node (lf 175926223028272) (lf 123159932829780) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564909216) (lf 13154844740) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 6346382602072256233604) (lf 702645114081869848) (lf 7305649325995941199894) (lf 6346382602072256233604)) (node (lf 125906229502117) (lf 10469687324) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 2007256) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144046262788145326) (lf 5903624711100845686792) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 29139004465171) (lf 139650057429044) (lf 7674593220167616217120) (lf 29139004465171)) (node (lf 3288719403) (lf 112162266251316) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027648652) (lf 1103489670777962516) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17249067233) (lf 8191102041038283653128) (lf 17249067233) (lf 17249067233))) (node (node (lf 119309428072601) (lf 123159933149280) (lf 8191246172719034187814) (lf 119309428072601)) (node (lf 1098977826827436180) (lf 12885606464) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 22817710148) (lf 1103503965234642976) (lf 22817710148) (lf 22817710148)) (node (lf 3162407) (lf 7231799293808627335180) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 8191147083631627206676) (lf 10000375941)) (node (lf 123708011454623) (lf 83570937462808) (lf 999917878491463760) (lf 123708011454623)) (node (lf 1153027620231119008) (lf 131949449314388) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 114361960628286) (lf 15906676933) (lf 15906676933))) (node (node (lf 1302667) (lf 10200743947) (lf 972874286601994262) (lf 1302667)) (node (lf 11879637157) (lf 98967589650476) (lf 11879637157) (lf 11879637157)) (node (lf 1477224663142154248) (lf 1103478674856214536) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16175177937) (lf 6493929528659879837704) (lf 16175177937) (lf 16175177937))) (node (node (lf 86321931657349) (lf 918839886160166976) (lf 8191237162221244547104) (lf 86321931657349)) (node (lf 12819226791) (lf 123157382692916) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 93468555034646) (lf 13893198023) (lf 13893198023)) (node (lf 3514795) (lf 972874285662470152) (lf 3514795) (lf 3514795))) (node (node (lf 14698127515) (lf 139653010219104) (lf 891813893100847152) (lf 14698127515)) (node (lf 9076653869361651925142) (lf 12885884992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866572952) (lf 1103503965503078436) (lf 123159866572952) (lf 123159866572952)) (node (lf 3211569) (lf 7305649320498383061004) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 7674737328758622568468) (lf 40133852274697)) (node (lf 8265006124671490523280) (lf 774704903452196892) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8338874188302428700867) (lf 125358956281956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 134704671539270) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473609) (lf 10469212171) (lf 7674737329858134196246) (lf 3288473609)) (node (lf 10994466657705893576714) (lf 1008900880974118956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 113813212455107) (lf 1103512759717183496) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859763) (lf 7674539163777948139528) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 13422362635) (lf 891813892295540772) (lf 84022336846697872777953286)) (node (lf 132503030849709) (lf 900819986669961270) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 1103512760656707606) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260687) (lf 7305793433487435923464) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 983051) (lf 8191291214212866113584) (lf 86322065875085)) (node (lf 12819194011) (lf 123158724870216) (lf 12819194011) (lf 12819194011)) (node (lf 1576312102153994270) (lf 1103503965637296166) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3309887) (lf 972885281047347212) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 828750302298767380) (lf 1204357)) (node (lf 14966595743) (lf 810731501447970840) (lf 999913478834339920) (lf 14966595743)) (node (lf 140200686117039) (lf 1080983771027472460) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025179345) (lf 1103490772168654896) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 80999653353768227677749252) (lf 105562176487435) (lf 7231844335302459260950) (lf 80999653353768227677749252)) (node (lf 10773348927599370608644) (lf 900805695434719260) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 918844288368394372) (lf 16107110512) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129856897071) (lf 6051162634893771505672) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10134659219) (lf 98965375320116) (lf 972886381498515482) (lf 10134659219)) (node (lf 95119232770189) (lf 100067638165556) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 134704671064076) (lf 114912724082829) (lf 114912724082829)) (node (lf 141304358887647) (lf 7305649318299359805448) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 101715094462613) (lf 688139) (lf 936849888703545382) (lf 101715094462613)) (node (lf 1466531) (lf 1080963974181027894) (lf 1466531) (lf 1466531)) (node (lf 132506252353737) (lf 1103478676466827296) (lf 132506252353737) (lf 132506252353737)) (node (lf 3440925) (lf 5903624713299868942348) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 7674593213570546450452) (lf 1409359877)) (node (lf 53330676293657) (lf 8412616101106624823320) (lf 999917877686157380) (lf 53330676293657)) (node (lf 175926222913568) (lf 14630715476) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 134704134553680) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046286980775231620) (lf 819738704125280280) (lf 828753600967917590) (lf 7527046286980775231620)) (node (lf 1368103) (lf 8412724189696705167388) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 76974940848136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856716849) (lf 7010429355525432049672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29138736029701) (lf 100064618512438) (lf 7305703374689027883040) (lf 29138736029701)) (node (lf 3154468903) (lf 1008905279020630068) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 114359142055956) (lf 6376005711) (lf 6376005711)) (node (lf 17248821441) (lf 7231889363602151653384) (lf 17248821441) (lf 17248821441))) (node (node (lf 7969822190145161576596) (lf 126458468032614) (lf 7305703380186586021930) (lf 7969822190145161576596)) (node (lf 1396149973036613654) (lf 1026940574693621824) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 186922681532436) (lf 1103478676735262756) (lf 186922681532436) (lf 186922681532436)) (node (lf 3309863) (lf 972859992279531532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 936849887495585812) (lf 13221666949)) (node (lf 106113677893777) (lf 14630977560) (lf 106113677893777) (lf 106113677893777)) (node (lf 4765294659) (lf 15033172054) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 130854635290686) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 810733703893778460) (lf 118759605059606) (lf 1433735)) (node (lf 1515687) (lf 100067101294636) (lf 1515687) (lf 1515687)) (node (lf 119311039013063) (lf 1103489669972656136) (lf 119311039013063) (lf 119311039013063)) (node (lf 17248952497) (lf 7305586267904576503816) (lf 17248952497) (lf 17248952497))) (node (node (lf 6641530511650192507012) (lf 1026926277217255488) (lf 8191246169420499304480) (lf 6641530511650192507012)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 12349259798) (lf 16040714439) (lf 16040714439)) (node (lf 3227913) (lf 891813890416492552) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 15301959780) (lf 7305766433879904206896) (lf 1286173)) (node (lf 106115288719541) (lf 112163608428616) (lf 106115288719541) (lf 106115288719541)) (node (lf 120410684874907) (lf 1103478676869480486) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375413) (lf 7305658327697637818380) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205143286557491204) (lf 3375481) (lf 7674755343157132083220) (lf 9740205143286557491204)) (node (lf 2886000675) (lf 7527082315773431414812) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 2080986) (lf 55531042021443) (lf 55531042021443)) (node (lf 1974503) (lf 1103496271471706186) (lf 1974503) (lf 1974503))) (node (node (lf 5436219409) (lf 810742499986800684) (lf 972891878788300822) (lf 5436219409)) (node (lf 11745468587) (lf 139649520140332) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 84671790792716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007221) (lf 6272613635771236352008) (lf 2007221) (lf 2007221))) (node (node (lf 100615985504407) (lf 112159246417996) (lf 972881984123027492) (lf 100615985504407)) (node (lf 12953460909) (lf 112162400469046) (lf 12953460909) (lf 12953460909)) (node (lf 101553310987325458780586000) (lf 1103473178505953306) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195157) (lf 8191237149027105013768) (lf 3195157) (lf 3195157))) (node (node (lf 86321998758028) (lf 131950456012912) (lf 936853188446388286) (lf 86321998758028)) (node (lf 12752076954) (lf 126457259802696) (lf 12752076954) (lf 12752076954)) (node (lf 140202833862863) (lf 96768432144426) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473729) (lf 972886380558991372) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 6124994653782087483412) (lf 286725)) (node (lf 4228128799) (lf 85772107743256) (lf 999906881764573252) (lf 4228128799)) (node (lf 35738356211743) (lf 1144046260170129480) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008928926708908190) (lf 114360618450986) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1138699) (lf 3506553) (lf 999917874464931860) (lf 1138699)) (node (lf 8338730055520019054755) (lf 8855247889082935050268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 15033368672) (lf 55531042086981) (lf 55531042086981)) (node (lf 1974473) (lf 134704671621200) (lf 1974473) (lf 1974473))) (node (node (lf 10805715081) (lf 119858311258156) (lf 7305631313796454940698) (lf 10805715081)) (node (lf 26941055131685) (lf 14631141420) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1103475376589717516) (lf 1679437) (lf 1679437)) (node (lf 3080313) (lf 7305631303900850290696) (lf 3080313) (lf 3080313))) (node (node (lf 819742003734659206) (lf 13691347020) (lf 7674737337554715590692) (lf 819742003734659206)) (node (lf 132503030833297) (lf 12214517814) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858317001) (lf 12349292570) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293463) (lf 8191246156226359771144) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3457357) (lf 8191075026037589147668) (lf 1335431)) (node (lf 14966579351) (lf 810731503863889944) (lf 7453376422963449479230) (lf 14966579351)) (node (lf 17114325167) (lf 1026932873280389196) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490593) (lf 134704671359024) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 95118293082253) (lf 123154362793995) (lf 8191075027137100775446) (lf 95118293082253)) (node (lf 125906229436579) (lf 1144026466007744540) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 16442884116) (lf 1630279) (lf 1630279)) (node (lf 140203907735759) (lf 7231754255613330292744) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161207443) (lf 1035926879402246196) (lf 7231862355198526914592) (lf 14161207443)) (node (lf 130303739076749) (lf 981894682009731124) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 87970862596116) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773386943) (lf 828753600028393480) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 119309428007063) (lf 14630838358) (lf 7305793449980110340134) (lf 119309428007063)) (node (lf 169328347742228) (lf 1144024269400375360) (lf 169328347742228) (lf 169328347742228)) (node (lf 8855378520966094717072) (lf 1103490771094913056) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3244321) (lf 7453151215494289850380) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3162463) (lf 828755799856988180) (lf 4630618117)) (node (lf 87046201075363972919787536) (lf 112160387203096) (lf 8781560015069509140550) (lf 87046201075363972919787536)) (node (lf 141300197744801) (lf 1080989262411497556) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 14899675230) (lf 1876069) (lf 1876069))) (node (node (lf 647215) (lf 83572212531224) (lf 8191102048734865047574) (lf 647215)) (node (lf 10847144907794593103878) (lf 126454307012636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 84671522357256) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194349) (lf 972858892499451912) (lf 16175194349) (lf 16175194349))) (node (node (lf 46732801187861) (lf 1035927978913873974) (lf 891813892027105312) (lf 46732801187861)) (node (lf 7449600047) (lf 98964100251700) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1103469879702585366) (lf 6375989319) (lf 6375989319)) (node (lf 3227907) (lf 8191120055436793167880) (lf 3227907) (lf 3227907))) (node (node (lf 10404098780955983101962) (lf 17047437447) (lf 972881984525680682) (lf 10404098780955983101962)) (node (lf 101717107957911) (lf 1008911877701107776) (lf 101717107957911) (lf 101717107957911)) (node (lf 1540282755446259734) (lf 1103489671851704356) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 3309867) (lf 6493974566855176880140) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3457383) (lf 972881983049285652) (lf 319495)) (node (lf 123708011454617) (lf 125354526933016) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161584323) (lf 2080854) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 114362363281476) (lf 15504007367) (lf 15504007367))) (node (node (lf 7600842271574581133446) (lf 85770967351324) (lf 8191210135125922136086) (lf 7600842271574581133446)) (node (lf 1515685) (lf 900814491527741484) (lf 1515685) (lf 1515685)) (node (lf 14564335817) (lf 111059801817096) (lf 14564335817) (lf 14564335817)) (node (lf 2007267) (lf 8781325793804024987656) (lf 2007267) (lf 2007267))) (node (node (lf 810733705035423876) (lf 918844284206678088) (lf 7305658340891777351716) (lf 810733705035423876)) (node (lf 62125695672337) (lf 1080962874669400116) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412361) (lf 1103490770423824406) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195149) (lf 1071957875511640072) (lf 3195149) (lf 3195149))) (node (node (lf 10477894764999764770828) (lf 15435874315) (lf 8191237171017337569328) (lf 10477894764999764770828)) (node (lf 12416639129) (lf 13422461000) (lf 12416639129) (lf 12416639129)) (node (lf 999919527894007962) (lf 1103489671985922086) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522869) (lf 7674638245168773726220) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 7305586274501646270484) (lf 548875)) (node (lf 6375596059) (lf 7527046284777389129752) (lf 118760544862278) (lf 6375596059)) (node (lf 1432179319744348190) (lf 1080976068271833164) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1843297) (lf 1103512761998884906) (lf 1843297) (lf 1843297))) (node (node (lf 614411) (lf 3416479) (lf 7305604289999667413014) (lf 614411)) (node (lf 55528894275619) (lf 100066027552796) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571876035) (lf 126459138850916) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175177901) (lf 14899937374) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027071633) (lf 1080958477629521964) (lf 7305703371390492999706) (lf 14027071633)) (node (lf 1351106279510458404) (lf 123156845821996) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388872717) (lf 1103486371706159116) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105589) (lf 8191075019440519381000) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768329) (lf 14630838356) (lf 8191291207615796346916) (lf 18143619768329)) (node (lf 132504104607889) (lf 1008906380142968886) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353743) (lf 14496776218) (lf 132506252353743) (lf 132506252353743)) (node (lf 3522841) (lf 8781559980984648679432) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3211601) (lf 7305649324896429572116) (lf 1597579)) (node (lf 35736342749213) (lf 8265006119719660945432) (lf 972891881472655422) (lf 35736342749213)) (node (lf 9371810785588483047582) (lf 1080976068808933452) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345375905) (lf 130853695766576) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112710479093893) (lf 9060679691) (lf 6493992586751244533782) (lf 112710479093893)) (node (lf 12148056197) (lf 1080949679992766492) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 2007224) (lf 56630151028807) (lf 56630151028807)) (node (lf 1144046262788341966) (lf 972854494452875272) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 15944596496403) (lf 12080734260) (lf 7231871362397781671968) (lf 15944596496403)) (node (lf 1062944631225090188) (lf 1144024268595068980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 936861435992506508) (lf 1103478675661520916) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153061708313116862) (lf 7453232278088559411208) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 119309428007061) (lf 131950455947350) (lf 7453376409769309945894) (lf 119309428007061)) (node (lf 101716973625493) (lf 12885590080) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 114359947362336) (lf 14698569923) (lf 14698569923)) (node (lf 3195173) (lf 6272568601973985820684) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 7453277320681902964756) (lf 9463472261)) (node (lf 123705863954589) (lf 1035911484024717336) (lf 1071975471858434118) (lf 123705863954589)) (node (lf 141300197630113) (lf 16107044948) (lf 141300197630113) (lf 141300197630113)) (node (lf 195719848296484) (lf 1103490773108179006) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1302673) (lf 1026904286984699928) (lf 7231916392896497319958) (lf 1302673)) (node (lf 12282355879) (lf 1080949680529866780) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 1103473177297993736) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194289) (lf 6051207670890045292552) (lf 16175194289) (lf 16175194289))) (node (node (lf 86321931657363) (lf 100064618807350) (lf 7305793446681575456800) (lf 86321931657363)) (node (lf 11745452199) (lf 14631206964) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 1103473178237517846) (lf 14027448519) (lf 14027448519)) (node (lf 3350935) (lf 7305703361494888349704) (lf 3350935) (lf 3350935))) (node (node (lf 10671595675) (lf 15033171979) (lf 972886382572257322) (lf 10671595675)) (node (lf 105015642841239) (lf 126456722931776) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034163352) (lf 114360215797796) (lf 15034163352) (lf 15034163352)) (node (lf 3506477) (lf 7453205258689818394636) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1368199) (lf 3342703) (lf 972885281584218132) (lf 1368199)) (node (lf 8265006124671624773784) (lf 17046896664) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15235342531) (lf 123159933026400) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 1103492972668338246) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288473613) (lf 1026906483658555403) (lf 972885281718435862) (lf 3288473613)) (node (lf 1515657) (lf 112161729380396) (lf 1515657) (lf 1515657)) (node (lf 12175202411205714526218) (lf 14496628744) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023635) (lf 7231817306008113594376) (lf 2023635) (lf 2023635))) (node (node (lf 47832447000599) (lf 1026930675263766600) (lf 7674638258362913259556) (lf 47832447000599)) (node (lf 11216124835161333678096) (lf 8265006136212335362102) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418185) (lf 134704671146006) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162383) (lf 7674701293364533772296) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305586188) (lf 16107233392) (lf 8191246178216592326704) (lf 1279039888305586188)) (node (lf 12953526425) (lf 109959216545864) (lf 12953526425) (lf 12953526425)) (node (lf 12913153249393488019486) (lf 114360350015526) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162431) (lf 936849886958714892) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 6051252713483388846100) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 774702706844860440) (lf 118760813297738) (lf 10805829787)) (node (lf 17114341567) (lf 112158239801420) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457250336) (lf 1103486374122078256) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1663115) (lf 94567060045835) (lf 6125039690877872898070) (lf 1663115)) (node (lf 10773348927599370608674) (lf 981894680399118364) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907571875973) (lf 1080989262948466788) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080994217999302828) (lf 5534653800828964536328) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1543675923) (lf 900818890580885556) (lf 7305793443383040573466) (lf 1543675923)) (node (lf 97318390292645) (lf 11543707692) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920055308) (lf 111060070252556) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 141304358953199) (lf 828752500516749320) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1261025489527685128) (lf 126452897726548) (lf 972874287675736102) (lf 1261025489527685128)) (node (lf 12148170915) (lf 131953610063926) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 1103473178908606496) (lf 132506252353741) (lf 132506252353741)) (node (lf 3277083) (lf 999917873659625480) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 828753600833699860) (lf 7158066364012550996100)) (node (lf 53328528777241) (lf 7527172385566955733016) (lf 972888583340376132) (lf 53328528777241)) (node (lf 175926223028256) (lf 125358956118100) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564843680) (lf 134703463465030) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 7526974222789667537028) (lf 774702707851493400) (lf 7674584207470803320854) (lf 7526974222789667537028)) (node (lf 125905692565637) (lf 85769960734748) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 16443490398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9372026984762097385646) (lf 6124985639985762959368) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801122323) (lf 139650056749067) (lf 8191102054232423186464) (lf 46732801122323)) (node (lf 3288719399) (lf 8855355988668131672116) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1103490770289606676) (lf 1695823) (lf 1695823)) (node (lf 17249067201) (lf 8781397851398063046664) (lf 17249067201) (lf 17249067201))) (node (node (lf 119309428007049) (lf 125358956118023) (lf 972891879862042662) (lf 119309428007049)) (node (lf 1098979476296204436) (lf 105561170034752) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 22817710100) (lf 1103512761327796256) (lf 22817710100) (lf 22817710100)) (node (lf 3211559) (lf 7305586270103599759372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 882806691967041556) (lf 11074117765)) (node (lf 88521223381137) (lf 139648177963032) (lf 1071975472529522768) (lf 88521223381137)) (node (lf 1153027620231053472) (lf 139654083772500) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906676901) (lf 134704671473726) (lf 15906676901) (lf 15906676901))) (node (node (lf 1433739) (lf 1080947482513244184) (lf 882806692101259286) (lf 1433739)) (node (lf 1368229) (lf 8855247897879028072492) (lf 1368229) (lf 1368229)) (node (lf 1477224663142137864) (lf 134702523547656) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175177905) (lf 828744803935240200) (lf 16175177905) (lf 16175177905))) (node (node (lf 99516339658901) (lf 105562176651328) (lf 7453376406470775062560) (lf 99516339658901)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 1103478675795738646) (lf 14966972619) (lf 14966972619)) (node (lf 3547567) (lf 8191147077034557440008) (lf 3547567) (lf 3547567))) (node (node (lf 14698143899) (lf 1035953267681312868) (lf 936849889374634032) (lf 14698143899)) (node (lf 9076626847213796245654) (lf 1080969471739166784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 1103512761596231716) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244337) (lf 972867688861040652) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 972886381095862292) (lf 9739988966106397196292)) (node (lf 1335331) (lf 94568469331996) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 139653279334500) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 14497136710) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957257) (lf 10470121500) (lf 972886381230080022) (lf 5435957257)) (node (lf 10994466657705893576714) (lf 11543412780) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 81373255860236) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 972862191034384392) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 1080973870792310856) (lf 936849888569327652) (lf 84023517438318590189256710)) (node (lf 12953460911) (lf 900819986804178998) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 130851950936086) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293455) (lf 7453367386077380771848) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 1138808) (lf 999917876343980080) (lf 88521223348365)) (node (lf 12013887643) (lf 8855446071655795523656) (lf 12013887643) (lf 12013887643)) (node (lf 123710025195727) (lf 1103512761730449446) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 8191237151226128269324) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 7231844334202947633172) (lf 1335429)) (node (lf 10671579287) (lf 8412526029114077249560) (lf 122060287705182) (lf 10671579287)) (node (lf 140200686117023) (lf 8412724216084984234060) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345490649) (lf 108863462883376) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 81000833945388945089052676) (lf 112159246352395) (lf 7305631311597431685142) (lf 81000833945388945089052676)) (node (lf 11611185315) (lf 8265060165114212745244) (lf 11611185315) (lf 11611185315)) (node (lf 8412634141899923931268) (lf 17047617648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503521126143398363182) (lf 6124949611188743929864) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403094675) (lf 98965106901044) (lf 6125057710773940551712) (lf 10403094675)) (node (lf 130303739125925) (lf 105565196386356) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 1103503963892465676) (lf 130305886871749) (lf 130305886871749)) (node (lf 141304358887615) (lf 7674584199774221926408) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 119307280507029) (lf 1138772) (lf 118759605190694) (lf 119307280507029)) (node (lf 1466515) (lf 139650191523894) (lf 1466515) (lf 1466515)) (node (lf 123709085524113) (lf 96767761055776) (lf 123709085524113) (lf 123709085524113)) (node (lf 3473693) (lf 6124985642184786214924) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 972868788909555732) (lf 2483101701)) (node (lf 53330676293649) (lf 109961363914776) (lf 1071975471724216388) (lf 53330676293649)) (node (lf 106115691389089) (lf 1026943867054456916) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 13960151120) (lf 15369789603) (lf 15369789603))) (node (node (lf 647185) (lf 864774700399067160) (lf 7231871356900223533078) (lf 647185)) (node (lf 30239724199971) (lf 123155772080156) (lf 30239724199971) (lf 30239724199971)) (node (lf 927851487757353094) (lf 1103463281693196296) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 202317723713616) (lf 7231790284410349322248) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 46730922074117) (lf 100064618528822) (lf 7674638256163890004000) (lf 46730922074117)) (node (lf 4228243499) (lf 1026919677798547508) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 14496727060) (lf 7449747535) (lf 7449747535)) (node (lf 1157564758318907584) (lf 7305676339897124077576) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 7969822186296669536392) (lf 1785991) (lf 972874287944171562) (lf 7969822186296669536392)) (node (lf 170428463505446) (lf 1035947773948379200) (lf 170428463505446) (lf 170428463505446)) (node (lf 52232641372183) (lf 134702523777060) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326247) (lf 8781325796003048243212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 118759605043220) (lf 13221798021)) (node (lf 123705863938193) (lf 8412724187497681911832) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 123153356161110) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 1103490773510832196) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 810733704162213916) (lf 999900282413105174) (lf 1695879)) (node (lf 1368201) (lf 105564659515436) (lf 1368201) (lf 1368201)) (node (lf 14027399367) (lf 107761266884616) (lf 14027399367) (lf 14027399367)) (node (lf 16174948529) (lf 7453160220494521352200) (lf 16174948529) (lf 16174948529))) (node (node (lf 702645114753925252) (lf 12886007872) (lf 972891879459389472) (lf 702645114753925252)) (node (lf 35737416622125) (lf 1144040761269731380) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 1103486372377247766) (lf 16040845519) (lf 16040845519)) (node (lf 3260681) (lf 909828288926007304) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 1080989263955099748) (lf 972881984928333872) (lf 18143888236565)) (node (lf 12416639157) (lf 918844283200045128) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244874) (lf 96768163708966) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391797) (lf 8191102043237306908684) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205143287027277830) (lf 3408249) (lf 8191264177221939052564) (lf 9740205143287027277830)) (node (lf 11476967587) (lf 810733700471226396) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 131956026048624) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892553) (lf 134704671572042) (lf 1892553) (lf 1892553))) (node (node (lf 9731940489) (lf 900814492534374444) (lf 8191291199919214952470) (lf 9731940489)) (node (lf 11611234467) (lf 11543429164) (lf 11611234467) (lf 11611234467)) (node (lf 927853687049044106) (lf 1103469879031496716) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114783975) (lf 6493974564656153624584) (lf 17114783975) (lf 17114783975))) (node (node (lf 6715326495144419672198) (lf 112159246434380) (lf 7305793448880598712356) (lf 6715326495144419672198)) (node (lf 11879686289) (lf 1144026467752575030) (lf 11879686289) (lf 11879686289)) (node (lf 101553901283135817486237712) (lf 1103475377529241626) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162391) (lf 8781532959386884407304) (lf 3162391) (lf 3162391))) (node (node (lf 87971467526284) (lf 139654083960944) (lf 118760007991358) (lf 87971467526284)) (node (lf 11946770586) (lf 131954818023496) (lf 11946770586) (lf 11946770586)) (node (lf 140202833862815) (lf 12349423658) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506497) (lf 972891878117212172) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 6493929535256949604372) (lf 548869)) (node (lf 6375612447) (lf 8855139800492854706200) (lf 1071964475802632260) (lf 6375612447)) (node (lf 11732417495893667069982) (lf 119860458324044) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1144037465621479582) (lf 134704671309866) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 106507) (lf 3539321) (lf 6125012669280108625942) (lf 106507)) (node (lf 1351717) (lf 810733702887145500) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 17047486560) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131956832239816) (lf 14497218640) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 11879456905) (lf 1026915282100977708) (lf 8191075029336124031002) (lf 11879456905)) (node (lf 26941055131661) (lf 1080983768879988780) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1103478675124649996) (lf 44535388921925) (lf 44535388921925)) (node (lf 3080313) (lf 7453205256490795139080) (lf 3080313) (lf 3080313))) (node (node (lf 1253401) (lf 1080976069815566412) (lf 972886382169604132) (lf 1253401)) (node (lf 12953460881) (lf 1026940574022533174) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573325) (lf 1103490770692259866) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326231) (lf 7674755336560062316552) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3490125) (lf 6125057704176870785044) (lf 1597575)) (node (lf 14966841503) (lf 1144013271599579160) (lf 7674737351848366751806) (lf 14966841503)) (node (lf 17114325151) (lf 131955086458956) (lf 17114325151) (lf 17114325151)) (node (lf 141302345441489) (lf 14496956464) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112710479126669) (lf 126452897726475) (lf 8781370837496880168982) (lf 112710479126669)) (node (lf 12148121765) (lf 1026906483659014172) (lf 12148121765) (lf 12148121765)) (node (lf 47833655337027) (lf 16442982432) (lf 47833655337027) (lf 47833655337027)) (node (lf 140203907735727) (lf 7305541231908302716936) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 12080021511) (lf 972867690203217952) (lf 14161240211)) (node (lf 792728653582860428) (lf 109963242962996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323533) (lf 1103472078591655956) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153061708850118878) (lf 7010510420318724866056) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 88520954912905) (lf 123154362794070) (lf 7674728331454972461094) (lf 88520954912905)) (node (lf 169328347742228) (lf 8412634137495366893632) (lf 169328347742228) (lf 169328347742228)) (node (lf 8855446076609906966672) (lf 108862389141536) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3277089) (lf 7674512144379207122956) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3244383) (lf 828759098391920660) (lf 2483200005)) (node (lf 87046201075363972785569808) (lf 8855355973274968883224) (lf 972891882009526342) (lf 87046201075363972785569808)) (node (lf 106115288670369) (lf 125352379449428) (lf 106115288670369) (lf 106115288670369)) (node (lf 23891583044) (lf 134706147819630) (lf 23891583044) (lf 23891583044))) (node (node (lf 81605370723245044590002182) (lf 83571944112152) (lf 6494019608349008805910) (lf 81605370723245044590002182)) (node (lf 10847144912192639614982) (lf 131951865233436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 1103469878763061256) (lf 1646665) (lf 1646665)) (node (lf 132507192107185) (lf 8191020976244990836744) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801122309) (lf 12214919222) (lf 936849888300892192) (lf 46732801122309)) (node (lf 11879702699) (lf 139650057011252) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 87970996813846) (lf 7449731143) (lf 7449731143)) (node (lf 3293443) (lf 828759097586614280) (lf 3293443) (lf 3293443))) (node (node (lf 10404098780955983101962) (lf 1026943869403299936) (lf 972885283060613162) (lf 10404098780955983101962)) (node (lf 105015777091735) (lf 125357211287616) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622395033) (lf 1103490771363348516) (lf 123709622395033) (lf 123709622395033)) (node (lf 3391789) (lf 828750301761896460) (lf 3391789) (lf 3391789)))) (node (node (node (lf 581639) (lf 3162479) (lf 7305793440084505690132) (lf 581639)) (node (lf 123708011454609) (lf 1144039659879039000) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 1026943874973335648) (lf 15235326147) (lf 15235326147)) (node (lf 16577847527) (lf 134704671522884) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 85771235786780) (lf 7305793441184017317910) (lf 1187857)) (node (lf 1351817) (lf 1144024268058198060) (lf 1351817) (lf 1351817)) (node (lf 14564270217) (lf 1103496267042521096) (lf 14564270217) (lf 14564270217)) (node (lf 2007251) (lf 5903651732698609958920) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 109960223162440) (lf 7231889378995314442276) (lf 1237015)) (node (lf 62126769446929) (lf 1144046258827952180) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434569) (lf 108861718052886) (lf 62127843434569) (lf 62127843434569)) (node (lf 3244301) (lf 7231979435594699227144) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305635348) (lf 1080990363466727526) (lf 7453376415266868084784) (lf 1279039888305635348)) (node (lf 12953526453) (lf 1080973869248577608) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1103490771497566246) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 972874285930905612) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 7674521155976508391444) (lf 286739)) (node (lf 4228112407) (lf 774702704428941336) (lf 999907981276201030) (lf 4228112407)) (node (lf 12953575607) (lf 112158239785036) (lf 12953575607) (lf 12953575607)) (node (lf 53332689952801) (lf 130853293113386) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155211) (lf 3383707) (lf 7453178242589612261398) (lf 1155211)) (node (lf 55528894341157) (lf 105563585773596) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 131956697071716) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 134706148081774) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 94567060668460) (lf 891813891624452122) (lf 14027202705)) (node (lf 1351106279510458380) (lf 1008900882584829996) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920104516) (lf 1103489670241091596) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2105581) (lf 6125057697579801018376) (lf 2105581) (lf 2105581))) (node (node (lf 18143619751945) (lf 123154362794068) (lf 999917875538673700) (lf 18143619751945)) (node (lf 8855301943827497320592) (lf 125356540198966) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709085556937) (lf 1103503964831989786) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162395) (lf 972891877848776712) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3244369) (lf 7674584206371291693076) (lf 1335443)) (node (lf 35736342749209) (lf 105563317338136) (lf 8191291221909447508030) (lf 35736342749209)) (node (lf 1581121) (lf 1144046260438564940) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 12752191550) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112711552835717) (lf 17046757387) (lf 828752501456273430) (lf 112711552835717)) (node (lf 15369412773) (lf 85769960718364) (lf 15369412773) (lf 15369412773)) (node (lf 56630687899719) (lf 16443228222) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144046262788341934) (lf 8190984947447971807240) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 29138736029715) (lf 1080962875676033076) (lf 7305658338692754096160) (lf 29138736029715)) (node (lf 1062946280693858444) (lf 918833285667848244) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062963875027697804) (lf 134702523645972) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1148553160883421374) (lf 7674593206973476683784) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715631349897) (lf 9060679766) (lf 7674737338654227218470) (lf 101715631349897)) (node (lf 1098979476296319140) (lf 105561170018368) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698569875) (lf 134704671227936) (lf 14698569875) (lf 14698569875)) (node (lf 3227941) (lf 6493929530858903093260) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 7674638249566820237332) (lf 10000343173)) (node (lf 106113677910169) (lf 10201235480) (lf 8191291228506517274698) (lf 106113677910169)) (node (lf 869299194036617376) (lf 983124) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789637) (lf 1103492972131467326) (lf 15369789637) (lf 15369789637))) (node (node (lf 1433745) (lf 1035911486239457304) (lf 7305703369191469744150) (lf 1433745)) (node (lf 15503646887) (lf 1144046257217339420) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 1103475376321282056) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419363505) (lf 6124994647185017716744) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516071190675) (lf 139650190983175) (lf 7674728328156437577760) (lf 99516071190675)) (node (lf 12819226795) (lf 1080983769416859700) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 91269531746326) (lf 14966989007) (lf 14966989007)) (node (lf 3449251) (lf 7453277314084833198088) (lf 3449251) (lf 3449251))) (node (node (lf 10537361555) (lf 1080987064931844192) (lf 972891880130478122) (lf 10537361555)) (node (lf 7010591510958326464662) (lf 1144040762075037760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564262040) (lf 134704671260708) (lf 14564262040) (lf 14564262040)) (node (lf 3522861) (lf 972865489837752332) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3408241) (lf 8191237155624174780436) (lf 1630343)) (node (lf 8265006124671624773776) (lf 1080947481506611224) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161633475) (lf 15302606948) (lf 14161633475) (lf 14161633475)) (node (lf 16577781927) (lf 111063962566726) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957261) (lf 1035913685262712860) (lf 8191237156723686408214) (lf 5435957261)) (node (lf 828759099600830600) (lf 1144026467081486380) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1486229663507824650) (lf 1103503963624030216) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 2023603) (lf 7305604282303086018568) (lf 2023603) (lf 2023603))) (node (node (lf 47832446984211) (lf 1035937874518523976) (lf 972874287541518372) (lf 47832446984211)) (node (lf 11879702701) (lf 105565330604086) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192781) (lf 14496743446) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211535) (lf 972881982243979272) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397525) (lf 16107044875) (lf 972888581998198832) (lf 88521223397525)) (node (lf 864792845495992472) (lf 14631370824) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1576312652513787934) (lf 134704671277094) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3244351) (lf 118759604977676) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 6125039689778361270292) (lf 1106053)) (node (lf 10805829783) (lf 1144008873553002520) (lf 1071967774337515594) (lf 10805829783)) (node (lf 106115691372703) (lf 1026940575498928204) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457250336) (lf 104465416306736) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1155085) (lf 98965106622475) (lf 6493974572352735019030) (lf 1155085)) (node (lf 10773348923200854310916) (lf 109961632350236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 1144046262049177700) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 918833289090400308) (lf 7453376403172240179226) (lf 1812111379)) (node (lf 97318390292621) (lf 17047060524) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 1103496267310956556) (lf 114912724082885) (lf 114912724082885)) (node (lf 141304358953183) (lf 7010501413119470108680) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1261025489527668744) (lf 688135) (lf 882806693175001126) (lf 1261025489527668744)) (node (lf 12148170899) (lf 12214796342) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 91270202834976) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293467) (lf 1071975467697684488) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3391829) (lf 7231871355800711905300) (lf 1089541)) (node (lf 53330676293661) (lf 900803493995544600) (lf 972891881875308612) (lf 53330676293661)) (node (lf 1441187619047604256) (lf 1785940) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214162190496) (lf 13289062470) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 7527046280383705464964) (lf 810731504870522904) (lf 972867689532129302) (lf 7527046280383705464964)) (node (lf 125906229436549) (lf 1026940572277702684) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 16443621486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144045712428351662) (lf 6493920521460625080328) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 29139004497941) (lf 864791193073483830) (lf 828759099197227040) (lf 29139004497941)) (node (lf 4228259887) (lf 918833288083767348) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 108861583835156) (lf 5436465227) (lf 5436465227)) (node (lf 17248952545) (lf 6494019600652427411464) (lf 17248952545) (lf 17248952545))) (node (node (lf 6789122479188201341064) (lf 125358956404836) (lf 8191291208715307974694) (lf 6789122479188201341064)) (node (lf 1499191) (lf 139650862334016) (lf 1499191) (lf 1499191)) (node (lf 186922681532436) (lf 1103473179177041956) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227943) (lf 7453160222693544607756) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 891813891221798932) (lf 13221601413)) (node (lf 106113677893785) (lf 10201251864) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027619828400288) (lf 17046634580) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369543845) (lf 14497071166) (lf 15369543845) (lf 15369543845))) (node (node (lf 1695883) (lf 83571944390680) (lf 891813891356016662) (lf 1695883)) (node (lf 12416589991) (lf 810742498980167724) (lf 12416589991) (lf 12416589991)) (node (lf 119310502125765) (lf 12349145096) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057660081) (lf 7010438362724686807048) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516071190661) (lf 105562176667712) (lf 7674737335355692335136) (lf 99516071190661)) (node (lf 16040583343) (lf 8855464075059188760628) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 96767089967126) (lf 16040714443) (lf 16040714443)) (node (lf 3178761) (lf 855785093397463048) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 15301927012) (lf 118759605272624) (lf 14698111123)) (node (lf 9076653869361651826838) (lf 139650862612544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 130852890460196) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260721) (lf 6494001588452941152268) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79791760533807327459983364) (lf 3506545) (lf 8191246162823429537812) (lf 79791760533807327459983364)) (node (lf 2617548835) (lf 8855211860285916020764) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 16107913328) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504023753) (lf 1103503967784779846) (lf 15504023753) (lf 15504023753))) (node (node (lf 3288604689) (lf 85770967646236) (lf 8191246163922941165590) (lf 3288604689)) (node (lf 1342096881098178570) (lf 1080958476085788716) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 120410282221763) (lf 1103464381473275916) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108019663920054450) (lf 6051252706886319079432) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84023517546408279848181766) (lf 109960223457352) (lf 118759605174308) (lf 84023517546408279848181766)) (node (lf 16174686383) (lf 109963377180726) (lf 16174686383) (lf 16174686383)) (node (lf 62127843385361) (lf 1103472078994309146) (lf 62127843385361) (lf 62127843385361)) (node (lf 3326223) (lf 7674728314962298044424) (lf 3326223) (lf 3326223))) (node (node (lf 87971467575444) (lf 2080903) (lf 1071975470382039088) (lf 87971467575444)) (node (lf 12752142506) (lf 1008916275747618888) (lf 12752142506) (lf 12752142506)) (node (lf 140202833862875) (lf 130853024677926) (lf 140202833862875) (lf 140202833862875)) (node (lf 3408193) (lf 7453376395475658784780) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 7305631310497920057364) (lf 1597573)) (node (lf 12819095707) (lf 8486313005409049673752) (lf 130856380727406) (lf 12819095707)) (node (lf 12819292335) (lf 123158993305676) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179297) (lf 1103492971191943216) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 81000834017446539126980612) (lf 9060384779) (lf 7453205264187376533526) (lf 81000834017446539126980612)) (node (lf 12148056227) (lf 112160655638556) (lf 12148056227) (lf 12148056227)) (node (lf 1026930679425286276) (lf 2080888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1648379043718479918) (lf 6272523563778688778248) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14161191059) (lf 119858848129076) (lf 6272631663363885400096) (lf 14161191059)) (node (lf 130303739125901) (lf 864790092555223092) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 122055186694156) (lf 112713566560397) (lf 112713566560397)) (node (lf 141304358756543) (lf 972867688592605192) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88520954929289) (lf 131950455947348) (lf 999900283486847014) (lf 88520954929289)) (node (lf 1482805) (lf 109964048269376) (lf 1482805) (lf 1482805)) (node (lf 132506252353681) (lf 134702523744288) (lf 132506252353681) (lf 132506252353681)) (node (lf 3522845) (lf 6493920523659648335884) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 8191102047635353419796) (lf 4630585349)) (node (lf 87045020344130017658339344) (lf 900803496411463704) (lf 7674755370644922777670) (lf 87045020344130017658339344)) (node (lf 141300197744825) (lf 15033172052) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 16443441336) (lf 15504007363) (lf 15504007363))) (node (node (lf 385035) (lf 900803497418096664) (lf 7305658333195195957270) (lf 385035)) (node (lf 56628540137507) (lf 125354795368476) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486430125394151096454) (lf 81372987424776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317723713584) (lf 7305577260705321746440) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 46732801155093) (lf 119858982346806) (lf 972874287273082912) (lf 46732801155093)) (node (lf 7449468971) (lf 1035926877187506228) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 1103503964429336596) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 7453250292487068925960) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576584) (lf 1785867) (lf 8191147095726255112234) (lf 7969822190145161576584)) (node (lf 170428463505430) (lf 14631305280) (lf 170428463505430) (lf 170428463505430)) (node (lf 188022797295686) (lf 12349374500) (lf 188022797295686) (lf 188022797295686)) (node (lf 3162411) (lf 7305604284502109274124) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3457381) (lf 999900282278887444) (lf 1105927)) (node (lf 123708011454621) (lf 123155503644696) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033746499) (lf 15301640278) (lf 5033746499) (lf 5033746499)) (node (lf 196819964190790) (lf 108864805060676) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 1433759) (lf 819740903148535836) (lf 1071957876451164182) (lf 1433759)) (node (lf 12416589989) (lf 864785694508711980) (lf 12416589989) (lf 12416589989)) (node (lf 119311039013061) (lf 1103490769484300296) (lf 119311039013061) (lf 119311039013061)) (node (lf 141303419117745) (lf 7674521149379438624776) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 810733705035423890) (lf 12885426187) (lf 8191291205416773091360) (lf 810733705035423890)) (node (lf 62126769446959) (lf 131953475846196) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125297862) (lf 104463671476246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3293449) (lf 936849886690279432) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 125353386246244) (lf 7305793455477668479024) (lf 18143888236557)) (node (lf 101717107974297) (lf 109956934828104) (lf 101717107974297) (lf 101717107974297)) (node (lf 122060489244826) (lf 12349390886) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424565) (lf 972870987395973132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10268844169) (lf 3424633) (lf 972891878654083092) (lf 10268844169)) (node (lf 11476983971) (lf 8412526031313100505116) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 17047437432) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175112393) (lf 1103503968053215306) (lf 16175112393) (lf 16175112393))) (node (node (lf 10805715085) (lf 918828891043889196) (lf 999917874599149590) (lf 10805715085)) (node (lf 11745452195) (lf 94566053756972) (lf 11745452195) (lf 11745452195)) (node (lf 981897982156300426) (lf 1103472078054785036) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17114783927) (lf 828750301493461000) (lf 17114783927) (lf 17114783927))) (node (node (lf 711652314142883974) (lf 1026932874287022156) (lf 7674728330355460833316) (lf 711652314142883974)) (node (lf 16174686381) (lf 12214501430) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461298487312) (lf 93468823470106) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211543) (lf 7453376393276635529224) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 17046757496) (lf 891820490707484740) (lf 1302559)) (node (lf 104465551409306) (lf 13422755912) (lf 104465551409306) (lf 104465551409306)) (node (lf 140202699612367) (lf 1103486373719425066) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522881) (lf 999917873928060940) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p36366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c05b43b38df60eca27ec09509f9140604a850085a301b4168430181260c0225fc06f097d05f6035817c830b01ac0c2408380d2020a05ac08f016902ce04780b28173023c05c417f80d605fa32cc6f90cb10ec637d83b0876b1bec1da43af8df60eba92ec09124b9076604881d8898301bc26044c380de130a997c19b265d4a1637d9284a50311a4940525980da49629c6c7330e254e2e3478712a713066c9c3532da65a01d23dcc21700d606643dc41c58112045c0ee81c4a70f046c0c0c06b03011f2e43a87caa61303cc98453638a4e49aa3e2c217030701ac0c1476d81fe023c05a80b304d61db413447c18d260ca23b4c33701ee10c41b442f585ea1f043e2888b10961f4c3b48369013610bc9b1476d8e76497a063c0c70a76183c3b688890f4220ac12283630afd4e1631485a8a707086c30f826a898b01bc2625381898e17429bfc7310e591fce42587f2a6fb10343dbc7b710f21fba9bdc20f25c1207e3fa881ea6f31d8c3c7c8890f1d4dde04380ed0616010c04d5375822a06240b9537380621282162c0650589031e07d853b018d1dce3b980c6a6e3171c31b536f821e4db62a780e4a69b00549a687668f671ecc04f437586ea03921bbc37701c94dae4038756a6d320043ff843aa6cf06841ec53658f2220229b1c1db04d14d861f283d0a6bf14142d252d786764b5a40cc88b10314d76049834701c913fe04a84fea6b70184063876d11121d5c03c8005260d4d661c280e4a6af042c13552ef818e4bbc0ba4503812a140a9aac3b925c14d4e01c809ea6a31d6c3e1457d905615f29a7c7b301351dde3bb80c6a69b21e43a2534b818e1db4444875700f14d26030818d02e94d1e3b680c6a68b0e2422a5307a5b20b123ddd3070f754cf6030933ca6871d6c3ea5341831a4cfe078807d80c201f299ec03d00e94cee0c680f1066a4b8299cc06125d14cde218836ca5f7183c2c052e180c24bec42587bb0586003c00292e0a5f701843af878525f51fc643487f0a66b1e043c952e5802a031c9728742a667212c3e2533180d608940bf480590f22012997c11b262d20463fa88108f671ecc063476f8ede031a936c0c70af649b43b6532da62608fa995c75b0ecd0bce04582f2a65320cc3fa876aa60f212c3b44321811e04041909306a64f21fc3fc47418e8220ca992d32314422d0409c8a82a6474c8c09b813f15554c8e527814514091d4e3a9883ca64316ac309487f910221fa3bac775018d20de4468836a63f19ec35b531d8b2a1b8298dc2e908a921ce07f8872a6331544072474981fa1d2298bc06b04460f1c0be47bf91121efa98ac8790f6d4c4e3d2875b90f21d6a984c06526114c460c6823ea61f04343148270a61b0e84965d2cb0e0d4c2e1728328a517013c9455309807601d23b2c88b0ec94b4e969836aa60f015405952ff8116019413d92ff05ea1ed444587c0a60b097c22b47b38eda22243b1474d81da0c2c1b54749811e01340594741818e1d343bb40078f661eec3a087490eae203c00347718ee2031a003c00700f1202e43c880aa607088c03583c703054c063dd884b101d4bfe13d82c4a5fb117c2de84baa5f701d40018172a5f3026c1b492f78eca222c3e952f5812a4bce2a580e4a5e34bbc06352eda5da031a3c0c8790f014bbe3c088790ee14bb63b9928702e51f663a487d8800f001c25b4873811e07d4439477d91121df2975c063007a03c40c692e980ea4b4606392d10ead1e564348794a5bb4b743d952e791121eca3c8c88b0f21201e4448806a5cb222c3b752e38f4209023dcc11b02f91e0e3c188690f714b860b9807525bf1df496ec8890ead1dee445877aa4ff025493f52db8e921eea96cc7bb018e1d243ba52d784f60b0a96ac36925a7031c3e892d191121db2439c05301651d463a888728fd70abc94947558eaa1faa3a9c75311094b3e11a8612a59b029c29952cb90fa1f7644687dca58f1bec963474f90fe1d3c3fc8432a59312bc2df52c787220ec2962c851258720e42da488f90aa1d4c3fe84348fcf223c3f352c1846e10d23efc7df086a1d3c3fc52bf82da0efa95ec79b1073220441c52bb82da06423c5c7530f154ae60b690f4a56f20d4420c88f10814ad61fc83fb07360c02959c79b256322043ef4379871a0de407252af8d8a1c4a956c02f0062190a955c0a704ba07e2954c25b014e07e2953c16d0b814a961b3823908754a8e1a68300a5431c1494fc6110b5721fc44088508b43168406885aaa53b006c018849aa5373fcc18591e2a5330fe41fe9297812609f41a78300a52b10541fc52938df60f9c1d75291819a034430247ed91121fb2947c7350e254a3606880e104d512f603784bca51701a408281a701054a26406928790d21e0a332c06f0aa612fc332866d0ded4a161c983aea507035c06e8034a50301bc2a984bca4ff1554281527d8366174a93dc55d01c949e608f85b0a4ef086c30252758a6e15fa939c1ab0ba521164448844a4e3046c0ae427381960364137426d84e60334136526f82160e3a936c889105549ae3168712a4d3188438946078e761c4a301c60701c2180a933c2b7054a00d2932c6e70e25498e383864924c321f442dc88d10b5497e3498712824f047c09381f68b17162c2ce80e4a4bb049c0ec525b86c61b0a92cc27f069a0b42610c56d0ae6308292bc4af09a1) (ReplayFast.packedGroup 6 0x156c2615497888e10f48ed5495a8021fe2028c0510105524e3269261a4c21c1aa48d48101ca02441fe497fa9222594240897ea923121423e896ca91f14242838fa0a91b1afca45c75111054db604392ee897314e4266936d0971410619a83392081522601c85090139521e02c81608ce719cc1685485841204640e35483a6761d9a9e5d32b01351b7e07480392796188c2d181db0dbd5206049834f01c951fe05b8691094151f63a18758a5df018c977533584124cd2a3dc27b05e551e63998726a8ef18fc38086f6a8eb02a41955473866609e418282f2a8e31aec1b6546f843a04840c244a38aa6128a978c20325e205daa36c323020202daa35d2b10ff151a6207839907ed519e05881fca8cb18cc31a85c70b494dbe22b936f0c6d518e1148612a8c3216c324545f82aa0ec2a2ec2e7037d059615383ae82bf059400d815ea8b71e644275459869e10b2a2bc1030b4d128e23484be8933126400f84a2a8ab040c05b545380ae147c231849aa8a31f941d0544f8de61962a26c39307f9512e42d8646a89312142895447906e16caa22c2b30765510e1c983b2a8830fa41da543f816250f60e981faa8771cdc3895439a86616d2a1bc25f08a550d627b85dc8b5716ac3825433907a221438254318e720e2422b542f90fa1c12a16c6f9271550ae39c8712a85318f431d8034a84f16d42d9812b08ea07f429982290ac21862a12c6ed0bb94d661b99358a847074c2ef54218d4e1a94072824d0b3e18d2a0fc6a701c94c9e38293270869093612e824d01c950761b1830ea83705140f55419880210d2a0bc1ad03ed505613e8300a8270234043940ca8230f9c942540f86f611423cdd4010f3550362b78510a8170d6c1148454a813074c2ef872307f1501e0448087280b08dc0f454038dc61c4aa00c87f0e090796044808d010e0794288879d904a1e72407c065101e202c96d93ff8ee2002c16253fd811a150c42b53fb811e03fc07252a9a552039404781f889af118426b84bca227015c05a509189fe140c2318532a117422c10493faa1174244845821122254246107820b042642429e5c10d27954fee106820b21c94fe625b936da6d601e2944c21b021a4db20bcc0630b7a21d49448178880f0cdc2188406a7ef03b428580450f654fd68f593f38996478a9f8c04d01694fbe2a886b0a7db02442fd85f701ca008c0ec53eb8d2614c29f4c5c70c614f9e218820526594f9610783b902e54f8e3ab8078a7c318ac389524f807a01e291fc54f0c1511b6236853b0a8a48fa236d24f0a72490a235c46d08d61bda9efd2dd05894f76233849aa7b7113438953d989b6130a9ebc6a50e4d4f5613b933d25ba0b0a9e9c391075d485e29e8539242e482433484d9097d4f4629d8856a79f00e4267850d00ee4cac04e52e38efa4b8a9e0d3c108591b7e282809c8daf1b7c36b8712a79b03a401c8074867f0cfc3b853cb8c4609ba9e4c68b0e254f1e0d993c58c5217429e1c20b038d4f061cc83fca77f104c072536f8692089c9b7527b844e49ea9dec45b09694eee08d81848f47090404e87650f454ee6233849ea76715749d953b78ab2131293dc35724f54ed69898240a7671c949d153a98a9a4ea29d8c50d01394ebe2a684bca75b0e843ee87f708651db69d580ff0ed94eae36c86d30e254ea623084bca74f0d8c5af53a590ae4b8a2bec8570af94e8e1ab86b4a74300bc15c539f83b6058a9cec71f0e254cd60ba9335038d4e6e18180b6a72f09ec9cb42f581e60ccc045830700720bd29a8d35105e54e663ad8078a72f1efc17c53958df60fba9c9c223023605f29c8c46109b2127a9c7c7250c154dd6392835708594d8e32b849ea6a71e3c0e353498eb601f29a3c00526771d6c03a533788c2127a983c10d04d54c0696f807488cf119c23286f6864b01541928529016d4bfe18180b2a5fb083442b52fb866a4be60768043061622323b6c5a926c616921ebc05303ea1db21e7c3cf0dde0f5a975d301096d031e07d80c6911b021c97c47b3810e1eca445c065260d001e03380069113080c975466588d21992440c53b25f521e619b933690eb150497e486d84064dd2435c203269121a6101933a90cf021c9a9486586764bfa03cc06100f101d6030807480f7018403d407780c201da161c0650585027e043809e8143021c05042f781160bda0e3c089038d072e04481ca896f019c25b409b810e026a25ac067096912ee03384ba8973019c25c42c780ca0b1a164c065059105e6031817882eb018c0ba417780c605da0b9c06302e513b604684ec89df0234277409d810e027217cc08b05f113c604684f0839302240e448439102210a3f4c8810fd12176440885c9043223441047c7911a1f1a3ccc88d0f311d1643c87448f5f21e43d7485791124d1a39fc8890e7d205e44488669003222440b47ff90021ffa3f2c8010fc91f3e40087ce8f3f20043cf478d90021e3242ac85710a920f642b883c904f215c413485f90ea2192412c8751049205643a8814909b21d442f47f58fea21b2425c7f5109920ce3fa88329007212c43547b190961ec23d3c8690f4d1d0e44587428f5b222c401474b91161eb200ac74b00291d1e3a380148e8b1d1400a47438e86005239fc73f00294cb6078806126594b5e03292d6838b08040e252a381264a8a27dc09509f502ee04780ba816f)) (q (ReplayFast.packedGroup 6 0x533e2ba84c701ba032c037806d00d601a402f9597037e224490690db233a48648a484cb040616a42d180f124061ae43658517243e48541a1865d299d55ae282806f00da01ac02f84cb007e466486b914523a60d0c078820300ea1d5c3ac875f27fa1d943ec920906da146c11b809d1fd555a6905936389964802882c027002e4d8a2bac57500de564cacb920c8aeb569c26385752b2655a4ab585c92ad93f2e385887b108216fa7dfcfbf220a07847e54fbf83c607747df556d830e133c26380dd01b201bc036806b004e005c739956d246243d48d890750c16045424f95710cae461c99e87570efa4f949ce9228aad755a4ad384cf2b26131c037806b0ba243d483a818b11ae230c3a9c70b0ea616caab4d5a7099e564c2b58573098e0364065806f2ad206a413885d1089639cc91887132afa55aaab4d5932ad201bc0d68e74aad7009c00b89870d021272ab4d5a72b2615cc26380dd01b201bc2e88e732ada55ac30588d52ad256b63988712ab5706348a655a98ca61c4a978c3b906824bc2ad3d5932b4b01a40378ce0ab471a4c0588532ab2715cc264959313f61c2c43e88370b66267aad0c43d04e1567e34382e905ca196c7a58f192b3b09dca9a5599836609c2990d3210e15564eac99598ab3706b42e8558581ba009cac2559980d213242668f792b2f131c2e4559588be13b2ac8c027002e5642ac9c027002e131cac8c681093d246e03680691e62017c7cb95650686246aac7c90f12620a3c4ef558d8fba0e82ac5c3b925d932fe0348cbe9d2f3a5c74c81e11dcd3a5e0f181dd1d2d1936147864cab13009c00b868b0ca61272ac3c0d90196061c1389558ab0b1a2c27e558380d2021c046889d1d46147c7ae558191424bba366c343066a3d943668f46aaff47fc7ad494b929625029fcc013000a4fe2abec68b13d955ee2db94c3a98620eaabcc4cf21cd55a646595690ad61a2c460557780d23d62abac06f2aea13342679066aaeb01bc0348ebf09923af2aacc06b00d25562ab9c3930761252e2b9894aa3ff133426791feaae3009c00b8653093d55be3488712aadb01bc0348f95099a492aab5c06f00d6133487a818d22b155a6465857311a9559e99e87570582215aab2c06f00d23e5c32e8f82aac74d0c1b5525581b201bc03590fb248e0ee432e922d26ea4952ab0d0b71e3e0634893555f80d23e52aaec0dd019616a49295559a036556475c806b00d2556e0c48ed4aab301ac80d80691dfd406e80d818d031e402280dd01b03164262aabd4ed0e2555560c590d8aaa706348a554ed81ba032ca76555181960374aa7d3ab0b5155360c5818d20493b1e03580691dc63c340c48ec6aa97074c0fb55498fba0e8aaa3c18d031e403aa8dc41508a95466a8c951aaa8b01b4035842307320f62aa1c06f00d601a486b8f5b031a4512aa0c8cf117e12bc463553f8d220acca27d44f075d54f6036806b07220f52a9dc06b00d243647af818d228d53be06e80cb29dd54e6036806b08320f3a95bd537256e4a9aa9bc13f0b69101e1028406a5bf4b7c0bb5535866a222a003c007058954ce1cc83f8aa6309dca97c343058954b625b80c5058920be2bd9399105d54ae02680fd0105121e29b850709da121c402881aaa53156c25f53d78e624f5aa93c6ff0e512076276869d10062072a92c08b01123d04a91c3f31de5219603182110ee91fd607f81f101651ef623886f6833306640bf43658cba023413d888b058a21943de83650fea1a72a90c0590cb1547e11d9326954f20e43fc4a7f8aae11c427e4a1d849a18d2500ca1d14fe280409f8aa694ff04dc0a28a4a943b287453f813916795476035806904ca06e2a8dc8b11186051445b5519aa32236c09f88e4aa3304e409b8918aa2f512c43e55158d46544e37e8726aa2320fc3f283a487bf0f7c96354c78dfe1064a63550f88fe191aa86d4d30fc20e92a85c21929015426240944a90c307e40fb8053016d143e323850f104e2182a83c69301620caaa82c48d092a00d2a81d2bd0b714dce00d9372aa03015c05d5207a40e3d942659210a8a31924431d45110c553fe3ee83a4a5634ac41d054fd811e024c34882b306594f7e9ef8078a9f7179c30a54f9827216d2a7bc4010e5153d609585b4a9e7025404885e0a9e353c47dc85071f6553c6284850b21d553be36585a8a9db1b4c2d454eb851e0e92a74c26508ad539e2f386970e5953962428646a9c720f42d954e18d121c4aa6fc4850b655376302872ca9b704fc96548dd8d162372a6cc7390b51535e0a292cba5960e8aa6ac8870e09534e4268648a98b023c04983832989534609b83a29173023c04888b8a99f150c48dc6a110061dd2473c28f24c5237604a808f0b2a14ba462c095012217dc2f048b984be07e2459c8b311ba22e40a288c491bb04e409b891a916722cc46e813f11cd53362da94cb874653263f2883ea98f1cd439554c58d1a0caaa61c84d0c8d53061df87050eaa221aa5fc6fb0e2552f62d4852ea97700e403b932b10cd52e6047809104b207e2360c35b0d810a0e386839b0dee0a0c1fe54b781160ccc3ba54b580ca09dc39f54b3811a150442b54b18682084c3b854af81da03dc74c54ad84ee0a4aa55c157076952a602994a782020c5c05b54a58216528e10c80e4a9431474389549f8216527610d80e4a937480c2679218a933) (q (ReplayFast.packedGroup 6 0x20747fa898ea1fb037406586d30a3216927fac4cb099e11d426380dd019601bc0358ff50c3618a4313920f21ee456c73b81ad031a230c38993ab0902169434788cc9feb01bc0358023002e55a492490f3035a187c0b0815d22ae0eb40ed80f1031a080c8af9184931f1a8c65f881d098e01bc01380171fea186c30e898f035a43f424f95710df21c4a14cc027002e131c24f864501e201bc036806b0046133486b9199040644148b9803d04ee4cf43ac875d0e961e9c14c8241073e4e7a4c7c6a3103a32fc7fa861d0c36131c0378027002e263c90290fda3fe48024c7ccbf0d4620747fa861b0c3e187487e898f01e2131c037806b0046005c0b0815d0df60eb40ed87132ae2463426690e7229a45f28c6c0f100d643ac8bf914d8406457a87ec4c700de009c00b914d2312127c24d81ad21f946268a384cd228945368a684cd229d3fd6263806f004e005c7fa9189099a46348df91e5240b127c87e849aa3cb06b40d5914aa37f48e43149152a31b18ac3139062a31301bc01380172466483c8ad849f093606b431590fd8d1e570a7fac98f00de01ac011801701e23fd490790f7035a080c0b0815d075a076c8af91889feb263c26384cd21fa189c7fa518385d247927fac0dd01b6032c0118017004a46347349205035a05849d58713075a1694293869323063fd445a830105d20c2c18491bea31b009c00b849f285a126a87ec0f100d6008c00b9239243643f40d68203220a05748c681db22bf4ed499e498f898e01bc0358027002e263c24f849b0df21a3c389862b0c4e1874831818d21ee133487e5063a2be13348ad498f80de01ac4c784cd2466439c30f95aa931f263c91c90eb0c3e06348a7498f8c3618a4877818d22a51c6e900861b24091a8eacb871b103a274426380dd01b201bc03695cf099a263c83189c90e0a21f4441885b0ea256bcaae860b0dfa19d434b86a30d7a273aaaec67b2ab9573e0348ceca0c712bc4d349c788ea56d24c7c4cb099a131c06e80cb00da48dc8d4923d20c616a238dc81d098e0374065806f00d21c6c4c795971f0648c42678481248e57444e3471b903a32fc38d95cea0fb0364065806f035209ac13881db03ea10bc97d8ffa8e3741f445284c701ba036c037806b00d2009c00b849f0d1e565c7e58f83241a492c87a82e5230e1a0433c82e9139e47ac2b383350d76222492691590d6a1c6c0d495c2aba31a042d455cf903a274483bc47509a2408640a88830e093f2e037806d236132fe40e8cbf204227447e589a6a04332fc037902120e641d4aba8d3520ee131caa6c61d210755c43895081aaea41f626395cca04301bc65f90772042186c83a506fa7561692810c81d098e037406585a90cf627244e8870510f6210496489a6997f32fc26584cd103a131c837907d2042420283ed0552aa1418e32e867b1391408626680d9019601b4035900f20b640ec83f907d119606348108271087a0f8483183b9128141f681783ed05d2420c827506f898e32fc26584cd20de34ec03580690c36188c8369011204606e40c69541004e005c33c849ea0df01ac8429081202641bc31490252a9a03c4ae685050a2e41f429f845f09da206c882875b267a40c2ae6c027002e126aae4c06900da3ad419a95c785d23adaadad4330b6d56be23a864f0c8e271a40ec4c700d2183440e95af0b923b12820c06b00d23ac410180dd019616a40368eb500de3afc02f86dd29de3adc764904101ee151c32e95b50976003400892eeab6b203440592870ee200240ba55af8c1a2074263806f00d256bc7ad959b1f0556beae395af0aea2074ada84c701ba032c03495c90b52572aae4c0692b92572e1728f1cab9353b436c95c2ab8f56bc40e84c700d217447b055af8aea207426380dd019601b403495c71ebe3c942d494ef2b5e3d92ae3c1ad2b6a207403482e51e3d570638588d6ab6b131c06e80cb103a56d42d486dd2b82566c143806d00d20bbaae2c30b0f65570e0118017297e0582ae0c0dd0196131c40e95b50b5253bc2ba806d00d23e5c79895af8cba19ecad755bf91ee08dc4b055b58aea33a2aa3c2e91ea133a60348ce8903b131c40e95472b3615d495095b4ab7b09dc01e80f1031a01d43ac83a30e96191c14c55bb86824d52adcc2e923e156de16283b724a956d6aa3881d0aea131c06e80cb00da56d4aae85a9236a0b948c5803d04ee0ba48f880f3066a56dc46b807527aa0fb41f2875724aa4b9c16255b780da46d419a806b21f603640658187031a4574135827103b607d421792f91ff956d6ada867b13d212bc4d7523da46e53bc91e55b58aea131c06e80cb00de491c739954eab6750ac13855b1a8565662ad7d2a113d1551eaa3806f1a6d55f628d8fa2aa8f15d4abe502f85ca40ba841c06d20760cd4079827700d6403c06c95992042551c1018869267a4d541db875720c64b9c9ba82c50cba420aaccc0d901965662abec4c709964154a67d5510b9241fa82ac027002e1be424f8d32a06b00e4974481d8aea131c06e80cb00de01b4a67905b20ae40d42d485a309961ae428290550a2e53bc82c90610a7e117c1a1865d1039533ea67957d03564e02abec575098e0374065806f00da46749069219099616a42d194ef24061ae4282921f0a2e151c1a1865d242a117c40e54cf898e01aca6781870ba655b686d818d2291) (ReplayFast.packedGroup 6 0x16f410884c70996471c06e80cb00be4eac2d2850527fa4fcc079954500e20634172915123021db49248ff2a5c301b403590c3235216f49fe522980de01b48d8806f00d643d4674806f23d612b410895cf2ada131c06e80db019601bc02f8025066a48a40c68e7322b249acaec923127561db487e85a527d63fec920854106024fdc8e6c307239948a619a95cf01e612b41088cbf2ada179c9709355076e131c03790751ce648a4ade86330e2606a421e88bd0da6037406585a50d26575c46a55bd81b6036439d8733085955b626380dd019601bc2d4955d1ce64eaaaaec4c701ba032c2d484cb238e4eaaaa2c54500be08442de88a1000703cc19a885725de1d5c0018074997f12b426380dd019632fc2d494ef00de01b4035920d21b6467490f85bd0cba19ec4d54cbfab9e01bc65f84aca7fb3d14aec924d8e261ccc4d8520580de481483a84cd20fd48160348ec499d312b403482e91ec227f426380dd019601bc36e85a9197f48344fe84c700d601a426591c721b6480c2de95d924d606fcab688c693fb01bc902920d131f133490c481d9ce2133c72e46a380d601a47858f8f1dc2183c2de89a6895b1a8c4c784ad103a133465f89fd05d248624fec4c70996471c4fe8ce9237f0ba49014cbf895a207465f86a3131e46fa91ac27b111548ae147950ca37f131c26591c713fa46fc91551c79e8a399a8dfc4cb098e037406d80cb00da01ac02f80250e26576491d90ed23524fcc31193ab21fa03cc19a91510b4a48d410185050d26149c29f83011fe646fc8e3522b89961334263806d00d6017c0138017236a3a1491b921921f647c431b871305ca03cc0d486532316127401e85050d2614a47fe830b2aba492240eccbf0d46263c25689fd103a3f2c03784c700d6017c0138017241a43d49238e73099e03d491882e50c6e461c0d4803d0e26194c174849d23d61414a5086930a520cd49208ffb0a6e551240ec4ad131e01ac03790f50d4648ac3119159031a03c4906881d2b7a48c401f807500d601bc87a862322b2080c0c680f100da46c406e80db01b2032c02f80270eae1d743d38241048a076c21782e923d60cd44348431076e48a421693750bee4fb4926911b27fa077c9208ffb0a3613eaadec98f00d601bc87a86a3095a48ac311915900da46c4906856108ea0b9426891871026216c3ee95bcabb3037406585232b1216928dfc039237d575e1b188b4abab27ec1b18960aba703cc037806d22ca3f6c01e94838616520c433522b80de492a4fec06f13fa4584906806f05d247aa8b0c4cd21fe1884adc9218a1ff487417491f493fb1cdc26380dd019601b4035805f01e627f426684cb245656ac90e923b24a643fc172862d0b4a463c8b085050a4a00f410192491ffd56ae399873b01b6036403586250c42457487d8869076e0ee4216922ca45746e431091b493fb01bc9068fcb13fa01bc17291869eab083c9aa49fd9eaa1ccc03789fd24560cd445788889eab01bc03590f493fb1ccc39d89fd2b563d544b155ab80de48ae925862522b13d56399873b01b60364037806b08623d5421683b710d243d27aad2270c4248aa4fec7330e6e159c4fe44ad931e1a8c65f806f00d23d542568f82aa8b0c2caae87b2895b4814034955f098e01b4035805f004e005c6758ee11e623e3c26485391ef20b9478f82772a8a18dc0d487130ca60ba424e8f530a0a14a434980fb066a3ab4021830b095a557645a816b1205551603680691e6209dc0358ee101b6036402f873b0e6618941748f0b1ea6080c07c833525b23dbc21683b705864c544578770a5b30cd4101805f077210c4161889b25b148160348f609eab263c0348f61131e3d5406584c701ba48142d247d38e961f4a902d20527554e7e00b94551f0b1a343894f558d46263caaf8623098e01ac0348f8505ca48147708f0b1e3e3de4101804b05d23d4c07b8f5524d1492619a8277061612b63d9809f095a1d9c91cd31505893d5603680691e620cd40378f830a0a036c02f802521fa1a4c2938f8906023ab429f8f54a40b01a46754f559eaa1eca790c06d00d20cd41998f209f0b131c7a285230d46263c934955e9eab0c1c1858f109e8b009c00b86f9093d33a606e80cb27561c4c29185a4931f1a8c65f84c700d2263c674861b0c52189c7b18f0d00d23d141748f549e8b01ac0348ee3040603dc0348cef01ba032c83781ad00d233bc8f28f7b0e261414034806d1e660cd40378f8501b6017c01290fd0d26149c7c583011d5e14fc7a28045237f0c1c3d94ce9931e32fc263806919d23d8c7fac1ad0b9d33a665f86a3131e3fd426380690c3e187467484c9237e06b466a90831eb146fe0348027002e48e48df92051eb148e60368069004e005c9028f28a3cb55c4ae151bfa37e570c0008539019601ac03480172ae23b64781820301f245f479d8f7d2b3e1a3c3488655016e3c640218ea49efb0cec0348f7ca37f01ac03495c32ae23b64781820301f2463629c806900be45f479d808b0676215c3b1918d2b3e3df636295850daa3df47ba83651e95463606e80cb00d2009c00b868f0d22195405b84fd1e323a947ba83090a12027a8bec0db00d2009418086910d1a0c7cacf80871d4945ce01180170df60582674c98f19d1457e0e9953292f725fc4bd847f1321453637f95449feb56944c7c6a3197e)))) (q (q (ReplayFast.packedGroup 6 0x1b7403a92112ad61d5c2a48343114a215a749c20701e2037406585a300de01ac02f959b201a06347e594ef20f2152403a87572966215c83880872af9368e17a8d63099e01c40048631095a179c263806f00d6482c83990f3103a06b410882e923d2368c2e84e65877221a26d1c33501e601ac03790f301b603649f091570c6a0634434873b0e664d541db842d244d33a60c68865a76a01d217acd63099e01c431884ad098e01bc4328ce905ea09ec13b8da305ca46126d1c0dd01b6032c03780250da616941728693060245a2674c06f00d6403483990fd1c663f2c838901f011a15041728ce890cb358c01f84cf00e2002431884ad098e037406d80cb00de01ac02f80252ad2435c36990fd1c6608442d292092a864514349808d0a8203c418091c106764ba2236c75700e90bd631881ad1ac600fc03884ad098e037406d80cb00de01ac01282e505d20bd423686d321fa169428286930d1e149c18086871152196c43290cf227646ec8f3821101e20cec2a0888a90cb01bc03580f3066a0b143da92e725b61d943ab807510ca42cc72f8fb490cb21940c6854122a911b638785e70c6a174217acd63099e01c431884c700de38cc8c291e91ac6133c035807100de131c3188e3321e600fc25685e701ba009c079833505ea368c32d82c50f6a4b6c3b288a910ca150423684fd0a0a14847fc8e5f8616027a719c62929d90bd606d80d9019601bc00b80250da61a2c34682f49b47037406d80d9019601bc00b80250d0e1a3c34885a505eb0c0405b91cb05ea3fe26b1c00900e201bc72f4071801218c4037806b099613346b18e3300e255a47cd90d480e3133426580091cca38cc6b184cb001218c4035862900e2402c0c6901c80e318c471986270c523a4c6b1807300e2061c2658009095a3e7431884cb001238cc3148d63031a368a7cec50500da01ac02f90bd2136081cae185271f660b9417490b124924332719cd63030e4e043184d638996002471984ad0c6200242658d6300da3e740d6903705d255148244f9d895a00242658d631d8316f44634d6380d6358a749c4cd0996002425684c701ba032c0358ec11d26231caa085bd21d619ec2d24e93898e12b43188009099613347498ec122e60374065806b1f3a41bc8754f9d8c623b0426385d1099a132c004818d1cca18a46d14f9b831a3e6631491429d83131c25686310012132c2668e93030e06b47604e9380d6402c2de8e929d8313342658009095a131c06e80cb00de01b4035956921aa465c2d295450dba4742749c54501ba032c036806b00be4154835900b206e55442d286d9042218a436e939f203a41247d0818d010e000a004c4c7004e005c004849a80230cd432e88a7111500260048631098e3fd4008457780d601a410382111d95135603680691e5e03e477c4011895a004431880090aee3b047cc85bd08ea3a4c26a881511061c2c4d74e938c62002425680110aee3b047cc85bd042215141748e931f36149469d4f9b80da017c7d38f9d1f3e145c3148fa51f3602340c680029d2715142828f9904220ba42de806d00be021c0748e930a2e18a41729003206640648158fa3031a4cf4ab392dea00703a401c808700da017c801818d000601d4813875906161d9404f500380da017c80b924920293e8e02f9019209a40ac0c6887526d64cf2749ce93209d3e66282806b201e14943148f992002081c7d182e9200d3e8e03580691d6203a401c806d200a017c92482e520053b062bb84c71e8a533a749c0e9007201b481d805f249240ba2bbc4ad002215140048631098e01ac03484cd1d6216f42bb860d0c1e49f4759457780d23a4cae4806b1d620844282805f0aee1d0407d95c68e831d042bf45778aee3e8a749c087011a3a4c28f8ec09f4701a4ae4806b1d62084402f8cbf8be21dda063c78d29a900460048631095a01bc0088cbf20e601bc263907d203e031c8404ce9911240b2063c06f00d640340348ebf031a3f2c10880f500be14140638fa30a3e41c4a598757220a4cf481640c780de01ac80680691d7e06347e582110a7603d402f808700721ecc0638ce8a0fb131c0d985cea09709dc1614fcb80da01bc81c833519d30ba48254cbf80121a8e31884c71fe900260048011898e009c00b849f2bb23d1431880110533189c389401181ba032cae8400980d218c425684c700da01ac02f82990a8a32fc82d8f5f21b2466c10885bd220a1a8c8ba953b228e00f407880750eae201c3be817710d600240089567097532fe14c8069099a335a425c7870be3212c2f842998c6212b4263806f20ae482c35191450c1e0a62351c1ab23ca18ac2e9429980d201bc7ad954305324512318c4ad0bce01b4035806919d232fc4fe92050c623f2c2a28f531f1e3b8479880fb066a16f445082e510ca3c7c96d827705860edc1dc8f6f0d4656f431746a381b2032c35181a92b413f2e03780691f0518c64fe922900de3f2c2f3806b248e47ac87a80f50a760cd410882e5230e00f4318907d22b2183c45288888c630364065806f00be18bc318873b035209a40ed81f51ff6021c185934ea45313347434cbf99d212b426380dd019601ac02f95cf197e55b491484cb238e4b849fb90d321da03ccaec82e5275649ac85b85a5214600f42828525040e49247dd53f7895a48a42638ce92b9e32fcab684cb25c2) (ReplayFast.packedGroup 6 0x1e8c1f9916523420cdc444481d85d24c2a2b2c00903b656942678ed903c601bc68989532b4a01a4004812b00d6159419082e9076a06dca8c45658aca3c140658017016a02cc34980d90046076410184cf031e03c4037851f0bb220748ef92330e2621a4307853b26aa0edc77792212b7a22922b2cf050196005c05a80b30d26080c0c780f100de131c2958f450e263c64777853b0aca14f429b856724864914920861d0d92273a78cc08b011a47241f9935524493c16037833506820cec8ed83f323753bbe101818f01e200ec02f92e89db307740ed818f01e201bc065806d00d6017c00b8fbf2212443c8469115016a080c28f911705d2023429b910d1d874c2419a92d09d7b080c6744ea783ba52126b1c20301e233a24a9cd63040601ac037820721ee3594ad28009031e01a409584c71d4e49a430d895303723e7c758c1fd11613a9e035806f1aca361e26395509ac7358c6c34e93a6564c226c3c0dd0196131c2d4806f275617247394d63ab4a00240c780f10076358c99d87a49ac71834ad28009031e03c4120895380de0024ad2895303c601ac7da811500da3f6c7f5818f01e200ec2638d632bb23fc487e82e51fee01d47e988a908ba52d43ab4d6380de344438986271ff5254e0ee81db031e01bc26380d90196008c00b80b50a4a254c0ec8d631cba3f2c9184d638196005c05a851b00de358c3738e730c3617726b1c0cb002e02d4293851b016604ac263806b00d249a47e585dd03721bd4a8c88c30766120415988cc92a701bc2638d871f96446a2bac60f0ae923fe19d947a895b078c25647a38196005c18d80b28d47022c13d87428c630104256c0eb013901c626385ce808b078c3d14009898e01bc03484ad0c6201c402280090d4623fcacd8ebe91ff131c035806924fa566c7588eb30b7a41040c385d08d47037402280cb098e00242d4807100d233549d5400980e2002403780690d463d6c7ac84c91ebd1a8e00480710d451dae03780691e063c242648f048d471a8c76145f189923cba1ebceab09923a920efcf4b09923d42022c071001218c425680db01b201bc035806900be00946b181df0ed63c3c2f88f731e0a3b6c75f81b30c5208447c083d70a763a9c02280ef0a1a0ba47a683350f660c0c18383011e7917c678784c701b201ac03485450be23af476c8f03035a084431493e11eee0f5c752808701de46348be80431e763c647be86552b3d17c603485f10c5223fc1748efc91ff17c431486271e1e131c3898777866a01a40358ecb0aee15142f3805f1f3e3a4c87e94af0cb63c1c40788748be313242a28f0f0c1a0364034805f1d863e8478481ad042216f41eb8eab05d23d442f88087066a03b43bb476b83be01c4004863100de01a47ad8f591dfe13243148f5e83bf358c3068071001218c425684c700de01a410388ff19aa3d6c7ac854509923d7c4a981df1f963a8a0efc76b01ba032c034805f010e03ac02287770d9a0d0419d85a51eae3ce4282809d03be33761f98eea92a701a40378f5b00d63b542de85450be123fe6b18071001218c425684c700de01a47878cdd1d7e01bc0348f731dde3a9c02280eb040e08a42f388ff0c4e4eac7bf871291ff01a40378ea71ee618d47c0870f0e761cdc28682e50a660ba44c38953065e3d341b188fe9ddf01a4037806b1db608a42f38fcb0c6a3e0439d853b01f20b941748f1b1e9a09dc19a92d91ed256f41db83dd05863e743da81db0f2207cca428eee9f97189c7cf87129eff037406d80cb00de01a402f80250b4a1414349851906023dfc79e854106761ecc18383091e9a0b7c78d4f9f8e1e03740658527273e169266ec631095a179c114800900e23e7c38786351ac63c3c10384c701ba036c0658069004a4eac17282e90b4a1a4c29383011b4633742de8ea11d3e3a6c18289029f3708a4034805f1f361ddca5780eb1d413e6e19a8f9a9023151411485e7102212ec32d8e929f47131c06e80cb0b4a1a244bd4f9f895a18c400480711e1e1c4c3138fa10b7a3e7a7d0c06b00d23b642648ede92f7131c4bd4f9f80e218c4787924c9d8701a4aba8ec29e1f01a401180170df632f40d6816099bb0024038806919ba12b4318800900e2358c17284c901d6021c1038da30b7a151411485e7098e037406d80cb00d200941748f0f19a63d44789862704ee4eac38985a51d261a4c32d830111163e6e19d8f369e1f03ac0438545040e183402f8335197d3a4e06e80cb0e1e1c4431a93ab0b4a1a3c3434da3898e0374065806b00d2017c6608ed91d2a132402280eb1dbe4eac2d282e505d2141476692491da5358e03880090c6212b4263806f00da01ac0348f2b1e4a3b3c79485450422132479786290c4e3be417ac06900da333406e80db0196017c01287132756169417282e90a0a1a4c2938f0f1e460c0474e804b01ee3c84ae240718c62131c06e80cb00de01b403580711ac6133c17a9199207242fc8d78de7035a17443148627225e063438993ab0b4a0b9417485050a4e574c8c842f580e218c403782f51b463a4c3138f9b1c6a1c4a7cec023002e058a7cdc62700de3e6c69a87129f3706b4ae14e939b4601c431884c71d263e6c037927d2b36407a7cdc071098e01bc71a95509d2703746d180cb098e16a435c85a31ac600fc0388631095a01bc02f822901e2081c749954329de)) (q (ReplayFast.packedGroup 6 0xec03a87570efa1d6400784cd001201b4035846d0d3a08b44fe90d9233604549f291fb0dbe219430f87b524352196004800f099a131c7a287650076009c00b849b0a0a147428f8fed013a076c139871b888a1c4a36fc009001e133403590d9022a01b48cd87570076131c909808d08be52d48829174845b11b434e8757102e003c26380dd019601b403586df2176436c31485a929de1ae436e90df045a432a36fc4c71e8a037406586df00d2003c004812b098e01ac0de95510c463b0490e469d8eae1df43ac80090076003c09584c700da01ac034805f036e2244432871b2292436c8ce879710da080c08a92150a7e117c34e486580d20024095806b036e22443ab877d0eb2003c266803b00da017c8a390d9233621b4101811502ea129c255869d8d3a1d0a38dc069001204ac03581b7098e3d143ac8765001e133401d80dd0196576414c85a31196141429288650e36179c94f95c090cb42642568fb08e3701a4004812b00d606dc44887570efa003c08a871b22961ed610885bd02e91c6e00481150eae1df43ac803b001e01b402f886b10da080c25385bd09561d0c8cf869d857a215a236c7570efa003c26684cb001201ac901920121aa045423686290e36450c2de886a88db003c265806d232e13349008757102e131c06e80cb00de01a42d494ef0d721b7490391d1045b151c32e83390d39003e26380dd019601bcad2822d001e38d43da846d23fe482c36fc6292a9d11b63da800900d601bc00790d72b4a062c116803b098e1b7c90580f508da003cad2800900d601bc86b818b022a131c01d822d0f6a1b7c90580f51db2187c90782110a7621943158e351dde474c22088a50e253bbe037806d2332017c19a8857011602248e083f3221d3b6626385c90f692196035806f21ae01b48cc805f079e47e41a083b911324bb236fc06b00de435c06e80d90196017c314876d0b4616a4a778feb0a2e1ae436e9211010e03a4904807523a60ce42a187570eb21d7c42b87650fb208441b6920f085e1b7a3dac06f241a003e007806f1ce91e5e01380170a2e126a3b6cf4500e703743b6400f898e21947a280092b4a08b4174803b00de04ac03581b31d7a0b94007818b00e643cc86790b30f6a43847778fb51db21e5c0f8811721193bbe035806f00da062c85f81b30076032c02f8087061620740ed8137270652b487b87af0a7652c240ec30b04ee0cd497c8563085e1d9c3d79315295a0b0c1cf83b707dd1e5e035806f00da42fc19a84c71e8a3af487981b30196017c00b8ed903e2207484687970f2a022410587d90ee6159c29b836b21e20c0c28f80b69db30364065801704d209ac05a85290c0d2076035806f03b607c49e1908c8f6b01ac037806d217e0b948598277066a06cc7a280d90196009c00b843d1db209a41db81db05861ed43b285631f6a207432989538a5212722b1c30b0135003ead28009045a0ba4037886505ca06cc01d812b00d6254c07a80750eae1df42b1800f219e04549f2949723b6566476c861f076e47b4460c21102e5158e03782e505d200ec095806d00d642fc8c8811500d601bc03690bf01ea06cc448805f00ea1d5c3be8eef23420cdc10788570ac614dc46095d30a3e46b2777c06b00de01b485f81b3087a3b64acc83b70c3e05cc10891b2801f03d446b822902560cd498487570ebe1df497387d905ca003c1db87051106221c42f87ff1db23bbc13b82c51e0a197c21a94709e0b4b9c19a8277058a224402f865f28e214f420288569ddf01bc03590b322f204549f24ed9887a510c1f7400f80de01ac45d93d505860f84859800f117a4f949934953845a21940d9907711ad240619a80f31ea9219611695a500de002448088650366254c0c588d0939f0d8c21d495380de01acabc90f292030ba403784c701ba036c0658025139e3af49fa89531f3e1b4c2d2868f0d260c0476c8907120212049184ed980de47347fd4d8784ca097c1f3951892a7361c03789cf0c0e254a6c3c06f139e361a75ec0dd019638cc31495b10b51273e26393c71ce5254e03784c712a639cc4e74da7841a072a4e7c0dd019649ac2d486d90e25254e3149598914b036c0658027002e56241c786930d221272432d231099e491a40ed3e12b310c8610795ba845b08b40378da6845b0024ad2803b098e01bc036806b01e2063c4a9822d064220740618203217e43cc86784cf0aea4c2487387590eba1d843a587a71066091c035806f00da42fc0138017220a126c24f90b30a0a191413b857f06c60a5a40ed5a5001203c401d84c700de01ac40e90f319d218342e49246903b5694004818f01e200ec2ba8864864308b4ad280f1001200ec037806b064215d41748ebd21ad15d630685748acb080c996432192a601bc174920a845b254cad28009031e03c4065806f00da01ac00b81db03c6077411691af21e63fe488c820301660c0c2b28321062e46148e5933d04ee0cec9a8456580d601bc879806d235e47a4782930926aa1d5c91387bf07e651ec8e5422d8012078c0ed95a5031e03c403780cb00da01ac02f8017099e3b642b290d7217e3ed487380b50166147c18182e921e2433c782808d0a6e4c243ab875f10ae1f6411683688acb076c00495a5099e3b640f1806f019601b400b856523323f6c8d280b501660ba428f8529232246b40468537103a) (q (ReplayFast.packedGroup 6 0x43fc043845f26121d5ca5a82e5231d1a8600786a10db616f44d746db801e1a844e880730012062c2668115045a04ac036806b00d2235c0dc82290c2e21643ff955d236a0fb44b082e923e24c243ab877d27ca10d2350c0dd0196131c36d85a90d720024039818b001e1334265806d0dba1b7c9f991a9247a4c2419a85470cba1d5c40b86a08dbf131c06e80cb0db656442d446db801e01cc26684cb246e131c01380170db612bc2de8705110a215424f86110cf2272236dc00900e6062c00784cd025601ac03489a7118e1c2c0dc8885045218b642a861880e70024007812b00d601a4316807303721b6c25588c68db718b40348009025601ac03981b911223c2c0368f31045a003c26386db076e0ee47b786df00d20024095806b03723c2c7c78575119656f431b46df840601b40348f31022a0374065805f05d23d4c19a80f70ee64bbc3d385bd2abe1b7c2d494ef0d72246a36fc0db01b2032c034860d048a090421781db03ba10b49f68ef48db722441018069022a017c43292ed01ee1db2192c2e9045901ce03480731f1e003c36d84c709920c947bc46db845a003c03988650012045431680691f1e14e436d80dd01b2032c02f826f03b61b7c42588a50ee64bbc3ca85bd2abe521493b81d31de9229603480731f1e22940b895a7134d2296116800f00e601a47c78009022a18b429c86db01b2032c13895a707ca2502432c06d00d23cc419a876c909701a407d876d85d23d4a36fc08701123ab40f88ef48db701b40348f3100be111c21e8f531ede0cd407d83b9041e4bb444883e3113101ce316806919d6003c00484c701ba032c36d85a900e61ce4aab407380d2003c06c80cb001218b436d826f098e03742d180731d5a076c28285a929da15841148ceb0dbe3e54ad6860a8dbf00240208115001e16f43da89a712ae1dfc3b2809d01da10ec30c88550ff901ce0348ceb098e01ca36dc11500d218343118f950d9b08442a285bd10961ed2316c06919d608b40078009098e0364065818703123c2c3668f7909923e3c36d82710c5a188c7ca85bd131611f4240897d271626a236dc44b1b0e555a366c06900120624785818719d608b406c80cb0d9a09c42258713098e55c2366c4c700d200240c48f0b064b55c4007806919d61c4c39986251f2a16f44d8422d801201a411683250d9a062c7b046cd864a1a7603590da864b0024095822d2ab2061c034800f098e01ac1928ed51ab2133436d9554864b0024095822d2ab2061c00784c700d2062c34e83250b7a3d8c30f85d08d3b01a466a8009025608b4aac8187001e131cabb84c90db63d7a192c069045a00240c58cd502565564263806d0d9a0c94ac3862b0e262294177432580da01a4116800903163c9426381870256556466a86db1ebe1b3478a8277064a009c00b876d0dbe1274329869c8edb08b4004812b2ab21b3412f812b076a23a409b891c8dbf08b4004818b0a0a560c08a812b2ab2061c00780d9019601a402f826b03b61a74294851d1d463d74077809d08be4d3234ec22d001201a40c58cd50d391b6e06e80d9019638cc31495b30b511b3626391048d3b50ac0368069045a00240c58f2519aa04acaac806b0e26111434e432580da01a4116800903163c9466a812b2ab2061c26380d9019601ac0208049008e3a8c7ac8f1508da0c943898f5f0c5609c422287390d3b0f3c7ab83b9129508b6007800900d601a41168ed5022a1a747af85390eda08442de89d31e8e1b7c66e850513fa01a411684c7001201ac76a81150d3a3d7c007853909923d643b682110b7a274c7a388650efe1d9436d806d1e4a335406d80cb00be55c48828f1504ee1d0c22f8f5d0a3e4f6c75180ef013e4bbc18186cd071d3376034822d098e1a747af800f099257347ac49fd845a01a4007869d1ebe13247ac84c72b061414ae649d380d201ac76a806d1e4a0cd407d95808edb1b6c1168069001e1a747af84c91eb227f40368f2500de01ac7b1861f2b261db44a083cf13a61c943918f6507aa1974379867513911db64e880691ec601ac76a806d1e4a01bc1dc876d1ead219636d822d00d2003c34e8f5f09923d644fe800900d63b5408a806d1e4a01bc9f28f570f6a3d8c30f959313a21db64e987250e463d9432e89c90cea4984ad746db845a01a434e8f5f001e14e4004806b1daa04540368f250256036c06c80cb00be06dc77f8891040603e42ba88cb0db61e049f2886d02ea3d5c1db84a70b7a3d8c3b687730f4e0914120842f03b6077421693ed1dd51db6448806900d63b5408a806d1e4a017c19a82bd1e8e1d1436fc04705c23c5236dc06900d63b54101806d1e4a017c3d2877104820d0419d81dd1eae337479c469d80d208b466a84c701ba032c34e954e8dab206427641738082021c08a8203095a03ac3b387630f021d1442b82bd02e51a7634e822d00d218a47b0469d80d201ac1168ed5001e002409581b7118e3d842de861b1ec511b6aec80dd019614942d1943b0b4908b611680f101e603a400784cd0996131c23691d523a23f843b6913688db08b407880e9001e132c26380dd019611b436e85a50b521a742928f9924051a767e386291fdd11b600784cd1c7611b436a86db0e2511b626389fd00de003c2669569045a03a47f680f1231238ec06d80cb2b9a14a49ed838f01624f84139422d8012) (ReplayFast.packedGroup 6 0xbd422f853f00d2017c0b98f9b1d5e16f440846db80da01a402f8f291e0605cc75245f1898e0374065906e8a4f01a438886f919b614c44bd44078a7e0454263806d00d2565c30d8fcb19de331c6668cd307af08442de80f7066a4bba179c2f3011a131c06e80cb00d20f5c28d852719c61c4c7e586d90b510f5e26380dd019601a42d1889d1f96227c23e8cda85e7023404384c701ba032c0348cb91d524eac87e82990b51077e00780c10be201a419281df066a01cc11681b30ed603dc10181870012045402f82f30d72101c7bb845b00921b6c3a086a1095608fc351874303b6078c7a0827707ae1e8c78e474180d2022c044889b1e823bcc39c83f308a91b6e2f8833501ee01a42188f6d2a4a01a47bb804908b6080c2f8811500be12ac3a182772b9512ae3bf84ab0edd101e00780c10be201a419281df066a01cc11681b30ed603dc101818700120454065805f002e132429c8575080e10c47b388a50482076c0ee8eed07e63cec04581e30e820f5c28280b4880f0cd407b820300d2017c12287a50d421e04045808927ca3cec77683f31ecd0bce00780c10be201a419281df066a01cc11681b30ed603dc10181870012045402f82f3080e15d412286a107da226a203c5f1066a06cc3b580f7030e045436d93e507721e143f984068db701a47bb804908b606cc3b585f1030e3db41f68203022a01a402f889b0d42091411f860d10ca1b6c7a086a30edd0bce03480c1064a003c0ef8073045a06cc3b580dd01b610c417985470a7215147c98f6d1f221c9435942f380d20304192800f03be01cc11681b30ed610c43da83d70be20cd407b8203030e0024065805f002e212c26485751ece229412081db03ba02cc776830307e63cec13d82f3266652da452c203022a01a402f86a10116022479d83f31dd9212e0d9876b086217c419a80f70406061c08a84c700d2017c7bb8f6d08b6012442586a10ede1a8c7a08865048221ae30685c890cb01a40ee9522909701a4a9247b5801e03042f88069064a077c19a8073045a06cc3b580f70406061c004811500be021c02081e30d42090411f860d0aea10c47bb8f6d08b61b6c42b81730ef211f40a546db80d2037406c85470a8a3e4c9c78f908d431e943d0878110ae12ae25581748be301b403485f11e51078606d80cb07da0e3a060c073045a06cc0c3800f0012131c26586a10db6030423681e105d244e20f0c06d08da44b46d0811501ba032c98487570efa1ed48a9861b2a9d030636d800f0996002401d8073045a06cc0c384c700da03048968fc305ca5734074911d0a0a0ba4a419128818308b417486db0d4201cc11681b3001e002442580c101d203cc7e240c1898e573428b85050366061c08a80dd0196030498487570efa1ed40f088651fa21ae430d85a883c34c243ac87650076078404f40c18076045402f8fc501820b9489048658076045498483350eae1d7c3ec836b03c23f34172808d08be52d47e041e1822a4c243ab877d27ca1d643b2803b00be030404e830703c20b94891911f07e6440a425c6db001e132c004803b00e608b40d98187022a017c7e480e901820b9489246db8d42003c2658009030e01cc11684c700be212c36d9597040603c401d8187022a009c00b860d0c362294435849b0a0a011443287b505d23fa2435c203022a21ac3c087a50482078c1748fe2914b03c4236930110d71ed48c1446d9e8a11b2425c0f10d42003c26580090076061c0398115098e01b42e4861b109621943da8df308da46aa432c0f12601212e039861b0c1a080c0048115001e01b44258fd92356078c97187b4909718341018009098e01b40138017093614140228d028d43003c0048073045a1a84acb46db840603c408a9309066a1d5c3ad877d25ce21ac25784ab27fd0306043827701824cf4253947c818309dc04380e9267a1d5c3be92e7296a05d425480c105891a8630684c7099613340d981870d420ba436d4817931612bc4ca476d923a12bc49246db8076032c0368027002e44f48f0919301e2080c24f91050c8a45b499e827719d21d640ed81e30e963f9497f82968d43061c0d982e501e600ec03a875725ce1df408a84c700da1b6c7a286a08db7133426591a7229e45fc19a86da8d430454079803b00ea1d5c3be87b5099a131c03695710d421b7c8db46a18f6a13349f286a10dbf187438946db90d609dc25782c48d9b16c437b46a180de18d4831922f10d20edcade407380120454116800f025601b403984cd03161a8436691b50db6547417491f101e64c2419a87570efa4b9c172918b27aa09dc1db82c50f6a495492946db8d42003c03984cd0d9a01b48da8009031608b476092530db618dcadc806d236a062c08a80f326120cd43ab877d25ce0b949f2918b245a4f5413b843d2b6d1b6e00784cd2b564582366c00900e6062c095806b00d21b340dc88c7001201cc0c5800f00d204ac03586cd03722244265806d00be12ac36d91a9237e45449f980f104063b0a36dc00f0d42002408a8073031601a4095806b0d9a06e476086db098e132c8e395d924d11b6e263800f0996471c91d879708da1b6a366c6cd0d42188c00480730316003c265806d235248ec8df954527e51b3600486a10c461834263800f00e6132c8e3818b022a1e5c23686cd0db7003c004803b045a01b48dc8fff24a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c7e595d9213643bc7d980f1031e081c369935f008901ce0358f451ac101c6008806b00d20054116800f19820a64314861b00d601a477185771d9601b47678cc1098e57647cf8da2802301ac0348015045a003c00484c700da009c00b814102863b7c767853900e60ba476980fb002201c43298edd093a0234294869305ca3a54766830b04ee0772008c06b002a01a40a18edf098e08b400781411e8a0ba4769806d1d9e0b94766827700221c4a0eec90f116a0774481401181f614e4034806b00da3b3c31587370e66187477185770022196c4579534802301a4035806d1d9e037406d86b500223b920eec4af2a6a1c1443d888510821e2c0ca82070b8101ce263860d00d601a4013801703663b2c24f849b220a19142828ecd00e60ba4769407380d201ac0368ecf04ee011c0c38539066a077c973807303b9077e034806b00da3b3c13b804701f2032c00b87630f421eac41584ad052e15fc74a830306c602cc0ed824683bb017c97382c50cb612bc40b88a10e7e0fac09a876c82e714fcaca4143802a01ac00784cd1ad505060358fa10996133487540c183e202d205fc837109e186205ec62d11090276225959880e712a4162407181ba009c28e84fc802b01cc0388009001e01cc11680c103be02f404e8015012e15842638027002e126cab8852e802b003c004822d00e6030405e81df013a14e42b081b300da01a400a84d51df23cb474e8575011a02fc1748f22817f01a403681b31df2080c0c38115017e05d49778781066e3c843d28f27048207741f98ee8817f131c034806d03663be47a2818701ba03642de8f33017e0cdc19c8f271e6a1c94aa6860a817f080c2638f45022a036c06c80cb00da01a402f80170d424bb41228241076e10bc21881db1e4e02d4216852927390056004800f045a01cc06080bd03be02740d982f3098e02f4013801700e605cc24d85050012003c11680c103be0274ab885391e8a061c08a80690be2129c2de8015017e023436f8f8a817f03e41018539022a01a402f84ab103213b46724015801e002408a8073030e08b406080bd03be027429c8173098e009c00b849b0be2129c07c82030c1a11d402f80bf066a0d0c35187870f5221b412082bd002a050c0a083eb12311a8e00780f90a0a183429c88330afe18c44d086bf288e21ba318d48d0e0917c607c82030c1a017c45089af02ea1e0497892ef0f4a0cd412285278e9e1c2a179c4c7004e005c24d85050a720454034805f1e0e023422f91051dee011c13b8015103e13b20b9d59700e502760d98187098e01b4034805f004e005c179809d1e5e3c240b985050935027617984c70366061cae6850505d201040368069013a3be479684ad0a7e117c1ebc763064b2004276409d812e131c034805f02e63bf478394af066a14fc22f809d04223c3417ac61b0b91027602f81730082025c043811500d24bb425583b90eca1a8c780809d1df60fcc74b41738082021c08a820301d605cc25642f38366061c08a84c700da01a402f82f308da57347548e991d3a1414046853f08be080c1748ea101ee0cd436a84aa85e706cc0348f092a8e131c10180691f0e14fc046806d1e5e3d140c3811500be03dc19a92ed076e0ee47b685c92b7a420a0efc0bd098e009c00b849b064a077a0b9c7670eca1e042558175018a129c0b941df817a131c0078027002e077c24f88a1095e19e445341df817a147c28284c700e61e5c060822d0366003c004812b01b201a401181df1e123bf474c853901f60bcc10882091e1a3b9c2ec81fd03b10bce020806900da3be419a805f0f660c2c36d41df817a147c28284c700e61e5c060822d0366061c0048115001e0364036806900be008c10181df1d563a74750853901f215d419a84070d4216f41208eaf03b63a5c2ec81d883bf080c060818700120454007806d00d2017c02081e301d618c402287650aea12ac79783351ea102f60608073045a0024007832503be0bd4acb818703660bcc29381150c1a186c2f8845b009202f44bd86f91f460a6205ec20300d2141428d83d7017a15140228eae87af01b4034805f07ae3c8c0b98ea087af080c08a806d00d203dc0228e9d07ae3aba2f8c20300da01a47948f4b1ef60cd407b85bd0a8a4bba293c4c700d2331c87e80dd01960a64aa742f5801e01cc06081df05e60c9411681b3030e002408a806d00d2017c17a85270a7e117c2f88f291e063d2c7b38335040603dcac545f1822a01b4034805f009217c477c8f0127ca1dfc3a182770db70b9477b45f180920454036806900be17c47a48f2327ca1dfc3a1827705ca3c4a2f8c20300920454263806d00d2017c07b85f11e4e10c419b86a110d609122f8c0f704060454034805f066a1dc49768745077209dc1728f168a4f131c036806900be3c1c7968f4f1ed6080c07b833508620ee4350824525da18342a394ef1f190bd600780730182077c1798325045a06cc0c38009022a01b4034805f05ea3c1c7968f751e9e080c22d804901ee0cd425587910d463cfc1f98ea71de1101e10180f725dd0bd6007822d00e603040ef82f3064a06cc0c38009098e0374065840705ea168ca76853085eb0bcc0d9818700d2186c31382f50406084478642f58a4e1c4c22f853f098e036c0368069004a17c428293eb06021b6c17a8ef91dfa1ddc78642f58a7e) (ReplayFast.packedGroup 6 0x14cc27a84f7012a274c32882fd07e6075c2998475038613dc04a849311a600d4224895d1252274447844498cfa1cd4035806919d211242269559036e2342674c06d00d60cbc17283cf0e05269e24b8035114b00244b3486b812a124c43546518e1a0fd42ed86f705fa075c29984f509ee02544d389fd092e19444698035065e032c67488a50b923376035806903723372674c069089211342e481c119bb546443249fd812a274e24f801700ba21d443649d1828a540c4e4c23703cd269e38683f50bb61bdc17e853309ee124433e864292a7051411b861928b6079a4a5c081037125060a282371a45246e396872b0dfa12aa469c11d02c5232e0a288a7a99616ea452c21504dd227642584f509ee02540eb83f305fa1c4c371872b13ee21b401a8881111b043c154832e910314cc43cc05d10eb0df4197484b89ea13dc04a80af0152212c4e5886d85f60754072484b909621b2437c351263d21b604a81d705fa21ae4cc803490cb408c83f860f2109212e42581d702c62194433c09505f60754072886704de25744788145046e3492433c73513ed21961f987130dc61cac04a82fb03aa27dc072485d86a21aca429c00912e1212e0eb809512520bf401a482f81ea20ba1b2c33306c920ae1128184890f03b4446445d88ba121a287c47f0a1d209e07d9470903f0194a5844b981ea12e20bcc21102f1010e0218e5e902f00f4a56481181de4ec23e7c34929491f3608c93348f7703bc9e747b581f222023d5c0f710f11ea60338874813b18ac04e44ad808212b20ccc217033119ce1aa86728f47089c9ba47a180c621b23cfc0e910cd17c639a85f08f3b0e4c1fb43df82aa0f7a3cbc7312a291e1e290831f0f0b07a43b680b6897f19ec34284be8eef13fc27e846f28451db600e801f0ed70c0407184fc8ec71c3c393872d0dda0fcc2ef40078cba001a3a0c1d30bc11b060e986a18bbe1bd41fe41e9819e0344180803309f907960f2892b0d420234043808b13de07a434489d9051e0c443e688270a2612144cd46af8aba0d4407244d78ab2135a30ad2b3074507a64f7868d1215079649581e50d5e2094414879f137e1d0447981e910a6179c35085050112021c2b7861504521b040e98cfb10c2040c6c547418112021c0f5c1eb028a266a36dc56f0c211abe4df86af0d411b060448087011626fc0e98d7f063e33ea357d41303d327342fb89f883cb24ac0f286c10d4223cc4af81e9139a504c3ce940683d31a843878089011a021c357862f0c66158411485110f3a07a2360c6a10a0a1c3c4df81d30bbe178437685ad09fa155c39389f883cb24ac35c86a10e1e023404381e5139a15bca098829104e1e7c3e788770db627e420a86c10e5a1cac37786fd252a0fdc0f884ab1a291b6e36d87408e9f1bbc1fb46c1882a1c3c39684550d2e1b023a0c70f0112021c04588f313f2242c0f4841528160c3a36fc35b08a91b6e3878089010e23cc4fc81e9082a08a41bd845483cb24ac350870f0d5e18bc31985610452097c132892b11e64c8c0f246af8d42266c35789730b8e27cca6d88d28d5f0234043856d08fa1abc28846ad8d5a242a357c823107216ca356c69113b11a8e12f86348d431a8434789828d432764350890b0d26260a350c08b010e0a3c18892b10f9118b61cc83d08c4f208c42e86468be31064a93457f8d8615dea45870a8aeb03cc0034563831e00ec9f3452987260fe228ec18327760702276c1030171135618287688957155c1a886b0800f4fe400344a98e661caa253c05902c5127680d8f60845b00e411641778f0605da236c27706820b0a223c0fd27e10c9637b846705e7190401a42bd8e721b8213fc6692a51091e13f92a2845b03a49e5807483bf048498b41dd8e6e3e120a0c223085901ce35680e30d5d01c612b873508a5011602b80b2802b0374065806f00d2009c00b86830d0a12842d384e88023545c383400f8cba54ba004c0dd019601b403584c70012003c11680150022011401d84cb099a430c87690fb08da0ba47dd90d301d201c42d194ef0a0a440432e82e5216e397c3dd953080e3004400a800f0012131c0358045099643b403484cd21f611b47dd812b00e206e485181e3031e3ac2038c4c7008a01ac26690fb099643b4aec8d6d24d5011603580691dc100460358069002a08b400784c701b2032c0368027002e0044022807119823b3c76581b31d7a0274acc826b028210bc22381db1da60b94766871325f6194c4a98e9480e301ac26380dd0196009c00b84cb099a01cc03885a30282428424e809d2b5101c626384cb00e60374065954f098e132c266807100e601ac0a090a10a5202743894071898e132c03980dd0196553c266806b01b2032c03690c121423ee40d982e52b3209ac17490b5085e076c97d90d0808b00440358015045a003c00484c700da01c401d84cb099a063c03980450a0a0774aa890c11f720ba42568e9321a1077602284c7099601cc06e80cb2a9e14140c784cd00d601b40a090c10a3e0ba487c90d10a7e117c9848143864a1d5a022c4c7031e03c4266803b00d60374065806d004e005c2d1814121821274322865705d242d48688277267a1d643b2874b008a0a5c9cd8fb880e301a400a806b198501160f18562802300540078009098e004403884cb00e600ec30d86270c52183403580dd0196)) (q (ReplayFast.packedGroup 6 0x3e1e76687768c4f3af431394d7028a32447c38c288ed7121404c876a8c4f13ac289cb3315a62d5424280990c4e144a7abcc511eae1b047c88aca9f270a3c1d047bd88de1ef23b5c1450a26208c41c85b885031dac3b68785048e02543bb81d303f2038c07084f92506177c0fd92b505021bb40b081990352095c7c94f99a4ca177a7c9c3d508593d5e7ab8c509f233af43408eeb96c605146498c2b090a3bac7c6d4eb162d3e2e2ab80e49f0f12144534f7f8732103c1fc4f7d8e0218b27abcf57193d3dee12c81609eaf3af4340878516c63d5c0e981fb1eef04aca1c4f758dda177a3b5c02f00621daa7b9c05501693db62a5862e9ed7040c05a464388e2190a75ec6811d793d962a585570dc13d562d781d70bbd143e2b5850e9e971bbc94a4f498a9613f275ecebd1e923dac7aa8f4b189e302c008847f0d0a2f927a5cf65090a3d2c4658ac89dd73bac3f14f559ed63d546214f6b96822d845aa8b331ed312140084f6788461bfc3954f659e9630a27aec4852af53d5e64f8f4b8e0a3d2c43e4f5599223d46a6b8abe9e9f11a42a984fc9e9720dc2da85b3028a2afc2428a9e9e93074c2ef86a10dce16bc23782fd28561c4c27e873701a2038494180ab03f607e40a982709d7b112436089409d530aac1944d038e9e1caa4a0c941186e3aa475e8ec11a053af67548ec116c53aa622489411d520ff437487130e623af2754c94103b200c42818ecd18f533763cc87f69283025422484f50d4207544a08ea91e923d2c00b80db11a63d4428d89cb1e9e0fdc66e842c9ea30dfc1954cdd84e601ac0348cdd0b9a0f940db4f4f8d42005c46986e91e9e146c36b832a9e9f09cc66e86850b913d2e04a844909ea1a840ea81d709ee3d2a7a4c5950e6e3aac31787130dd21b8c1fb8f4900d601b406580db04d210b40d983d49e934d647a483570dc13d2e9ac8329065602bc14e80349d5313d4a1583830dd20cac1fb851b08224c7c44e494189ea112404a8ec10e623aa42128713082a1b9c2ef8f49002e032c46989410b2a3aac31782690b8e214a4a0c92904e623c44cc895d1282272a7a4d35928ea03927a3d2bd0b693d1633a86869e8303442814f3f9dbe1c1279ec5030a9614ca79dc23714093ce61f083ce9e4f15cc30c4f21801225da4a8c00912a13bbe09589c89ddb095c536491b8062007c0b044499dde1124776891a9e3b04ac1d1491b923630da781c4912b45246e63d8c790162246c7818f1b18d1164e2c980e49e2b009c78a4eed88923bb47774f1b9e121c2a776c0b11dda31ea78cc37f065d246e17d80b1012a155c25585030dfa009c018801f08de11c423195a304920fd41f986f70e1a246a124c1fb03f20584086824901c93bb67548ecd1d820fcc2818eed03f607e4018801f1e2f09540b04f1581ba140a780c4231e013c2643e8885106e2154a134f07821a07e2782c7332a253c0e399938d0dc61c9a780c6ff0e5d3bf6a6b8ab89df70f4c77bc21d0242076277ad4c90b693bce08685a89de310049934ea5882a3a92777c449169a30dc55c8145259631e2776c503004e5202775c83d0b713ba6a8885b490d70dec4354ee788420f4a771cac7028a3132505c145027e282a76fd4ff10f93b7641f87ff08653b660a28ab89d9b4f5c39894029d870e8ca35843a9d83109c7544ebd9a2a2d320f6c61503d93ac6a4a843a9d5f526c7b04eab8e6e18d2754c73128061caa751c5890aae0af2224cea30891147628e81be9d4f0e041974ea58e6a246a751c0b109ea13dc04a81d305fa50fc0fc85df0256047c37a83f91d462664a1c89f09d4700d43e78059065d212e2d58618889311244254e9984fa196274bc4810b653a561bd832e9d2732742b98c00817f051411b80bf0b6938ce06d803499d31a1424f484b8bbe16bc37a86f10dce0fe43898ce910961ccc68a484b85fa0bec4258c511096340a249c4930a65212e39a8401109630fc5558bad10f2313a425c4270e6a13d427b8095109627c4446d4d711e1212e2008035292202bc436884b1c66535c55f8a8f0e12498c44382870ffe223272fc145299938ce5e98ac9046e05146d1c4351b0f2a9c2da4d1598a2340e64f8cfba9ae2b2a674c5df0dce1c4c37a83f916c6100439a873316a62a0c58e8b6110f308dc993486d892e0ad432c444988920bf40eb84f510f21ccc27b809513ee21b2566c9dd00121a0c4ba48818e662d8a436c86d006a165c054888093fb2b340a28c5290f313d427b809507e61c4c371872b13ee0bf40eb887893a709942e74953842a039244ec383057921e643680350b2e02a431a8533021621e2446c43306b60cba43cc05d065d212e61f8abd19020514a86828710e9112617e81d70892212c27a84f7012a21e44e589d290f30bf40eb8449109613d427b80950a66272c43688790069112642584491139219e004891488930bf40eb844909ea13dc04a88671332274a433c2fd03ae112427a84f7012a27f44a988670b52032c4464867889227f427a80950b2621b400b88d310cd254e2b081c309ea025439c859910da23c44a9895c93fb0bf40eb844909ea13dc04a892913a721b4446c88d006927462409492934f15cc2bf486b85560cba224c53309ea13dc04a81d705fa112443589a713f9112617e81d70a6613dc04a84490ca3124424b88530069113600488e28893) (q (ReplayFast.packedGroup 6 0x5fa80ac2292641403e1cd839d0069402e048808f03f53ffe12a81fd01fa06e27fac39908461bfc7fa83f69f9309c40fc4ec387f60fe404986ef1d853d2e7a58e929f2310542294f8dabaa243a79ec57324b53c5e0fb81fb01fe09c2776cc9b06c62c52771cf3d0a613b0e39a8415256a0fec719c3510e510a0e0e9942d09ee1c5c38f82831c664ad275ec39908461bfc7f283d89d271cd420a872a9c471be434495ac9a77118c27e4d198df20e6c31e86f69a2b15bc2b58bfc9627096c22a48638e02218a414cf7f28d2103c0f88e99068e113a280c0df044e4ad2187c7c90ff210cc21d840104520fdc0fe82f1012e0c3a27fc449017e13fc4148ea50a023e445898a7529ae2c52589cb13051e34540a2950c9a2b0a3c9318ac88fbf1f7c1d04b13991e2afc8178bc690532c5c05f84ff18a2324c1478acb028a3ba227fc0bf089213fc75288291626074c36094230dea0fe47f18425084e009468a812b299934560fd81f70f0a13d49fd4c279e2e0392589cb0518de0a3c1d087e5110e269e3848c78914f0e6421183f89053313457a8c43175a0a3c1b18c3703a6508c37a8fc907f114461cc842307ed14065868c8511ce320227fc50109fe11bca118c7a8a0302fc6288c7b03a61b047aa84f50bbe1bd41fc8fe3003a009478b950b03ee04ac2da883f19261f947c641ed825604fc77681f6817f112427581ed08ea118c28088291d4a269c58984fd0a22229c07180d10a960e3c05f8a75153e388c54740bfa9ae02fc5e94b1388923a9423a8491202a112475288a711962c4a5e8c14507452c4e53a8a97151e15cc1b1857f1591229e77188a6934f11d461f88cb157920a628081ed08c61124414950109fa152c6438acb193a2c5c615856f1a3120a628081ed0922145c24b8c870892314463d8f5502c62b2c74981451a75208e0a28a968a0307b42318fff104620a428086c10eda1a0c24d482988923a9434784911f8a31dc63c8b05177e2fbc1b189a6904707b42318c3f104614040e986c10f0a07ec7bb8c8490471a3c7e28c6889ff3af428041ed889213ac27f8d151d4a403c80e851103da20a40a280bf20164b0c41140bf828a3b0c576856f017d20a6752900f203a07b453a8a8f06c62b2454f856f0afd07b65898ee3158e309c5e88099046e07b2288cc4d15ea302c5558bad0a2208dc1b19369105140767529015203a409c5648b1517a640be0a28ec3846e0d8c7615027a9ae1a3c53a8a8f06c61c1443e8883110e1f743a887ff074210cc14384010cb21bac39786970d7d407656394d7193540566268af515562eb462783631fb1403e61f8abd028a4b2c642500b95ba2ea4288c56f0132144268ac4ff1a29400e1b186be9fa333ec62844ff88923ffc27f81d30bbe1bc437a92990cb21a3c3b144ff9d4a31a47e884ff01c603442a5838f18ee2c145df8c191c470d8c2b78e229fa331a47528c7718f21a3c61b8b05177e0d8c382887d110e3c243e387dd0ffe025c1d08433061e0a1c20082f11fa219627ffcc7b1ff31b04140868f1f890c9637e83249fef00d41cd83249a33026468c4fc988024eb2752cea50e6a3f227fac24726c13fc60f781d89fdb08dc3094feb8e02190437b4fe984764c827f2c24707ed3f8e1fe83f9069e0c027f0c56b0c213f6611b8eb09fa31bcc1fb4ecd859619041424ec18732107c1fb451381ee5672224c513089230da74cce9906012276346889c944f10b41fb476b87320ffa287c35b1f3d1126340851318f2144c3b5850f08922d3478a868b1d9a140c2318fd10d4e00cc1808ec11df9143e3b58a270a2613fc2a5855726fe10042878eab1fb208a49938c789fb32f4c5e38f6917513f4e4738b048a1f144c27586850a1d289e3988513082a289c39684490aae13fa760c68b0e621c4c68186e91d8252442cc92cc9fa3140c231868b0e623c5404a937f084a109c07285990dc204042994a278e6210543968d030aae1a9c513850288931a2c2898f15012a11247608ecd26b13e1e242848117b5143e6378c691832143c5f74e998c7a3a627bec05d093d3bae242944a92830b3c7be444992821124a834a2780660c023b5c51318f5189e09c8a268a27189c34686890a262bd47c38b408a27189c34586890d1a13ac77587630a261dac55f8a9f1ed22b223b5d4d7185232443b58b148a27144c54147638d821ddc2ab87629f9310546814eeb8c4e1a2c3468ebd15961a2c344868d1dd53af614086c08c4f1a047e486271d7a3e427e6c1d5084e177c376872a9f932d04313c6810c4e1cc47e08ebd1f922a0c53a8f57157d3f2e11494189f933af47e48fcb028a48aca1c8b149f97535c6484fc996aa2d8400884810d0a2c9a7e3c38908a1189e3138c509f8b3d5427a81d30d82177c37886f525320fe432c834f0a3e125c18081f91e2e0094a854fc38e020f522edc5db0ded3ece06f82688c4f327c7d9862709ea3af47aa8acb03a61b042ef86f507f20d3c180801d004a3c5ca858f7703ed3f060e98f989f7f1a145964f17814e07e478b81fa9f672d8ca6b8c9e9f47532ca9b42bd87120af27d0c5950c693e7e114843a9f3705b441f878d03210dde1c5837690c70b3c9b046279d7a1a0431388631f232bd47c3cc431eaf0a3ca2848638d022d04313cebd1eae3e1c3138f91153e29d455f8485051e218c3254f919506) (ReplayFast.packedGroup 6 0x234623e85b290cb2ea468a8e869073074c96594d502561ffc31e81f7003a08a47f184350dea10042f1876d07f51c5e2d08e8717e6307c2b68c828e2b125c0e987150bce321c6289439025640540fb471583a63fe42f046b38c7a07ec02a80570cb119d6441885f0cc1125e34184968cdf179c395466d87da0702333c23b0875193e2f38e92892f125c63c463d83ee07ec07f80b68abf3a641808559803a00cc24d4497824e30dca178837092e16ca280c63d0c76409a24bcc1908fa2fba225c3630a4d1116247865888871a3c00f80ad092e3b8a141c6f30c7a3f8a124c3f907f600841cd9048824f50b4347812703a60924221871f07f20fec37a86f3073a024c2f18283015a125ca9081fa8887049c0e9824909fe50b4347860b01ae037407185350a9e13d42ac855d08964ad42f1848f0922125c37a85af006a17241fe8275048e14047bf843f088a110c0c291112432487c8eb90db241a46748a48089041203e432e95348a031a3c093824903a613fc305844b09ea178c06b86f507fa1bb42ac855d0de2091c33a849101c64ad420084750bce14045b4870510f62d745968b4b10824b22280c50118ae322c2d9883f107221443f2855f0c251406385887d10f6221c3ee88410ffe140421a855f84523c740fb4501976e2e949648bce89ff034c280444b8a9e095627a852a84931a3c7e28740824f092423a81270256269c61b4179811e025406480d72979049e124849110a605e4805942d024e1cd471182490922172424b848f08ea409c225802f0d660bfc37f86fd0e2e1c6438a92b507de130483b81cd1ffe0bb407281b904522d3427f855f0ac2193c12a884b1875193e6368c6b17722c041b1857e8897403c81383f70e321aca0bcc12702f2092212ac619288e213a0bcd42d0e6a12442e4817900d201acac381bd0377002445f4179891e125c80581bb285a1cd471184910b92403c813802f0d661bf438b87190e2a1304337903b07ee41dc0e682ff089607f412a82711e8205e212ac18704aa0e3c07285350c9e152c0bcd05d21b648548fe921d241a487c8ce8115205e19740bc464fa0ba436c90c91d723fa48749068fef022a084407783370b7a4db2225c0a728a614942af80e48377108c37f866f0c59049e5a882490922172424b848f285a3af4826812724f2112c0dd906f24f2193c37c86f7073a0fb40b040218122008481d444b84ae11140f78161004640ea0ddc497091e41c40dd88291fc6409c0e7946f00d206fc0b041bb873a058494181bb089e0bac0df806b28de40ea0ddc41108260fc49dd92a900d206fa093d00b209a3af43018249092e1244247942d0c9e195c093844b087e07dc0fe866f039a029ca29852503761bbc38186670cda0fdc2af8ff7209106ee30185c90d66409c4d988a500120fb478a8864824f092432b900b209a1be43478ebd285612442e48497091e50b40dd812727b6096c22280830cde0bba359c02f0b623462337c06d048e127680783f6824f124432b864f2016180c2e48497091e07dc09381fd039a073ca3780a728a61494a95849d20c61acc37786670cda19bc2af88d11fef009414282ff01c91ace37c8d191fee4a0c036806f01b61acc33a50638e063464468c8d1204d06ee12b81f728de06ea826cebd049212442e4847528d2091c831812b209941268249026a0c73dfc0e7840f07c2420412b844f05d60702826cc51134f16ec41e8885134d3c5609f88be9d7b50b4439c6810e7920a6048802b1fc509265a68683285a20a439a8e230d1e17244399063049200c400f863b1d7a05840c0865907de0b5417082e71e2a3fd686d919d1ec2475c82e91fd06820ee40c580f326f53c5675e8031030218ec2e4942d0e6a388c34786f9084a109c38c871f0e3a3a6478b83f10dee11ac23785310a56029c2d48535243a487c86d920d233a475c8e1921504220d92439c0cb1e290926711868f1fea418c01680310c76196417282e7049241dc0de81bf10e60954858904d0a6541dea37818501be4ad2124c01f006200b42128427030a06f40df81ef10e614c429984f30491418ea16868f1dc6418c04780ad0dde1c6483c83f690531a0c41450638d1e3b8c83b808f015a346481348298c06418c4149085006250b439e868f0c76196400f82e505aa0b9c0b0802d0b92420c12d844509fe42c6298852b03e216a407192b4a10700c48408181210542163478ee3011e02b43019063014e3c548139079201e50b439e83f7088a10fc4149469005e06040b0952b0b92420e24e8a6ca1033dfc20781cd20fb05fc1e74f1581ba3c542d4852a854318f41508658a0f33a6406d82ff204d41de37886f50b6219640e79298905350b439e85c90d1e095c414863b0cb20b9417082e7089e07040df840f08264eea414d42d0e7a095c2e4868f1dc6023c05680a71052049c83b852b0b52037407180e1204e403c74c802f0c7a0fdc1fe81850cb210fc0f982e7037941de3478ee3105202b40478f15204e41c668c906f8cf21c0a093c1270b61418e34786f908924eac29550558e0a221442a86110ade2d7a827c5550c15413627985a8a093036c18050419e2e0fe410c81f690530f8c414503b87f20fec049900ea06f024404983faa067157493b502f88020ee41fb82472339409e8078035203b073c7f14ebd914e073c4538ebd039a)))) (q (q (ReplayFast.packedGroup 6 0x6846284ad3850e4a4a52dc8e716c5269e0d08c9e90730fb4a1844ff83421bd427f47158d1614ca0d0c1a1017e20e438a81d318dd20e60d080bf16222b7405f81a118862b4c5e38c6f03a62d544d38363191e296c41c4ad3817e31bca19839303a64a645694add834202fc6484ad3a9ea0eca38ecc770e1228b443e8eeb18310bc62f386970e5d06860d08715039a074c38e82f10f971f2c38a81d31fa51f2e38a81d316991c760d0871503a631e2178c41507261e7461d827d252509260e98c3683432b743e581a105e209247e981a10f962b741788b4d0493074c56988392872535438e812b0ffe1bd40fb81fb0bc608a405684f7049210d2569c1d315a61c24a6a887d0ffe20dc2da85b3025612140fb8b330452296c9d3843a85e331e456e87cb0342074c5b08b1505e20a3c52d83a118521f8c24294e285e32c54776828f275a0bc41d04add97a60684553cb1d11ce2b7252dc73127921ba438e47cb8342313c5a0930d051e2bd238ec1d30e390bc620087e107f61f2c178830c94531d4c2428c1883d34a647bb83b2834307a40d0839318f21c24a1c887d0256216c1d987eb850e19220f4cc3703430e4c55388290df602fc0e9852925320ff44538fe3084e109494283b3030a00740128033025605540d085cd0fd607a4250871f0bfe125c389869505da1a1425f8a2916a256d47bc9237246213345fb4a29988230245b58be28fd7173420085932902029c0fc8229021628a43f58a2d8e624f22514cb6d264e2e323f5c7eb14c64c9c51647eb8fd64c9c5e147eb961e31745e28c8902da296a0d0c1d3114e0e4c94c83b302aa04ac29484010df6068439887130d161fac2f38b69145216d441e88850e162e5a5b4cb690b6a20d441e883710822214427870b0c2629ac11d92a717692dae23f801083430e4c0e99299076605541fe85290df602fc0d08695273a07a20d0c1d3114e0e4c7f1802507fa14a421385932902029c0d04a2997022daca8f8a2883430e4c0e99299076605540fc8229025614a42008b690b6a20fc41e87ff0f1a22140d087091dda10e25b4cc4f175a547c5274b5d962603925a8c48509022f625a5c401257d18b61cc8fe50c592c3641b85b4954f00bc80e4a5b86c6434a49cc1d309ee24e480749c7827e0e8a4dec39d1fc526ce02c93a08503074c14085e089ff074ca1185e309fe413a124c401049124e60a980ad03f5148629081f890e70d8c92d8c5708651f263ee878883432ecc5b792bb145d066e0cd81a103ed1c762c988291fc60ff41fc801d004a00bc1a78427184d164e2ff84f50bc1157e2aa86048a0316142c943c380ca0f0c49c44b983a6410222ec6950e2510fe00e802f16a10a0e0fb81f9024f014c0b040bf817e2d745a08393024e074c94c92850a520a0c280942d087e21ca141c393024e074c94c83b302aa14a4942932f07fa091c7f18033017e0a0c38a8e230b9a1174a16868f0e3e1c7432c868305da19e417485e10982145c2af91f5232a3d4c8b791eb23ee434c8f8865d007a16f425c445d824e074c1c992990766055494287150b9a388c29483fd069e3f8c019802516d220a405f81e90bfe125c34182ed0cf20ba427e849b098611742afcbad15ea0d8c626445d9ea6478c8f791f1007e4fd422e4497a8aa4a240fc40bf817e049c0e9839325320a0c2af868f092e2d2c642455f824e074c1c985290a024a641d9871514b604ac200849719062f0c58683631dba16d224bc0bf024e074c14183930a524a64200928507664cbc09581550abe50b43478497087e196423a84912b361f24535823b086a2a9c2dd455f824e157c280c39303a64a641d98155250a0ff4294850103d213fc4d9886504e107a62f087770f0a07a40708fc88abf0e4c09381d314b64a641d9812b0d06157c3f585e70b6a20f441b8885109e1c2c3088d1518511fae0e987630bc11f26a1681d314662f5c2488ba3114e388c38f8b71176a2f542f0816d0ae6145c87d450183a6104c21e886101a207a43058740892f0e4c1d9812b0d1e271c32c4127986e31ec3f5942d092e0e4c41487351c461a3c2218c69137a2c1463b8bbf18f214041b1870528022d2c78487c9024d315e3a887fa96970e4c1d98b4b0cb11fae63d8e230fd530ee20a879d179e0c0252dc6890cfe157a3f5c0bf18d20e4c3f58a5a979f038c1a88bb694b731e463b8c19177e15bca008851055e1864942823b07d6296a5dcc55d0c092ede39a94dc824b04940c04871a80221c435e4ba587d6517a5b4c159056e0eca5aec39f017d2d460b0863c90ef215443b4b0180ae07ea3b6c6b3019a086443046b387fa51641fc4361827e3e8a189c1b3282d07b61b0835d0ee5049e04b8287062502fe05f8b61092e049c34080bf03da2c045a086b30bce415459946b383a60a0c2ef86a129e617842d687630eda1acc83c8b4b8256271a580c0bf16c526ce27f886110cb034430541ed96a602fe24b81d3017e1c5464f8497017e074c38a8c5103a61c540f692ca8e2b105476140bf8e2a2f4c093849703a61a0438a89b3189e326c614856f1dda02fc2f386111602219442c40bf817e1782596c42d25692c06962861093671c5464247178aaa13f22afc3fd07f20d3c2af4715892e1c540938e230d061c5a4d3c7052596221c432c12b0ffe3e7c0fb47178b92168438b883910c9) (ReplayFast.packedGroup 6 0x2e3c20a8b6f06c655bc56d50b18e6617ec2a8854b0e4e1bb485850ef8dfa1aac3944577a19615dc5b790ef217a43fe3998632a1fb432c31950efa1fa2e5a2bbc57707da28aa2bbd0bd0e663e445cb90ef16de43f42bb858d0b3619ec5c28b771726130c257920c8aef2e5c2bb8a2b172e2dbc87e90ef0ac22e5492d8adb217a1ccc31985fd0bf6147408480810b4a1a4c71f8712a1fb43bc2b08a2b0e66186c2e38b7f16ee1c1443e8883106e1d444688b7b0b2a2e5492d8adb0d261c4c37187270d2e1af2878cb9516361bec92d925f15b543be85e873321c543b602d849aa1d70614873c3970761438e8658634a1c317f431a50bda17a2e5a867c10d263142f685e90cb0952433c85e90cb082a12a286ac2fb07f542f685e8b9521aa2e5c5bf870510fa20dc87090cb26fd43864a489470d4a1a9c1268a8d0b6a04e4515825104c6424285ecb97217a2dbc37182290e661c1c44387ff139e437e56d87130d221a4c866cb8f16f6433400850d5972e42f4867cb6f04523bc2866c48516fd42f620a90bd219717dc5c450bd84a6099c37e86ed0e6625244a3872d21221d3c25590b18bba2e22851c13725954246352941ea10b13d42ee50838696527a840c41d0836039283ec5f70c6941e682e8f610316436a753c0a51d4d41de04780950a6141c604880950bc50086048809301a603549e0802081fb03f405b506f831e062476947918f221d62831c25f03f941560fe81f9023a521a827c05b02c1413601a81cf20753f167b786e0856f0adc7e25049872251da80dd01b1dfe556c75c4fff8122024c1fe4fe7812a3ffa7efc22707f13f567ea91bd1fce0c248b74fd59faa0c141858fde9fab3f54183916aa083182c2f0502f843a05fa813c21d203b04840be4fff88c600d27f5cfeb20463b140c690109ff304540ba4ff787060cba7f5cfeb1dc2063c8514feb8312062c7854fe583e207cc0e04fc986ae1ada1efc3df20f93f1e27b852a83a316bc0e88fc70e2e178a7e3c5dd0bbe13f40e892829d7b3af48324fc5a4ce3dec0a883b09f4747748bd830523893e7e0a880349ef70e541cb80349edf033c06886b68b47153c2d14f4d9e9a16f4769400380ca000a7a0d19f1ec6476486e886922953c562b586189ddb02c42974edd9ec208b47f74ec382aa0ed275ed0e303163dba719c0d101c209c268cc1f9035607ea636c56b18d9320e05281f898db11f491b4c5788224efa5ecc017004e01a403784a109d12db62d684fc89e714bc84884f324fd2cb60148d18927311d4a494811a82a1e723e5cb6f145e05b45d9477787de39023b6c4cb03251d8ea3781f68e3b074c2f146b3861608b2312c28705dd10fe31786370bf609321a7c461098107a62c6859f292106860d081e90c4a24e405f873b087e1bd4374839d0e264f241a74625834207a405f852184be0c3a0f4c0bf03421cec12f876303d2189435986f50dd21c4c34a852116d91ace21f8c7a8c4b1d8c0f487cb034107a605f81a10e760e4ca5f869518ae07a463d443f83a6315c21f430f87ce50c20f4c0bf0e76097c5ec41a183420e4c3b181e9061e2db20f4c76303420e4c5b686e903d10c3e05f86e90e6e4f2437a88291c6507a60f486f5017e20a4408428182da436a0f4c6950c4a1c4a0d0c1a103d20c3c1408c7a861f02fc39b86fb27920c3c63d4281817e1cdc0e98c6d05021ddc359430f83a64a641fc876d075d06860f4876303422db40d086b90df61c740d08c3683d30c3c0f4893996da1d8a187c1e90ec6068452d41e98ec607a418748618e6631ea2fccadd075d0c3e61b8bbf18ee2c141b1870910fa21fc641830e86f311d400841e98ec6074c0f481a118a10d3e0e985e32b0a22e412f873703a6508c2fc85f510c20a0c1bc859f069d1d8e49c87628c4b02fc39d873307321bd40e994230bc617e42fa8625012a13f40fc8b2d003e033c05b452183a614842f149398dea3af464f481187320e4c1ce86e90dea02fc0ed81d32846178c2fc809509ee061459680db1272403c1f78283006e02b4312861f0c463fbca50921921b64444901881126f2521275ec0bf105231e2719c39907260e7437a80bf03a6508c2f185f90bea025459684fd019e007c4308f7b0c79346600c8161201520a62fb9422892f4a6c8c0443f817e1cec12f8fe307fa07e421f801d294e515422b834f862618da140c0bf03a63f8c00e863d07f20ff41a7824700660094414843f050209642fa84970c6e13f40ce81ad0bc61bb41ea4777817e03842fc87770e811db61ee876c8ec71d8c64f4d158b1e173a641c83729e931b634580bf0e6e074c63680251fc531b60e98fc107f20ff495585f50bf25202635c5e70d45317620f84211881315e0e983f90822104c620c829017e074c7f192ab004a039427a85f50e8130ee21381cd07f1309e39994210e4d2f8e2c7937097b310541f384528ec7068463c4593884a38cc1fb44ff8b2e161c07241a1817e1ccc41481d30bee0fe47f18fcd0e823f0421280250ec64aac2c980e4817f02fc27f81a11925269e0b68d5a89ff068463d84ff134d2f1642d950e86f31ce41bc845685e718fc1794ba39fd600d25c6c1d307f12e061f08b6896db3f4c5a64b698e723f1a5a8c23b02da426256ec29f055a00d24d3cadd0342269c52dca5b162d2b760d08c7b15ba269c0e981e895bb)) (q (ReplayFast.packedGroup 6 0x12cc0db82e911520ef42188ddc9153017c16082bf11524b924a8c9cb080e08fc0ba8705110a21547f692cb10fa1f741d0804710f61f9c4418751030e1bbc02f889f11ca184c118823d128a0ef41df82c102de052c3bc868510ae267c34c85690d79251620083f903a62632457c43b11370d6c177423f880e05d44e5807112aa226c48989510e0a221442a887b108221f441b885b030e017c2da93210b6604d43088145028e17042df820308b603e411f86830f4a256c3a28409851a1922203c9cb02ea01c42048705110e1ffc442885510f61f9c00481870dde228448e895712d224f47f688e9259626c437e89ab1316184c09a8611115e53041de84330582101c2b48685135922be20083f903a6269225cd0dd2aa63d8a0bac07102ea10241f784b92b0e231a25cc17502564b2c48e44098dfe26c20bac0710196036413889cb01ba01bc036806b00d205d438086ff13d6258c3058933115e236411d8009214a44d48ad8f0d1d6205a4258818b01e6446479f417582ea01c406580d904e2272c06e83ef0812258c30588d90476452a204c9cb00e21c1444288550196036413886ef081222dc45e8fed11624b2c09584b888130fbc3778023002e55640ad8e450e462e3218cc54704ee42c20bac07101b2272c06e860502ea1bfc1f78e4482eb258c7f488d880e305d44e280dd01b205d43059117128a01c20bac6e30e6a1c4c39a84090e4601c4382888510aa05d44e586ef01b600941fb83010632518c22a44098e6a1bf437180d900463d2c20a872d2286076406e80db0d623e1405f4175a22e01c42048cc31abe05d42de910f1abd450e39a86e30dda177438995851d49224ea11889291bf508c46f510f80de454a0bac1870dfe1bf44e5806d00d222844d5893d001225a4382887d110a20dc42a898b07da1a144d6910f02ea18641148f9082eb08440ba92870eba14ec2bc92ef058201f4792510f822a16d26afc70510fa1f746af95190745357e37f85e71abe24fc2f38d5f134a05b44644d5f8dda508a661c071138a179c88b89458dda508c47c92cb028a268a204c5e7222e272c03886ed08122714887894507da23624a2c705110a1e2c4a28137109125160c882351093508c47c47b780d601a42e689a30b6a04ac0a281b704ae23e2204c07108121bfc49e86fd13561cd42f3842f0e0a5304441887b0802217c3f3872d07821a5c3db865e8fe71a0c4d447b78582084c2a285f308161fcc42444098dfe1bf488b89cb00e217ac20489450e0a530443e887b0fba1f9c1e0842f06820e84205827724721fba204c9cb0bd601c488b842f00d601a4382887b110a1f9c42088550b8612bc20483c129820b0466192cb081600ec3f7875b00f601e40c780f50c311026382887b1082170c43e87dd085e451c035865d228601ac6af83a108121edc236512d81ba036c3585117923a272c896893300e2219c382887d110621ec3a887e722aa445c37f83c11221445e42085c30fce216c26385e90dfe244437e8925112e19743418685124224bc32386490d7e1af402580fb222d455637f891100de16f40b688b722a70fb471b512d80e2272c48e89330dfe2444382888510aa21ec420887d106e01ac03492a7116e24642da8613025608a48964071926201c44ff86ff129a455c0c389af134210bc037806d00d645548d890bf0b9205c426391532331455e4d789a100d6008c00b88d702c217340b6813f2021455603783ed22aa16d441a88410b860ee420a91f8a2ab01ac034812b028a06dc12b88f6a2a701bc034806d1e5606b40d99039225e05140a3914f81e208fc89bd31300ed01c64d7913713fe1bf44f485bd095e25dc89e85cd00e2451e036806b1a9d01c637e89e900d619741f6807122871c846ba4071934201ac011801700e223dc0b18145201144f64f480dd01b601b403590c30cba440489cc6850d6144de4d789cb13fe1bfc4a689a1226e213c95b8613227a20fc3f283a30452235c0358069227144f611492b711ae01ac03485b5227304ac8965137a56e235c0358069106e16d4095814511ee095c896c3ed036d44a623a856109d1449620a872ca2470044490512184ae447e1f681bea23701bc03691990b7a467a88cc03d296a4f8a88bc3bf108201ac03485c1103e4e64661511582564b2a888c03d10f601e44208757108a17042a285eea21f01ac6ad510da8fa01e2881c06f00d216f40c68ebea1fb1cc4a9348278672209a83ec18920f93e4639a8f90a1e302c49f546a38e761a8a436c69310d9010e07680428333046c0cc481d81d22072871c0652acd437e3989420a19714dc90b50bd86764e5a858c65d25d6003a83ec2031ff12e16267803f00ed0e06a1d80be86e30e041b880e492931ccc83e45778e6615dc85e90e28b3b016c94e815c8aef15dc2ce8b7b0b1e16545ca85970b0e158485e87331292251c5cb870911061d44361835b170a420422a4b85972e2e5438488830ea2061c5b790f124b60e7c56d83ef0d261c4c2e78e3e8b3b16742cd8b849727013c041459d8b3a15845ca869710e22e5a5c2c577030e173c85e873321f91676399859d21961c9a2ced0cb0e661cb43718b950ac22e5c38288830ea21b0c8588949128e2e142ce908116de0d8c86f4b858e661cb437e8b930dc62e542b08b97170a1c1444187510d8620545bb925708fe) (q (ReplayFast.packedGroup 6 0xca248fc3ed16d1244e2fb85de91f304fcaa448ef8bea3db42ee48e398ae1e749ae845091c3177c2f1855508c6315c81d48df81e6558c03c48d584ae20e245ec5e7202922c602e82b888e31bc42ef85e308e21c5a457c6fb209122a61ed92c691470f6c9e9489b87061ce422a489980ba3f9a44bc51b28ad15d619a857491270fe437483fb01261c4c34992b490d30bec05f4851842a024408692f2902701849a5434d81260d3407244b58a7e117c25a48058a96146c05a801f09f91ede0c7818d200d1de68a0913b0b7a425a3b7c68313bd19be1ad86248c0b08a4220866f0c2505d641b8812801f003c48e89af2596003c48e88c7027e262a007c76f0b9a0edc004823d00e201ac0078f21117e1c240b6887b21b6530442083ef08021cd43db400f801e20144e5876f02da235c3bc85cd076e037406c80cb04e20fbc45e914902ea487411b8605259622c4424c12b2a95201611e80710e6a10544028728901346741dc91fc900b037406d867d2271003e2e6800901ba036c037806d00d601a487a8ee12186436c172867d0d0a0ba485b90d3007a09dc07980790eae4b9c00786b122011de62e6876f076e08f4038806b116e05b486d893107de1c2443d88410ef11ede39585e70b811de63bc8e928eff03cc03c47798bce4a9a3b7c23d13960364065877904e217343b7914d07de24dc11d91488ef308f43bc891111762534384887d106e54dc49d477987c254e23b7d14d117515f68a6894c847b08f449942bf8d0a235211ec23d13fe0afc1e488d9035a06cc4d1870510fa20dc2da814511f2552c4e24407900a12221e4c1870b990afe382887d106e1edc382887d0fba01b4035806912c60e8496582870256561c46c81b70452226c758423f80d63b1c11f9025031a404a11fc18b031e429211ec23d00d601a4499823f037208a44ff800912f2272c03780690e0a21f4442883710aa1dbc4d1423f91b227fc382887d106e54dc4d1423d8256268c2da883d110a1c144ff416f83a61bd41fc407180e20364065816f047a08fc15f83c9080e09ba1e4c9cb12c21bfc4a6806d0792101cadf44098dde1bb4a0444078dde1bb4a0489c28793184c428885910861ffc2e084350772365a15fc16f13fd08fe0b789ae847b05bc4d7807102de25844e580d9019601ac4ff86ff129a08f446b827107de2d4211ec16f13fe1bfc49880711e421bf44f489c30bce1bb411e823f0b7a12c489e8187139601b40359599035a26846a78f21098e2534456806b00d2017c15f83c91d96400409a814728fa01ea1e4d4232b7d08fe038816f12621bb44e58023002e2684a11827302c601bcadf88f7028a407a11ec9cb1386179c037823d284656fc1399144847b01ac2de8d5a82eb01bc035920d0b7a436a0b7c07102ea244c0b785e70dda25649658955028a508c4704175847e05bc4e581750012101c46489c50dfa0f2438288870ffe221442a887b0fce21f441b87dd00e21bbc037806b00d2017c4d2893f137625ac45185eb0bd20e849658287025610243bc81b91012183c11e877f0862100c42b875700fa15f2404c8a3001201a402f84350876186420180fb10ae1d5c03e8cc88ef3272c06c80cb00de01a4114826f2b3210d44a2876f8b6644a430c440980da01ac03481b7045222ba203c23f0792272c0ba8705110e1ffc038806d00d2061c11d843b06b60fbcac3812b0c4a3cfa1e4c6ff138908fe4e5816f0bce1bb41e48237080e05bc37685e70792272c11d8237047e508c458423f939605bc2f481750dda179c1e48207047608f411b8409259604ac382887d0fba0e84023860f04521e6411f887b0fce0024037806b00d2017c0db81b90ef223e447186fd11de1dbc3bfc06f00d20ef4a6090e30b7a13947c047798dda179ca11476f8862100c42b875700f215f61748f4c88131bb42f388df0dda1bfc42443c982de05d403883c8880f508c47443c993961c1444387ff086a10ec19b82130dda179c43e8799047e221442a800900d2017c30c853b01f6215c3ab930d2596011c03c8cc919ae5664676423fa80e224a0bac16f0bce272c376805f112e05d44338911098e1c2443e8885110e1e6442a87ff123a17ac2f4891f047e100ca1188db046e186475880fb0ede1d947ba81c3280a272402085dd058214142be89cf013d0b0606e802709f908fea1192c111b505d637f893282df05d403880dd01b205bc37f860b12c60edc38288870ffe01b40358069047e10d4219822906b63d041e491a31ee221a4872423f80da01ac20083e5079d05be0b786fd001219f44bc416f93961c14442885502ea01ac034816f10ce4b2c09586130b9208a40dc416f93961c144428855047e101c43d88411106217c43e883702ea102449289191222225c7f6818700be16d430985b30b8216fc118823d009205bc25981490d0a1de449788570d360b043304409880e272c382888510aa21ec420887d106e1f74004805f259610244f28995074216cc09a81470c2216fc22d8539096e1a0c40489d5051a1d0a204c9cb080e1c144428855259621ec420887d106e216c02f88a9113224ec30985b3026a051c2e085bf08b61e843bf86830e8610244a148a99396101c11f81750e0a221442a92cb025621ec42087e710fa20dc3ee806d00d601a41d0804712a2184c2d981350b7e08a4118823d08b6) (ReplayFast.packedGroup 6 0x1214a6194dea3eb04e4a1c4fa18e6e3e828f7d1ef16c5090e07b8242a3df17dc5a6518fa31e491a754c69106f63aa28c8c739232147b64ad85a50c5d476e8ed925907ed410602e90410571479e0a281e6a3cb126424f80570a5d40d6043806101d240d2281c6ff07a2140c1ea51e18b9a166c2e750ab86a21ad27d6c05b093d2ebe8558baf1f591f260b687c8a3bf074c7f151dd85de476e1a982d0a3b310548eacd971d25474613091d09ee31cd47b851718d2e1aec8b851d384c242028b8d4fb0e5d458e147958ca15f458c8b883b9215d090e12187aaa3a30e1c22b506589ca1682367c18d1d5915960c685648d8f1b3c3638712a0471bf42fd86a90e4d365e39a845308a2365c3944e65a0ca41448088ec52046399481e50e9a9e243a2863c05b1236127a855c097175e42ac18590c6897b11ac25e5167803a00bc0ae4fb3819e3eca179c15902a20bca59fc05b277129361d69486943f0c2c18391669407280c5268139028a287a526ca4d026e2cfa8e6c0ff0171472e02b93b8a3930fa41d751c78dfa1caa8e2c34122c947060fc805303ed2e8e030833525d122be1c888af174546fea1482b3231146f608e81d89ed7014c7b551bb823a08540ec51b581fe014c05a47c9826e06443e483a2a35b11ac26051ab8ade1af28d3c68b28750ac60ac82b09e331a341548f189dcf0564a21417b82f60e6477351a59ef60eca8d1c8a300b222a28d0c70b03221e2c442519f854e2d42158c2b128853e2e7c58139027e2a127c5caad026e2d0a1aac09500da0d547c55199812a1554a4e51978e1e11428cac58f0a65436686c905b03163d7a2afc2210abd464e39d9436a3230e0c228518fa0d6133c7c1507b8d1a1a4c2d2433b867641ea8c6c959229146263488658a30b1ce4a5f51838ec606da8bfc2270c1545f6387852b0a6245ee08180b29fe30854ab9811d1fe13bb63498eeca2f31bcc37583d0a2eb14ec1098856a2d70d5ca51478381ee45aa164c3b90f421e0c16446d186961b441c7517381f24f428b7c669293145b601e80790eae1efca3950ad866642b23d8c4e10a2e169214bc277007a454c14b87b10ebd456e163803d22b545ae19c8770a2d30434365855122d1136623084d8848b10c4122480f821e45aa009c80f002612ea000c00126b50b0e1dc82c2a2d70d2c98c446d877211b28b4c4e52709459607a8812898b156c26251618446061213fc35704fe156c01680e4a2b74b7403c5157840a0cdc42b515581160cf43b8515381ea01e235bc3510aae1adc25584fd0e6200cc7c28300a15b0c141b5446f8aaa11ba83dc08b24690006000800b27bd1da63b482438862081412144d989b209fa316c6ff084618b2835d06b1ef2133491b506b8992132c7c74faf9b9637142868cfe9f5303c49884baf975e0c241828fae975f3ea418390ac95232ebc5488145163d3e9e3138a549f4b523c835450b9f4a41ec2858fa69f4b14342838fa4a29f23d44ce81451259452e0d28cd4a28f17ec9eb5101a2023a12250c05d0941450e07494baa027015c37c9012a093016c0b1501388c64122789cf1306592aa60d68cd49513015c8094a8183aa14a2505c3fd043e0fda128c2510c65280e5018aa9027e2a02313ca0b0c4e2a22304c6091d4203925c9c10917254106019849ea05715bc30c4f37812a024c04883ff0dea178a435c69110d53c4e00c802b06fe0ae2750c0d701a6025404890408053023c01480190122058c0d481f89d3f0c24183902a8a2b026428a41798d1e05e424890769d373a7c7898e9b060a3a82789c30706123c4a788c0930122108c3b54da781260244a2647a98f524d946d34e9f9d3e3c441858f369d870a9c761449da2820bf424e5141806a075c81d45f589ea17d42ee513d82660e8a89dd32b0f3d401e37d8b65200e314a028c10500a144e62668dc6a22f1be41678686a21f173c13285c8a203133473950e581ea03cc71050e3a6860db286ec27707410b1e13b82c6a16f074c7bf4b5d913a02fa1b8c37116b9146e28d81030a961692858c25f0c6542961a183351c550b1613b83350589425e1728cd4a10711a4295506f8a7620ba824c51f094140be2929112966f051459b502581ea2e1241cc265107140560a28a9a9fff1ba47ff50138df24cda543caaf027e2a1a459c12b0df6402c459466d84ae19b2803c13f14dd3fa608081fc8c6f098c31b4fdf8e020f622eac21b042a3d2a281c42b02fd11be23785d50a053e0639a8419281d3dc620a84509edb108c4a04f6386c61afc219869729ed3d3617e83fc9e8303cc99e40bb80a602ea786c28724c53b1e082826a9d6f15b43614d978aba420a6afc2211fbd08061048201041a42923e9c06100c6019c76d427981e60ccc13c803d060a0da43e9829299870ff41d4839d02c103f6218833725f1013602680fc8bb7176c1fe411f823a047c2ef4b5187ba4f4a164c3410591001e2a38006938b03a403c496b80e61ac42ae872a92c7153426149618e6a4204395495b8c5e0434319424384861e9c3eb49599ec2063486d49579ea606348694955840606348a749518682215a4a2c45f0a7e12da112c22503051ede3db906f1d6d0486090902e8aa7060c0c080cd0036020a234c55308d2131249fc80f096e004e006801311151c5e23187168783018c03283c0926f54ac17749258d1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7160e287911fed463e03e87570f1e072a896d1f30b7a47a2889c18b206904a60eb85af025105de10783b902ee0b0a357c0930d5d443e04492fca1971e1c38950b181e6018419c854725d141ae06780e328c9288e20a83f6940f3e2c5038145144540be2d7815c9d3f3a7c67a502389163f1a7fbc03b01e2063c03a4fe181160ccc3b84fcd821e16a26cbc7352a350f6ea63841907b6365a268c52f008b011429541758b6605d42684fa78ac22522622c6ff0bee12a2361c56f0d851d3602192f70e992d1639588550bce3fb2558c08f064d189e3138fa7156204dc5a34a878062007c0b142a9802e008c03482a880bb017432b93908553058c0de429d853a0aa401a4a5392b609a43194615828a18548f34a25944a2a1c09c8137168928965298a09028a2892608caa529ae30425e1c2ef24b20c9a5abc56917862af41198a5e94ff29fc2ee4ac195822d5c62294d719293ea662494d715853e0609191609e77043490042c386820b0a3d8c54b0f613b0e20a90369d47080c7d44805820620120e8c02f03a1068632281a0964f037c59348818dca2202692c73b21612f3e34994be8da3043c3684b8587d63b0a5b0c3e11f0124961c18924938b00e44e248978a96225a42ec55710b92d7eac2912c869b01b41a64021805a00825adc68d1fed2d56399902296a707d48da4b4983de46ea5a0c103205d0f0e03183c2966714d486541d180360742593c41b179d0d962a38364804300640104b1d8c023f3258dc68b1d452a0e94093a90a5d288607f9112818303fc060455f8bb2157a496c063041e1dd2495c5d924fd24a61a89414924f41ac8c79230917b55fc90548818dd61bcc8d645698ad208d411d8a8e8ad33cec51744e78b564b3a09ecfe1178a213a083cb63027a2d4c0838b1d16c2139c99085e7035e2d7c3988b4d08924c9c20094250e55139e2b48b27027a2d4c5a084e716aa041c58e8237150606bc5af8b61002211d42428b330cc716448c945699682139c5aa867716c1139e0d7868116bd06be5b0813d16a62d040838b1d124e24ac5a694390e0a04ac43e8883110a20dc3a888550b6611d444086192056184c2b085730ad215e45999193164e2a0c09c88bd16b610dc0d784e7170a2d243ab85eb10ad06be0838b1d027a2d4c5b08b410e0a220c3a888bd16b610dca1c888510aa2d34095888120562ccc43e88370b6611d430c856123262a0c09c8a210ae62c9c2bc85690c26249c49581af036606c45a485eb0ee21d6c5c28cd6886f0d7c34d86be835f158423a8705110e1ffc441885f035e13a467684a5170a198c32f875706861aec8ba8436917b2d8409e8b53168250e4382888510aa2d34095888120562ccc43e88370b6611d430c856123262a0c09c8a210ae62c9c32d910f09ce22f467681af835e390245ec1b30362335a273ccc909ce36c2440c107163a04f45a98229046e552c54146dfa4be02fa2ebc1391a49041e5b18b61169a041c1e4c6f50dda3a4c2eb9294820f04f45a991f90e0a221442a81070792184c2f3864f9d4a17721e4ca2104520fb47c84107827a0f24083455b87c2475228ec16d23410dc60b690fa820f2d24382810710f621042f88b1b06e2179c72092a711010dc639a9124820f04f45a991f916be1a5c0838b270ae621c2083c69723f22d7c1b881070ab61544382887d110620dc3a88b410b6611d427486bf06b60bb47b84371827a2d4c20d834b06a21cd468188bd08a9041e34b813d16a647e435886fd020e2884382888510aa0dc432792ce86e347e439a8b5f027a24a44968a83017e10541b8863104961b7a083c6fd125224b41f691d523a61cd48ea8457083a106484081070a3948161c3825b08ad47e65b18b6123f22a0c382887d106e2d042da8139082a247c51051f98e7204f48fc85e7169a3f0434680bea4071be4a7051f9a3f210545b151f98e724d14114813d16a64c845b051ef8bfe4f5a33bd509285d1246347867709221ac42c28254a327568c05f510f96b6133c33e8b26a18f1cec9b791929df70b3416786b096971bfc453839908463bea09ed1ef027922061f68a20827b220409e4815830e431a09ec13d16c5120e37c956e827b2d845a484830ac218d48fc881514422d2c5a084c704521834384887d10f6221441b88410f16443c58e9203163605b409e94df0d062d52901c6ff1de21caa09ec5c30322065429c813d105d443e11494c704be2c6c541816d027206425a5d1f90906158431a85cf102b15848878b5f0b8e06c45938b410ada1c14599887d106e3a5c2d98b5508ea133c264868f0a564a04670448389062c6c37f88150e4d120e24188158d2e443c4388b5e8907443c5af91f9124e24ac396951316922d6c382888310f620543a887e710822d2c51085c7164e2d04257925709a616fc2e1848304221af436183390d3247ee07992e896972d2c5a451f9a21e18bc2b091fb163a10548fc51fb8c5e158488791f916c252548fd52018aa245aa8fdcfcb0c6547e65af872d16c21a5c438510fa21e2ccc3428b2716c22d04a1988d0a0db1264836510f96c62d84887873723de2c7438288870ffe3e84114843508021cac37191a6a21f2d8c8f78685164e1e5c5ad94c716361cdc8fc826504a6443c510862f1692258c0c184af257147e68f78737125224b4755858d0b3e4204365872ca3ef) (ReplayFast.packedGroup 6 0x12e400688c3001a257403b814713961c14442885504e60c74472823709123fb218ec70510fa1f740358069063a06dc09581550746246218ec229035619bcab9891884e701dc0a389cb001a262c38288870ffe221442a895d097201bc036806b00d206fc90690db1ec2467411485bd0c2e03d41908434828f01a4035897f0b8e06fc03b8273063a003448c91bb1276051c4bd869c828f08a40a3431d801a268a139c07712fe171c88a919280ef2684006c4b912fe25740358069001a01dc49888d7063a09cc2e39193037e04ac114843500de01a43fb87fb106e1d442dc847509d215842cd858f13f6262492d8485121e54fc4ef427380ee003449884b911ae12444e5895d00ee003449884b911ae0c74035806904e656fc0db84350256361a18ec6fb080227fcab992850a521e740958155038623dc18e89cb1e8e272218ec0db063a4e3203bc4b912fe01dc21c85031396231c2f5857d23fa23622f5c9cb00de01ac90690db0b7a48742bec8d90bee2322281c00d097210e445b895d01b2032c1148269264e1004ab981ef0a5110e603b89cb12fe171c7bb919280ef003425c806b00d201dc21c82290a063ddc0db4503916e54f437f88d8887301ac0368077079e051e200850280ef18340068077028e10e448e9321091212460aa9572891312e44ae806f00da01ac0348273213245148958eff2a8a3ac221cc14700ee18344ae84b901b2032c037806d00d601a44488271117642648a2912b1dfe1c241dc9321110e151410887ff000610e20a3c07712ba003425c8229046e01ac03488c7123a23a4061c155036d01de00684b900d601a4382887d106e16d40958077045206dcab988b680ef1c1443e88370b6a16cc02484750256221442a860d001a12e44bf80d9019601bc0358069264218646d18561204a13a43ac85cd0ef606dc13781db0f76052408a81171f6207c4844400d897225fc263895d00d601a402f839f299a04ac0a381350186272c038857d036e08a411e86250bce12448f487051d6221f44428887104220dc42a87ff0c3210d429d80fb0802084c19b872b0e5e1cc434b85eb1b4616cc03b87570eb2215c3d6800d1156504c8da84888bd701ac034805f114224f497787a51da912464ae897f09725334061839f047a45344ae897f0972533406180d9019601a4035812b139615f40db826f037a08a431289af1386368c2f585e90bce0e7c11e8071028e036c036894d092210043ef81d30d820a1c68c82ef0d0a1ff618b838e892322b402f872b0e5e1cc44fd87a50ffa215430c902b0ac226243fb839f01b61f7441b83a10b6611d4ad184912b1d1e9621a843b080647ea312c06d00d2184c42788590fba1ffc21d835b0c4a0e822bec39f001d030e0a381450256131c036806b0c1a15f42e388d7118e1c1444387ff0f4a179c6d18f5b0186446c85d40c380ee1d743d3889100de01ac79280c30a8a090486b898d08693d6e07880f31d613c9603b875d0eb61e9c40f8435040e09026d1c06f00d601a476a85bd1eb51e9638288870ffe21ec420860d00d216fc2e08da3086a10cc10180f704821e943ad807719ad368e448860d00da01ac034805f0802083c4c683cf1e4a446c45d861f0c36100c895919b01e214e49d2457d8c1a131c8c9857d11ad2636036806b08020ee41e788ba8afb01ac034870521b63d8444387ff0afa080c0789137048115f6036806b00d23ac421a835b08023fd225cc95d00de01ac0348023002e061c25c857d02c241e480d95870c3e263449889af027e402482b85bd20bd26366d194db00d201ac00b81870046058480d822900da26326d1c06b0e1221f43ee89c7134e24722bec4b9030e25fc263895d01b201bc036806b00d2008c00b857d1232058444f9079203608a498790d913161c2443e88870fba1ffc21a8401079e24ec1d1816d080a04ec86b8ed5217614e48e2498da3ce24422bec9a3135e474c2be48099012436a281d32712b912e64bf8da30a06268c25c85e7030e01ac034918d23fa173225cc06b00d246340c384b90b9a17dc4c645038a06368c382887d106e53d4aac51fd8e66139431a45039b4655644d7818700464a141d5806d23a6253428189fea3a701ac4d34da3a3a626bc8e989a12ae604ac114895d00da01ac8fe816d129a0f3c2008da2a3fb08a48fcc191161a1e228e9c0d90196061c134957303de09c437d80db23a64e341c9928507fa0c7618e9414a3a7474c1db80d90196061c134957303de036c2168528a3a755cc095822912ba01b403591e7287224ea4bfd1d312fd47ce1dc9326a3d301b403591e79de20f3a8e9c8a504523c844ae87090cde21f4433883729ea55ca4bfcf2112fe47467bb88a492ff01ac03481b7203606ea337c70510fa1f740368069074219bc758497ba3fa01b41dc919c92cf25fc4bd8966a3771bfca9e51b580da01a443e888310b61d44324866f0d7d46b632e90f49907096c6414b0180b62c028d0c415206e47628cac3ed23a1464e034806b03793d1616a8f44a20f08e475880f3032d254e0488952a1f31c3422b409f8a6e14242bd9329013d3ede37b85af8b5e3eda874c25903ed3ede2d680348a1b53c48748fb70a1a43e2100c6932329059e0b38203040208448834f3b8a7a1aec2c04bf58e6612a43198f3b0c5d2e862cf86e08f232e8454c823717e9)) (q (ReplayFast.packedGroup 6 0x1ac00b80f50a72454c41787570eb21d8428287bf0eca20cc2c086b9139e026c21b84390a1a030427d848922c913ee0468089211d12260b4895d00d63bc4845443991fe01ac21c8d731f7a432c864443980d62d7c2558d510e2508fe0dc8147002a01dc00480dd01b601ac01390a709ca138c850909b01ea14e48a9876110661734306882f0b02141428386b9213e1ad44a484fa82d300340a389e900ee235c4d08169027e24c409585d682d305a411481b9028e01dc006895d00de01b403580690046005c46b89af087206340b6894d07ba05848818eb51d7e08fc32e8ec905d21a143db93b308623aea21cc1b9002a13944d0895d02d201dc46b823b139626bc11485b5106a21042e085e70c6a1ccc4ff416980ee235c4d089af02d225340b691f882d3005421c89cb0912187c00680d900ee4c3c0dc89af1342235c037806d0046005c1ee8161126223e43c48191032e05a428190390b7a40fa281c8ad001201bc281907301ea22b4004806f0d06138c17289df20ce40b423d91188a0712c42de82e920a603cc88c82e5206112264d089af00ee235c0068023002e140c4a683dd02c21222281c06b06cd122609681b9001a0ba4341868505ca40644ef8f8d1eba1222096c12d11ee01dc011801702ba003428195190baf0b94a214503825a1c2443e88370b6a2392096c0770046005c0ae812d11ae230c382887d106e16d4a8c84b9a8860a1c1578491a4c62332096c0d9019601dc1348023002e05744ae8147001a0024037806d00d601a41198491132a227c4d0898b09724254765909d20023d6c258812d22320b9484944b992ba1c24442878b028e265444f80770046005c0ae80d9019609a4006800900de01b4034816d02d224ec1ee89192a323cfc8838eb3202e407c25891188923257411980d9019601dc1348023002e05742eb4439802a01dc30685cc86cf05b46a341e18256510a0dcc01500ee173a0a3c67d10a5005603b800d0012257406e80cb002a07841748439092206ec4b782e5057e051c2b085a90b4a25a4384857f11060d8c1af83670ea223f435e907b063a140c0dc84b90c4252fa248c95d001a002400a81e1087201dc172867d119e27a40a3856113561c242bf8883110a0d7c1b3875110aa1af428184b9092227aa281c06f00d601a42818f830b7a3b82281c06f00da01ac28191b121ea461c0b6915a8a0701b403580070b7a430a25cc06f00da01a47ca91b9000e492a248c56100ee233c4ae85e70922272c2fb89ba892308ec30b443992ea19f44f342bf8cfa25da0a3c009002a051c33c868312dd051e037806910a613a423a870710fa216c00a867d028d078600a80090cf61a144b74015802a27c20dcc07703760364065806b00d2008c00b8502802b214c0dc8077002a1a0c46640158d0606e40f08acd001a1c1c44387ff05d20afc4f08015120d0afe4ae806b00d20d8c4ab89ce802b0034172870711061d4443e883700ee03640658991002a0afc134831d17b2158435e8697092212e40c585b4857f1ccc4db85f70c65005603b80d9019601ac0348023002e09c400a815d1fd507860dc80090d0a1a044b641b983c20afc0dc843913d916e6119851c88731914004868512f21cc4008896706f31a2ca5f41b98e0e21f442d864503721414a728647133e1a144b341b986f201dc00480d9019601ac0348023002e06e44ba896510ce239c47e84392b46140e134815b1fd510e603b8595001d06e6037806909d21a144c3858f03710afe03b82bf037507864ae800d0e0e21f442d86450cb601dc03780690d721924323804b08ea07841f7839f08720d9c1b1868709d215844388697001201b425c80790eb21d2c40b8df0897301b403495651e611246037806d00d646b486144398d72191432d84390d0d07868a689f68373003c03bc00d07ca002403b897082ef524c4ea41478c8e275203bc99912ba051c0bb835b0372078434280770d061c1c43e84910972140c4ee88e71dd6243418e89868a0725741ad836306ce275c006870710fa1f741d181350742011c004806900be3bac1468503112a004423d910d19da24140d9954a8a070c744c044b986b624bc49083631dd623ec18e891689231f741ad8683001a257409581a9035a0e8c497892106c63bac47d8933122e00543998be283c30b9400641b982ee0d6c0a3800d0d0a06e40d982592baa243c1728015863a00520dcc1770d0a01dc1ad8147001a01ac03495d51262243c34182e513be07840dc812b07461f8442694e50913262418ec0b105171a4c19741e1835a519c8fb898882ef1a1400683eb028e003414581ad036605dc0f0898923ee1dba0f0d4670d0624c44ef958f28a105de006894702ee051c0f0828b0366272c382887b10821394174831d0b822574036852707723772145c00d05d2389a0f0c2590b8e01a403581b9025601bc0f0858f17c613a439984752b6a27fa0f0c1e1287224c20f0c3a30fc620f4a1c85b9131212143b74177935e051c0c3800d12ba01b403584890b8e06b40d98709139626b443e888710b61ffc2bf856f12fa1a0ca3389a903c2240c324828b086637740bb8d56891326b43f9843980de01a400891290afd0c76037806b0bce1de4307912d21a1051e00683eb028e1a1444681af125d09ce586887c828f23dc00683eb1cbe24c203bc3eb001b) (q (ReplayFast.packedGroup 6 0x366000873b13a6115a063c73b2609030e1f4957303563e42060c9311342397c47b40778ae24b9202fc00100d601a413285c7223d00562e38014804f0004035806904ae030a00ac00100d601a413281be801b01b481e400b8726288a000c077001a000400583ef229a2362005c0150256002a00ac00100ee05a4a1c88c2801701dc00084b902d10006096801500ee003406d80d9002e000402f800b045206240c68f0f004e269406083dd0726552c5c681d3085a330c0fc85f7271a1e1c2f040c180ee008c00b81612a95009e000816d004e24ec8a689a2804f05a4382887d106e000400581890b69002e00681690e0a22143c5887d0fba0004013816d018e24ec1ee8919001604ec0cb803d074d002e005895d001a00540b4805f0e0a221c3ff80c70002009c0b6893b07ba246421a887d0fba437416192e70eae10ec004877f0181031e000802702d2005402f870510fa20dc2da818b018301bc0348cc919c2187c2de8cf0804f05a4382887d0fba262c01389c71239027697387570efd017e03b85cd0029009e005800102d200344ae83dd23e624f2005c01500ee17340dc801509ca0054000800b0c1a05a4004895d00de01b4034805f031208bc0c68f2b004e16f44c594330181009e034806d0002017c0c6800d002a06247978f0f12ba08e4005860d01ba009c799861d0e26027479680c70a0a13f2063c06d00d2051c00a8f330c3a1c4c7968b5f1e6a1834004857b1062200c0368069001a0ba479183390d761a7a04ec06d00de01a47958009013a15ec416881902e50276065806d00d2009c00b85050a0e1424794947f1d39017e00a8001001604b4306816900ee0034004895d00da008c04e80c70262062c02f9133202e03d4526911d007a20bc8a985050eae1d8440388330b020b0489884b502d602344a2881306be1a6c318405f83b601b430f903f03de07d48858fdd0412017a098c06d00d23be430f8f32818f0054000800b0c1a05a400482110b7a262c382887d106e0304095813f123a510c14382af24c626a2060c5ed108e202c9de85b6813b076c037806d00d23cac897818b0c3e40e48d981ef03ea08448848fdb00bf04644e293530ead002e037806d00d2002c02f85390a763cac8d9818d0c3e44ba02fc06f00da01a479791af031a1514899861f236d002e03b80d900de01b4987861b0016063489785452269002e037806d00d23ccc2a28f2a800300544ae806f00da01ac00090bf00be08ec4e5800b0a8a14e4862861b2181002e036806b00d20004767800d0012257402f823900ee008c00a81b90476063c8028a4d215200f403c876110661d643a5801702c20e7c1178169013a1c14441875109ca43042c0843705d2204c85c800b06c60a4a02fc169002a257404e8705110e1ffc442878b11061d44036806b00d20004767806f217e04b40ed807700120364065805f002e42540c88271261e187c01d860d218243148a980f50a721d5c3ac8761105e1d9441985050b02273c04d84371f56443c0609086813b01b4035806900023b3c03790bf028e005403b800901b2017c4f2809d018e425443e8885261e20dc3c590c10322265407a8539007604c49fc910d08b616ca04ec14700da01ac03480011d9e01bc85f895d02d201dc0068009004608ec11c822f031e401452689ab21524444382400182d2051c04e800113561c1443d88410b8615142e040c78e0a05a2000c09d018e00040a3895d02d200244d5870510f621042e185751d6100064ae8169001208e411784390001031e04e8169028e01bc03580691db6031c4d58705110e21ec3c68841032617040958545047d031e0b480c7032908fe0358069198201bc76d809d025a00244ae80db019608a411c822f127e0cec19a83431da23b4c77286c70ffa07f204ec95d02d206e40a38015001a037406d806f00d601a438288850f160274114823b139608fc76d81930cba04ac77284e505d21a143db86b508621ccc76b93b30c6908fe00a81b912ba027411d89cb045e08e4114800d02d21c14441875110fa216c03b806f00d6008c0c7848909f600f401f823f201a2934859423f80d614e425985030c9608fc48182ab135113ee00a81b9139605a44ae870511061d4409681db001201e43ac87610eca1d2c419850d09f6160c2f584b31362269427289488bd701dc006806f00d6008c00b900d149a0584859839f2959160e0dc89cb02d2257438288830ea20024065806f00d6005c18180b70a0a163c28190f30a7a400c2c1450d813601bc0358d670a0719742599003136226944d6859b129113ee037806b1f6a14e42728fb8891305a4382887d106e216c244803d007e192c0dc86830b6e2642244c1690e0a21ec420800900f21d5c4228489102622842f785c0891305a44ae84398e0a221c3ff8341066a10ca11fc4e5216902760b4801512ba1c1444387ff110a1e2c4418751025a076c03b800901b2032c037806b00be005c0c881950076027484e8271261e187c30690f321ee03d429d9153105e1d5c3ac87610a0a1d944198581139e026c21b8fb5221e0304846409d802a036403b81690e0a22143c58195032200ec32e823f261e06e403584e31ad6036403b80cb001a05a400a895d0e0a22143c58195032200ec32e823f04e2183430f809d261e221c3ff88830ea204b40ed81470012) (ReplayFast.packedGroup 6 0xec6b1880503c6344a09dc40108461d541e187ff01ee0094038813107de061c5f785e102760fcc73a8e6f1c0606d42a08fe12692338209dc0dd08022fbc2f085dd07e21b9c37685ad097a13045aa8a9725822fca098c0dd00e2109c211840117de39045ff94d50e0a1ffc3f2887d086a20dc1148131027639142e489491eaa06146ad81470b7a38dc94093af0b5a17720a3cb2315262f445ef413b81ba1004a6a87ff086a10cc5f780250bce1c942fb8e490f221aec9508bf28263552c09583a30b6a2c8207ad01517d103760128b9e81870ec40a780c281b316f465f407197fa03645ff8025173e0e4c2008bef00e2102454b844b15c64c9c0b2823307d628f2038c401004a2e7c5f7812d17e603d451e80dd0476179c038412d8bee51e207acbf307262e9443c8a9681b32ff42118025173e10045f787a317fe037451e83eb01b103766d39495086610d41b1823315c62a5c06dc2b1004d03661c983af02ca0b8457183631c25030e00085f8804b009406185f717dd030e5f780250c02179c5f98bff264208a47c88beb07c20fb45bb85d10306030a038d32117e5009620a80710ac2036403786a317c22fc454a94390272051451c80251649036639a8f67082a471c68192591e9651bc3969499019717247468e571be239d46b785bd07722dd2061ca3d02da35ba038c001082a1cd43968d0306a23d2c81b807117de07540609091071a115486782610ba23a1a060ce930dda193a038cbef00df3a4c37186ed0e6a10548e3872d1a0617749c68ea50d161ada036c3ed089d01ae43b91aa80d317dc87f405f911e1862013c0010d82508c17e85ae804707d40af4017800205647cf400f800202c418e8373070a519c0fd89530b123bb42aa9443089100262da94d31075000600482e900020024006c2e125090006429800900020dec0078683001a22d446688b7051e017a006c8530d0600241708017001e008c0b0802700020decaac825f139601c4034958f0e0a21f444287dd10aa01ac006893280d70024000837b001e06240bb406980d601b40008009002e003c01181612ab211041e790af028e253202fc00f11ae4c3445b402780be009c034805f001e009c45b9519259501a603488db29b62392034c70910fa20dc85194f91231017e00b8023001e009c0ad800911ee26bc49882e9001e235c004800100da01acaac822908820f3c3e4894c804f002400083e7004e0b841da4027801e008c00b815c802b116c18c400f801e272c02f8009000201ac03482e905c20054382888510aa009c0db944100e2003411e40278046005c9428162802b0024174800f0002009c12b8f910479003e02f800f0e0a036c095801504e6229202fc9ff00120ba4000805f04ae3e4202fc0c100be002417082e9250a01ac00482e900da0004034911f08820f3c4a682e106f63c8485786832b1d017e00080c313fd00961f4873b04ca114a006c7350c090026012800100121394006805f00de031c2e9406f804a002427280f51e41017e00680250012139402f8f210376219c851844c801b009400484e500be1584000800f001a01bc11482651396212c790406f801e01ac0348f9d036d003600082570019003e1f68000801b000406e80cb018e536422b4009800201ac03480092242002402f800f0002349412f806b00d2008c00b81611fd615f2004c05f004a15840378023002e036447b8931025a056c46b813700123c8400682bf0d0a53444f489fb0fc21d4435e865d20e904b600083ed0261036602f80d92a321c1c43e88372596236c48c94f9116d0366000806b07da0aa202fc025000201b4035806907ce0bbc157828700be1cec22b82650c5204b483c849111ad017e012813b139601a400083e70ac201ac02f84e50b5618641148959223e115c39a88d880bf272c000856101ba032c2d4830f0452212a012c191004a27c402f80d882d30acc197405f800201b403483e70d060bbc02f80c7050e1c1443e885b106e05a432488cd29f226420c8c02513e20364000806f00da01a40c884e908ea0f9c17782870d061d4ca498990832300944f885cd0e0a21f441b800107d2030cab9812b0b6a268a0b4c64911d500964f880d9000200940b483e112221c1c43e887b106e21040cb83ed116e06442e6419780de01a427484750d06448a0c8c0010e76246448e94f902da236c63585c082d301b403482ef0d060a1c9318920828f498c4a1402593e203640a38683004a05a20b5c2872b1900965ec806900de19f434284e908ea1c1c43e87dd10b600040368017004a05ac15c82ef07da191c0bbc191132105ae037806d063a3bb4a83828705ca12ac0bb920d233a197490f414781b227c40a384e313321c1c43e81690fba00040368069002e00940b589812b460ae417783ed031206464e388cc83133e4c484416b80023bac0b582e5018e3dc411e416b800201b403482ef07da536c46641698e0e21f43ee88f1074253445e88287000201b403488c307da0bba0a3c68301b104c60988000827700041f381319ee227fa06ccf2101ea474406c412d8002008c00b873b018e53a40ae40f58002002445283ed07ce06eca6d891481b301ac03480d901ea17240de40f581b201bc036806b00d2174c83c88bf05de441449340d980d601a406d8009117e036483c40db800201ac0348265036d)))) (q (q (ReplayFast.packedGroup 6 0x15e2284c5f716aa1ccc78286ab0a11030e1f580c2906b0ab40ab9440850b0bf414248318dfa03d2411c735082a471a40cc37b0d351bc662686f1020d1ea619a88de823304643d4481781563c62408cc5116c62f44565480f83aa20142f086f51abd20160ea85e290073d4462147fd83ae26f2094c39d0251005e1d382ad053e005a1d3c3af076a05641d34017802e0e9c1d8479d81be0c043ce45ef872a17ba3cec4130f391fee1c185ec898b1bac26243f18bee0fc425447f38df21a3c9c647e582be33d2378d2cb028a2b1a353c0df08262042262c6f10bee29fc096437d898a4edc393425184a217ec1be442988521a9c87e47e38b0617723efc2af16a105a634881688f9f033c07185a68f9b3d8482e818f22911f267b7823e8f7716642c480e488571bfc21585fd0e551ede294957303863bba3aac75522bd1eb62e68e4087ab103c5c0417f82fe0f52066c0cd10c91e9627b80348f230bf4194478d883e1084072417f87220f1c0bf811b0761182e30582210bc506ee1cc81bb07f11e26072859f1d551de629591cb0a5d1dbe11380e48eab3f2caa54753a9b629c23a5c26309f5185e1ec81212a6509462e3873304a208f430b437d8e660df20cbc733032e18cc2fe823c8e5f108c8af46c78d561aa40724575883215d2360c1211fbd1abe20783e112811a7e2d694348d3b04740ae469b87da192a344c39307ce0592337c3a3020d01b6132806c8ccb02c40fc464f8e76097c22a464b8e7653a22bcc25f117215e46924637824214a21acc2cd06b109462fe82508c4b0fb4a0745758dfe0f8c2ba462185260c9a2dfc96b0e510e1e2df83868c3b1bf42be46178c6e03922bdc733163a17dc529437d8af61c9a1b7c36f06fa0392070c0d101c209a2038c25b049649dc000807086471054191831f1b2e07c41fd46098e5640cc39446058256143a2fcc957227d143ea33850f063917be8b383b28bdb105481b873508aa2c4c2f6824b081210fc39445ed882a40dc39a84551626092c21f8bb70e5a153c5ae4315882a1cd47498bb90e5109f61f6857c80170e4c00583e923923dc418a827d068e0c021c3c41507ce16bc7b88f9115020e1c13545eba06e0dd61c383748b7f16bc037c5f700dd16be20a852907ce3fc47c840b9820202e2000c0010d5d16ae00089528b1700047db4583800216ba2bec001234115ee0008bf4853b000414e45798002431a2bac00123a915c600091d886ef00041bb455b8002469229cc001237d143600091988a13000450e42f380020bca283c001115d09fe000827e8a07000497a45018002226227fc001101d13ee000916a893b000424e44f18002450225cc001285112d6000860886eb00041ba449180022582244c0012101113600088e08897000442844418002238a21fc001212110e6000904c880f00047f342b780020ada1edc00118ad0f0e0008c26874f00047bd438d800213fa0f4c00103d10e16000850086e7000456e433b8002403a196c00120750c96000832486330004a8243138002542a160c00129010afe0009490856300043e742a980024d62149c00127f50936000824c84e7000486f426180024a2211fc00124f5039600080e4847b00042c54035800200d2119c6fb234d082614380dc83bb07740d041bf890a28d20ddc12107a506e61c983eb02c906d61f595728337273c92d82291f4d065e0008733087d06462fb891316da17820c4d4250259061600080b128ce568c878885103f5058e37f816282ef17dc07a91ed0dda23ba0b7c107152e535c5ff4163800210642ad41478d2602c4196413b80021bfc1ed413182de1c7206ec3eb250900960128c008197498ca1c828703c101c60e983fa8053120c05f4025804a1cc45ff8be517de00a42fb85c9196601c47118bf880e300449e48f86805300943988bff17ca2fbc384887d106e16cc2da812b00522fe43448fc1152e051408382af288500a609592631f0e0a1c34594431f82208c083402597ca2fbc038867917fe2f940128b9f17de1c14442943910aa04ac01485e70bee2fcc7f68613152e0126114954a80532ffc5f28bfd17f650e4382887d106e16cc024847511061d4442f8bef00e21be4322897317d600a406e8bf30b923a3472b85e902621a5c780872f0e5a1bb43778f750e1e1774332946f0542476c06541318d7a197c33091ab0af2116c203881e81bb2fbc03fc73309521cb437686ef0bba12ac1fb407197fe2fe4931870528720a1c43e812b28863bac0838bdb11ce0514571943f152d00a60388131005203745f68a9317be535c591402997de009421183ef03a60c4c0cd81db030e109c2128d8d1ade082408c87cd027617fc03f8029201501fe000818701ca039c03f918f19d904ee3a08e8d250216f473a40f5800217dc4628bf50259037606e8071080203d421a87f70ff21f7443f870702c503d6038813b165603d45f48ef502c504ee06e807108461004382887f028e53543fc94c1027610ca0a3ca8b16e6535c58c413b84520094211807102620fbc5f7813b028e16f474681ad036a17246a08cf10c1a252401d8d63100a078c68f413b81ee1c1443d8841004a108c038813107de061c09d8e8d1d0216fc0da845f0a7e33c4278807d0eb6206a09dc2030b7a04ea0b1cb2b01ea0e8a0a3c229250239d40d681b50b9234dc670860d1292) (ReplayFast.packedGroup 6 0x1c1c44288550092267461f85b7020e05542ad45b7933a1c1c442885510fa1f741d1812b0ab7214c61b444597522f1c8fb8bac85670acc34983b30ab61bcc22241578256055c0a785b70b75156e15994fd0766156c379886c8ca31a34049808f1e260caa06ec2af01b915a61598568872f1bcc1cb83950cb2123c32845698ad216ca32fc1b9009117162028171077d17061bb86e08ad316d423a812b0ad246222dcc5f71e0916de23a85388ad31bcca22455380660dfc14e868d0f21147612c85c70ec6252a287c1d103a60a0a259c6ed095110dead184071dd908e659d8f691661085e605950f17c907863448abe832b28a46374193940e3e2c528412f8e623e12024c049025e2dfc5b78a2b0e1247d443e8883151a20dc3a88193032a2b6c34188c916ed06561578b7f0d062ddc4688b7b063a0ba49424193825e2dfc51591f5151a1c2443e8b8f1dd62dec0d080b10d263c6c45f412f8e0a21f444388370ffe04bc0c9819515fa30c452b8bb304722fac4688c130d0231844e78c6504761fcc62d41958326012409785d10e0a21ec42088830ea221f441b819503c2085c5088239147a23445228a3d0d0229a492d8a6d0ae61fcc52f42398d0604ba10bc2af0e0a22143c5887b108221f441b94f902da170c34185cf042e1a041748437095e08e409588c7158910de5718bfd28860d8c9c390d283c317443e58bcd0b8612bc3418b9e832b0abc5278bad15ea510c09588590a3a08a43408c4d24b631442b08949186d036e1c986fb01b64e745c6419380921c1409782af0d22064c0ca887c83271bec5d68c31288604ac42c938d18a104be024870510fa216c0978193086e07842598a3d0cee2992259c5cf0e0a21f421b8837042e0b942a944378196317a0f0c049025e1c1443e885b032620dc0f08a6524c60a1c2a941e180921744382887d10b621ec0978193098e12cc44387ff1082220c3a8883729f205b42e185c100ce1514342850f157e2b144798a7503c22b1c77592a50ad208bc21b926d24b5143e382887b108205b42e085e7110e1ffc44187510342323c58880bf139e496c45d8c9289671c1443e8837145e2f1ca7c81a1151d064e6218a4f175a30c432482870342510c555812b0b7104be02485d1025e064c259870483271c1443d88410fce220c42f8a4f18622f946258867095e197c95f85c50d0e1a5c20085e726fe3142097c0490ba21c140978193096721f41538195906e154a0c9c4c70e0a22143c588830ea2217c43e885b054e310c4cd8a4f1862312ca21812b0d0a313421b86470c92012c0c984b30d32197a097c87b108221f441b8bad0f9628bc5d994f9151e17042f380db177d01261f780490b9e3902024c6830092041c382887d0fba0e8c99181a11886271c53240498eee041c0248b7f29b628aa024c4c70b6e1c2c44387ff110a1e2c43e87dd10b6041c44f930d07460a1c09593230a1e012441b87dd138e2994a6f8a448093011c991812b1886302c4cd8a4f18623134323828d08f205b4952812f115e30dc02481948b6f0fbc342867b0d1a0dfc083930d050e230a2a9d4f5288508e63b685b6842f085c2a98280842f0a040c19387042e1f320f0c7eb03c1064e0b6851d032608bc11c881283c3078450248c9919223363408b949193496c2b988be918f0684a2182af1919230e194832f24b224da45fc577171522ee2b082290e6618d20f0c1e10a391426462850881870e4c061438780160e1a013d4f3004d036ea7980da916f1cdc5d048b581f63cea1f8c6ef07e1074601881d088571ccc21543cd879a3e02226d071089922be030910c903b00e440e48ad81e62e8a283c6fb0a0d11066d38440915700f49f348a581ee455a450c20722e513c679b84f0800f0d0c0034539a9fa14e224ed03709390ade15b83a6913f2eb447c8a2e8eef173c3bb40c785c2031a44cd38721ce060242ccc3f16fe293c11d851c8d132a7c7b48aaa8ba317440dc85d1054e4a1442c8689111b0ba418e48758d2602a443a48598ba20a9ca21812b0726369c33c86fb0cfa1a2477382f3050a216437e858b11291da691191e30ed24542344c5d10cfa0a9ca21812b0d1222642e7888d1062225244cd43918a122362e6888c912b50e461b48919416289a1f8c6f507e2244a438c48108fe29022e8c6790cf6174242cc0250e0a324c43e8bc5185517462e8887107d64a14143885890e3174464e88710dfa15c2438c5d110e219f44478c7690e3173405f888c90b3498c64745d18ba221c41f59285050e2162438c5d11926068443845d18dfa17441c882cf07ba108c1e845d18dfa17442b8c3e71b4e15c2432c2ad00b60ed22e8c6fd0cfa1bec6d383930ba21ccc432889107d6030c5d292850066007c31f92990dee162c92e48918cfa174437e888f0e661c145df887f1609223e2e788308ba30e4c6d386fd0df617441f580c32ae64a142e48033003e18fc94c858b28de2d24a2e45d1817e1744446c26d16ae36c243fc8870ffe220c3a88f6290f31bec9dc8b3f055a510a43bc6f315a61922213c427084a0afa438cc5114da47d45654867986205b45274865884e357c8e34859a4c6324a165c5b515590a16165828490a7552ca1e82290156184c2f3802690a31a2405f45778aee2e62427c3ed04ae460a152c2a50bdd212e5aa8190908f1c3c194483d87ce)) (q (ReplayFast.packedGroup 6 0xd92222c3ab054e4a620e5c3890d7210bc0e541e1a58e111203ad3f5066a01d401c81e087830f04798407581e60db49a1807488f70b9c942413b87ce4a14217839f055e04ea235ca6b147a293c4e88a64888b43ac0de413b857e04ea20bc8a923461a747bf44038062007c0ae43cd8726510c7f1805b0d390f068d484cb23610e4606780df04d50cb637d8da70726162a17bc299071a1a5215fc5d10d0d05d644c839102e905fe1c8870107a2105c1c8870102fd0ace2359283097909261d883cd036d08ce01d803919e90826261892683db477422841e1807e3fca0dac8bd036a4d8c7af413997da2a6c5f48bf7147e2de411a94f902723e6a0e5d21f1ec2475c8ce8fef068603cc87193cc83933f347798456836b47fc2648f588277041c09d8bd2833704342d34175875e0ec402c927082770f9c4fa81750276327a0bac17518c629ac5cb8899134d05d60058c9e82df11f40ba4157895e05d203bc0810b1e01da09ac4231889012637f812c808f04d40238b6f01422a340248b8b046e05bc0da819b16fe1c2c43e8887106e1ffc0ab8adb139e23320abc157056506d60238049171e08240cd416f808e2dbc0508a8d171608dc5bd816f0e16221442a902b1e2a2e5433f8b768337011c0508a8d020e535c5bf416f808e4332050c0a1026b011c2bb40a1808e2e2c38280a116f602fc34980b11e122dfa050c04701422e545c58b6f009215bc3828b89110622143a8885524b6186456d8229170a041c42492ca8143011c382887d106e02845bb8b7f1d2e23445c78b7b17321be451640a1808e2dfc382887d106e16cc23a8663008e2dec7b4867f171d01de27486930cfa420a023c07700920374083816f008e1c1c44387ff11061d4443e87dd259604d4050807710221a040da8145186e066c62641b59572066c5634047820e011c965813514ea051457a416f8b6e04d608380a100ee012409a92cb02560964a16954b10c104d602480a1020e4b2c09582592a9607dc28e8c188143028403b80dd0091028602381070e0e21f43ee83a1017e156c43d87e70782221c3ff888510aa1e64050816f227a2f444cd8c3f25823f6409a840503961e547f68c310bd207b20b7c04700ee041c383855b0142220c3a88abd15561a0c0b786811e7a1bc209acfd90616501203bc047009201dc09a81c904922c4438388870ffe220c3a88c6f192606d4119819b191d06d66378c930e0e21f461181e10369092602482090269072609a80770e0e221c3ff887d0f3201240e48209157e320411b843508020fac3db42098e0e21f410494608393011c05f41358e0e21f43ee80470092041c0e48135259604ac12c954b1fa631ba0e4c047020e1c1c43e87dd017e04d60658abf17a2310a065c8e7014329d4a6b8af480ef2f1c03b80cb175901de55380478cbe01dc1248107008e4b2c05081350fe6051462841358fe62b2a050c5bb0e0e221c3ff887d0f32041c9868287259601dc02386930142051461f92c11fb210041ad832f012e02bca0281c307f20cb4379848f231102861248077020e011c555870710fa20dc98682870d2616cc23a86590c7218ec5628ab30d0605bc2e484c1095e39d2023c24900ee012402380a1020e4b2c0a2870710fa1f7498682870d2621d44088c37271a1ccc1f885f7163a1b9c37184a90bea164c15f40a1957e1a4c555870710fa1f7442d8647102212049c68a970b8e32ca023c1070b6e1c1c43d87e70782221c3ff887d0f324c349658047050e1a4c0508133028a266c6218c3f051a4b047ec8401080a0d6c1978097015e50140e1832d08b21d143c981ca81431c1c0838abf15564b2c09a930d051a453c43d87e70782011c479870710fa20dc2828303030e16cca848ab908f62a5c3a1874501021d643b387930f86206c03d80a103920bdc2778cd11976331467282fd015e075c3d240778cbe01da0f0c12b106e07842da8c4283c3216ca3094e52a1e0a1c5f292850b8e06a403440778092092403b81e10d221be4383887d0fba4e3440841e18e0e21f43ee81070ad20e8c8a7930d008e21ec3f383c110b60c0c0c381e1227a2f444cd8c43051a191c4088c3708f211fc39985f7163a1cfc3a38be50eae4ccc2e3808100f60bdc3178cd105f608f203bc0770492041c222870710fa1f742018569953e2f4460544038e0e21f43ee8107110a21542b48bd1187e08dc201902b0cfe1bc22b4c70710fa20dc55588d10d062a5a201c2371e2a009203bc249088a1c1c43e87dd020e0e8c986804710f61f9c1e088870ffe221442a885b03c244f45e8899b187e310c61882372582191c14685c50c26186420185e9181611e403b4445888a16ec5d694330ad1156e2ad8a8e8b7709242dbca8f020e156e965814517590926024870710fa1f742dd855b28ce096405881fb049250fc05886931e1231a22adc5b70092156c383887d0fba16ec87481d3183116de2ad80490e0e21f43ee85bb21d21476383887d00921f742dd88370a3a09242d9847d0049156e024870710fa1f742dd888510aa156c60f898510a630622adc55b0b6e1c1c43e88370b6611f433bc683004916ee09581550cdd16de2ad85b70e0e21f441b85b50256307c4c28707110a215442981948b6f1c1c43e88370ab616dca6f8c808b6f1c1c442885510fa20dc7b489db0b6a04ac4298c6e8ab7) (q (ReplayFast.packedGroup 6 0x1ebc057804f0ece3f3c3cf8f0a849f1a74a0c83f880bf002c06e826d02fe0a9415792850d06174c6d383790d1e0e4c7f1815d079a1a74174824f124e014c2b0853104f213d42d480cf06020fdc7ea840100bd0de6157868f072e0eca128c2510d0d02ee0fc804d28da0bba05bc0b7250a0abcab9817f01750dc66d3858285a3066401242518b8e0942104c5570e4d078624c80250b9216840f041698b8e1a1a0aed167056504ee1fb81e90c6904a6a21812906e502de2eb817f016e02ee095815c816f0f742eb80bb02a2056405b83a905d20a6437d868302d214e40f993dd09061c641fc40bb82fe175c095815d016e175c17682e907d61a0c0b485cf1ed60dc401240b782761a0434280250bae0bb416d82e905ca0fac0bf84990332173c8d48f792302478c05d81db02b220747f980b728aa034410440bb833202ec24b8b14827705fc2eb812b05da0fac1ee938905a204ec341815c827717342d0813b017e0dc6201859d0982249a168c3dd05321ccc0bf83eb0df60b44341845c85a31ccc63c81778b9e05da0bfc17f0016467c023417f82fe0abc5a882d086633a7c814432588ce1b32187c38b09a10b861ca83f8857f16542e4417f85a20afc94295730c5a05fa168c00b008d0afe00583dd008d02f6384856f01790ace7f191bd0537037c1808a0a80bf2854587823b00bd09e6519827915bd0a6600580c6852f29247b48a54852b0d8c6ce42018162122c10042858c820a12140c2990c3614642ee42798566558418585f883c307840cc9236837f28dc0df8a3a849f1d245c9853282db2dc45198adf02da2ed2002c295000a0a6a124c9271801072681084d2833306640e48c4683b319f401241cb855a52aa0e4c47d090230920ccc47f0902303a0bfc12b050e093a063c047193d01d633d87028063409c9c983f8801b17fc03a400b8016003401884090b5d00c61c3800a801b15c4005c3e7001600c4006864a80630f9c9429573018e327c0058851037203741f39285106a369c06186a700620e4c94c81d90ba200cc381832d0e0a21f442d88771925031e207819880170f9cab983e702fe5044063841728220f9c0bf80c7001505fe1f3957302fe50441f3824902a2103c8af81c903960b4c1ef424f8e0a21f441b885b0b6a19246244249882e05fa0ccc19905aa0f3a0ccc19905c2113a0bfd411054e02fc005415d82fe30a2005cda728220eac14f82af055a1bec0ae800b0e060924956858a8493504414f82a707d1072e220844e83930734209852882ff313c7ae8c90801719f40054179987a11f460e415588fe1204604414f8ce20bba059c50b1f4a41a200bc031093d002e1f3847b002e002c2e4873b0166173a09dc5a1052d005e0e481cb00160f9c2bc814f002e195c2478179074d005e005815507ce4a14143846b0396002c0e483e702aa053c343817f113221946d39391002e119494282d500621bec8c6907907560c9415f80250492148c09d42498e36093a0a7c00b02aa0f9c2bc81c910ca072c37d85a10932194c32b929d0936228c1da818108c204ac33c8279029e28fca1c8a36829f076c217814f04923e3c87d803d0aca45745a993db1ffa1acc15b427983922194005849b08c20554451929d03020ed42ac8579039616840ed842f0df60e7c8c68b5327b621ac17782d124b20cc47ea827915c20a0456c4279829e0adc13c92f9061e3ab215bcf5323e213348f542799f1e09e48e742b39f761b3c7e7429786e228fa0e4c1c90fbe072400583e71b4e0adc31d82970e1e0abc32c429783920de40e4800b07ce54fc6d382b7003e00cc222864508e60abc33c944f03da0acca3682d91ec248648bb91c31fde4674184829688e70f9c2228eae86f31a3ca5f437197da2de41bc8370888b002c41e81c907ce072c2d0868f055e513a0aac1550cd907260e4800b0e762142127c80917390726005883d001652fc0e583e71b4e009400b8eaf0d0e18fc1f381c9049e15342a886ed0dea3d141d7437998062f742b78bf683971a040e5873906f212620e5c1cb0e72002c05985210b95072e1f386fb2756072a059c25702aa02ca220cb490a510fa61c98fe30f3a46f20b6c16d175d0f067bf840f072b04841e743658cd60bba187c4cd1ff509261248a610ada290a0bfc2cf02fd0ace18080cf01be038c220424f8b42072428c854d08e509262b58573148d07866108c2d18a631b4644413ba41a263c7b04051a60618da005c13b00a2002c18783e725160ed2005c00b00a217bc451813b0e720f9c1c4867b03d9072e7578024829f3c7c8c584cd230d0146005813b029e0b8c0289430829f0f9c0a7417584ce10fa0a7c249001604ec15381e1029e1ce437d817508a2086412786810cf60ab416a83650d161b148e682b320f2072a159c49902ba00c426082b286cb461409d42b3924e0092127c6d324d64c1a124c00b0b9d07861c4813a829f0c3c09d40b387d20924229407589f21792005c3e90276002c17383b5034e50c2005c3e902761ce441c830f071219ec2e4824f03c2002c45183af072a07b2005c02502760c3c0cc83ab029e20d439c9195054e02cc48f929705aa0a7c41c85c9049e19ec340838907d2061c35c842f0df611140488b4906e6002c207844109f21c0c43c82b30782249c03a86cb0a9e3d4c7708f831f123e5c7a18f950422) (ReplayFast.packedGroup 6 0x79c157870510fa216c8b182ac855f2b9ca878aee855b001459c950f1f7d05565338155158604dc5ac42a78996399a14cc29916690a9639a841505f6226c2ea82930d4a030c44e42a18b6a303214ccf69168505e6473817884e33124a6d8a6683cf2b0c5ac94d7189105e65778f6915f505b623f802482ab0e8c5ac404d82aa05e2010c679004100a620387e280431a0c0f382a50052013401091890c761a4415084231e2210e40558299065d00860f382a50d221be4026816d004200a437f8399084630ec23393dd21da02ac19781fd021609c416c9360854b008405f81e685374a440004029804205b40f386810e7a00a20cfc7330e4e4fbc31a4021804201343408733053502ee1cc861680431a0c010409f81de027a010c16d03ce02ec0268399004231ec0e9847107fa462417e819f1602160a05dc16d03ce01340028c7b073207448af81d323be108420f93c1003a156474c82470c7a05841f2825901750a66174829885371bfc1cc84232a4e16fc1a883f683cf0a6c00281e70b9a057c9928d3c853f4c8c965429b8d06079c2e4804d07ca39020f3c1e7009a04d4142c005112a2d3476c8c3683cf00140f3417f84ae115a0b6c68302d902861f180a082db19e40b6804d050a05b40bf835b0e0a220c3a88c2b004a3adc64e42998cb20b648bc42858e6a106437f85f106960e244b5419f8bc61c5c2ef417f871205b633c804d02fe05b4348832f07c2103c22781f11efd05b60b680bf02ff05b402685c902fe1a44197844707c2067c2d08b61081e113c5109189110209220cfc40f232105fe026817f0732103ca34824705c2028605082ee82ff0f84026416d809a05fc20783e1232d02861f1844f033e3ce2026c16d0532028402686910df24a3c63d404d853205b4050804d0df21a449478ea703a60a1423891891602126c232844c8533013405f816c82ef10542f58d96809b01340b686910df2181c050404d809a05b4382829910fa1f7478e817701410136002804d169905de12f81f70e7610546cb81cd0bd617ec06186a2809b0a640b680a10d021c1443e8005009a04ac3ee866e809b1cec831804d0d06213c0bb429998f61c1443e816d0142097c3ee8005020e3c74aa5429589c2138c317428583a23a840e9847123121254246831904f30cec7a6426d882a226a0bac25302e9093e348819682db011c0b686911d2a111c1bd86791d52496417783ed0df20014083928f1596428c536416d8d021a0c0b641cb82be064c67a416d808e00140b685a10396041c13682790e1621f441b824f11a22ab2127c7dd17a231320e5c1af049e00940e58573183d093e012856d03974b2c71e83ed264505b600281cb02da31546178acf16ce301423e88ca82db072c023800502da093a13ccc0d29ae2a82136cbe729ae2a620b6c70b10fa1f741d1816d0325093e39d8b43150a2b5459a8b2908fa2d3c0bb88d104ca20ec4a488250ac214520e5c0050396079e7e88b628397011c002806f035e3bf461b41b9820e2a7ca688a44832f1be4947417f8df2181a0b6c3ed04ca3e420b2c4150e6a4c6c7c8415da2764f320accad514ee534450941518e2607f412c873c8273303c04c8af882531c1443e88371ed22a94a7c8a4881bb029478340db89c614ca061c5510a9e1cb205bc55f1d4901ae8d594e70db5017e39a841b21dd016e57f80991829002e2fb8733129206cc317400980d640aa002c17f000a369c1c9800907ba0b3c7e192c716a23db408d829f055a141c1b88c7e80130a6400480050dfa0e4c6d383eb0372030c5d281cb2ae600cc31f832d0565002600282990dfa0e4c6d386fb0012002c17981591876016c5c681d30b16109414f8285017e3104425405b8df6001414c86fd072600246d3800b05e61bdc0a8817f064a16c43de805b054e19e4878805f0cfa19ec0f0405f8cf20c0c61d81db0dfa18345aa873306de164c072824d01ce02940fc832707e600c40cb82d10ed1016e05f86fb0726001437e87bd00660e4c00286fd0e66164c37d938d1b4e19ec61d86791fc61a540f9838d0a59002e005817f0532002402d805f270e037202fc0050cfa223a02dc17f18f1014627285ce806319f42e7400582fe001464f83dd233e18b2002c0b70df60a6451680048013175cab94005853202dc0bf8009000a1a4c06d8c78800b0024002817f03423242004c00b02fe00240dc86fb053202dc349938d0726059402880dc801300141c9817f00620fac1d883af02560a1c6488009189d00c60bf803100160e4c2e6813900bd00c614c83931b4e02dc01883eb01860ec401982b30bee1a7a018c2990e6602dc005817f0726369c094812b0062100c8b3815d05363f8c2bd85f703ae070c34e85cf06e6016c029858f0a5a252427a82291f6609a408586b106021cb40b68401159210d466e81e6825305fc14c80b72ae6014463c9443055a0a7c6d381290b0617dca1a4139806203761368a6b18c62e5c5ab836680bf002c136817f2ae6510c17182df00a23fac50a8a09146629bc5318237052900161579285016e0a643f98005111a02fa002c2af250a03741c980b71b4e0de401882990fe61a0c347864502fe002c1cf82a50272100c260805f000a2f3c174832f015e1a74278902f0e3e177a002cbc1060609b42e9812b0a0a313c2da883f0ffe2d5c8938005049e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2200bc01b002d0a967198ef2854315242a3920e853f172c72042978aa21ad2146c37b05560c72141c3e107820a3420782d905050a361f087ac83cf0f840f34285805e006c15c42838e760f84228427f853a0c9a136c0a701c9092627b824884ab1eec38a414595862d640a28c48849316b47e3923f0bb908e65648145189d08d657c814514f1085e0548110841333d474f830b208507b62e982d120d9015602a917a83d34a04541853083bf1a2c3dd81df1ede0af20efc68b0f76039458d84d0805700ac01a41dd9dee447c5a481bc814f167c34580a709e507661c7926f1fd1072e36b852e805b0bac173831c80330064016849f20ed06e60498ab0830b0ba472040838162519c04181f8815b02b4249417f9fde450c7b04179808e05d6002806a82db17fc84241338a1a0822041c11d209d01ae05c806b010604cc34980b106f63a54a8382870e0e21f408394ff025621a449c818482cb0b948c841599236413c7714133810602fc05c412981ca0e1412a40f7854e39ca041c0b900d6020c058869304be206482a8e948107068405c406b817203dc39a812906f6020c0358159082a05b460c408387da05fa035c08301ee1c2c43e88830ea204a47758133110a215439a80b9082a18940b68c3900d630ca099c37b026602e20acc37b026504a605c80bf0172097c0b280f79856020c0ac870b110a215443d87e711061d4443e882102520c0c2178c9d190e1b6c81586c3282646ac2a48207067203dc1b492d50fa2018c032894f0fda102c1dd416d83a604c45c6816d07f6320c37a88690a1a508a0b6c1d307f20e741414159817204a440c825f0a1e31ea09ed50918a104de99781df03ed020e05c8083026e0e242f6413781720e24041813384be365a041c685027a02e446a86450266194414b81370e0a21ec3f3815908024afc0ac881711aa1a3439c8083240a0b9475340838826174c32284990d1a0e0c39c808307b63d940b6889d04fe09220b6c5a30e8231620acc68d0e720564374871282b31a345b4889b07f20b940f88e94827b02e432281330ca20e0c32781dd0826104437481e9113a1a8c33d87c8826f2df47b48b8282671a14099412982f204a2099c2af285d02e605c80468197542401240b9800a02e40838fd1082a1cd49658625264502f64738b168173032c083407b800a01ec01080b59006041a03dc00500f6041c54f92cb028a302a03dc005020e02d4986828d05224b2c008848508fe11e40b68aab026e04cc4cb899b26461d0c1f280810eb201ec66b40b5808e01b60108217027a02f405a806d02b20fb439a8705110622143a88855017210547b88f9106b608a430985e70e5a1a5c35f8c8e81732aec60e8b0b01323dc405c8d0a82b3085c14f813d804202d40028158817b0fb41bd8f70816b09b41bd82170e6a07b405a805f017a0fb433e91950c4a115c012841d02ea1aa4a8985e70bfe04f460c40bd800a02f4385887d0fba06e205ec1d9016b09b410b8b610e6a00140108239016a1c2c43e87dd037207b401082170e6a09b45b08239016a08d41bd87dd0e6a105422a81cb045202f211cc26d06f6085c5b08005124a2d6c92c84470d0a0bbc01283ed0e1621f43ee8bc5037108d60f6826d042e2d8439a8005004208e405a8234847309b410b8925054a2d6a0f6c26d06f6085c036823903da2a748518a5f07da3dc20f6c1d904da085c5b0873500da008411c8285054202d61bd83ed0d0e02040f6801d01690a869658a5f026e2af2142c239042e09b45b0806d06f624945ad9259088e1a14177802507da1c1443e885b0fba0e8ca878a43026e2a720eccb6b03b109b61368285042e0a840c983ed24c60a3c5768f6924c60a3c38288831ee21d441ad86c315ed09b611c806d04da08e40369263051e3da457942a1850a0fb414c8216847301b40028238853f0fb414cc3891ee10a160c98299050a498ca6d828f14190a667b48285a4c60a3c53990a3141d09b64738aea846b0a641368235165e47d450c42359ed202f411a8a1a84db29f47b48a7a816b0dec1f682ef1786496405a83290e1e465210bc26d042e00847d4426d842e00140108b58842f085c6088f6918a1085e0028128837f21c40df41e78dfe15f20aac08102a9072e53494d1158d064e002810682eb0c4c3104129968e3da459c406d82522064002802100da056650092cb28722cf2036c06d000a04a440c870b10fa1f7441b8159053e06ba0acc19307462d0ca6f8b3482ab04242d24129825201bc1424129825205540ac85c71c810566382887d0042001415781e682ab05540ba83ed00da0084002870b10fa220c3ee88370ea20a142fb8697042e158427686bd0326072c0ac82a101320b2a10bc73b129210f42548695280505d60aa81750bee0a120bac73b224905561f6812980420014382887d0fba079c094831880db0e24010806d298a055410b817504d9085ea62868d0e76227445b858d09121cb4311889a82ab2064382887d0fba216c0028155055a189c1d1406d8d0a0acc1c48217082a01b210bc0210e0a21f441b87dd000a085c50085b507462cf210bc85b004a542410b43198c4e0e8c5a342f38e664382015c02b0aa500362d6800c85c702443c440718aba01c2170c0f322d90abe42d82e122c60aba170cb392a1e0092159c6850e0a21f442d80050042) (ReplayFast.packedGroup 6 0x98c0ce842501ca112c477800b2806171c0dac653036a2fa459586151535067639981b1033a18ba080c5f70e6605b4396812d0dda244c080819d884a112a0c0c1d301c104062fb8733020218ba0b6c6810aae05b4358416f918a17dc2d584fb0966244a0b6c68109560e5c1ab874e82031a0c2e740c78e6a0deca8d40a99d2a1cf204cc13901322cda051c3db0f1a011a04ac3c5030101562cf843e805f2abc55183a702dd00a620984548037006c002802f012a00741cc8fe300521764224402980aa00a434586d90a55025602a87310e72031a017c0050052006c02a8737017e02548be402980aa1a2c05180a90146015439b87311d42006c0178681017e1a2c36c868509a2127c06880330b5a0e3c01440a980ae1b6429740a3800a006c02a87310e7213dc04a8449003a24ac0808fe2805f00bc3fe409580aa1cdc39884491d4213d427b892b22fe0cec1fc405580361a2c04a805503a602a202ac0950d1652fc00d86810746028c02a892b015104061cc80c681531c4c374929880ab006c34080950d1652fc1d186850d1601547be852a81471a2ca5f844924ca177202ac68b0b223df402a8530812b1a040154093833a0e0a03ac7130dd20fda015c68b003600ac04a80930cf61a1403a942b0712203c00c86e914460fdc20881de80eb00ac04980a3008e01d2051c6850cf61a2c1cc80a301522c7421486ff1e221eec3bc40a98cf61a2c00d8095015216542c485990dba1b2c750878d0ed607541ac87ba81531a2c29780a909a1028e1cc868b003602543739071100a17741fb8ec1072a1eec18786e0812b074c051838080eb19ec049801b0d1601d429780950152134438986e70e3902a60808fc4812b1a2c04980750a5e14ac02b82af00361a1433d802b163a00941a7849f002e00cc2d680290bc61c740b685f70fea1d241bb85c90dc22f4c58a8325056e1c942188fa280eb1a1434594bf0036165403a409380561a2ca5f809509ea13dc22485d90152024c00e839b1d9a0c4c1ca822706ee1b842ca87bb084a48fa054c449012a1a2c37783ff044e1c8c1bb867b072a1b842ca923e81271a2c01594bf08921764051867b0125028e37483fc8127190c34594bf089211bc00d942b0dee0e6402380930bee327a049c0470d0a01d62e48dd1020e2c541478c90805700ac34580751f3213d4049801b0e261ba47f183f91abe0bfc3dd80a30e4a1702051c68b0056006c03a87131f3213d43748fe305fe024c6af87bb0d1621bc2e040758bb21c4c37d844880571a2c38980930d161b9c37486e3100a177401580750a5d00ae37385dd100a1b8c3748093005601d62ca87bb0b2648fa015c6e70e3a006c34584d10a56033c0518301006633a200dc68b0056006c407807524062f3c328837f03820cbc19480a905f600043dd86e08383006c34580750e26480c5e78651101e00ac0e082fb06360a920e0c37f0dd21944345832b07ee02a411f86e10b121e341ed8427018d01d61bf8074830b2f5c645823715a101d639c87310e6e3a84386801b039602bc0c280b100ea1f0400280a905ce075c407826f053a1a141728a870b92070414f407580361cc439b8ea10e1a072c057818503ae02c44078739015209bc34582fd05f60fcc1fa8317006a1eec7e3902308ce001446980750b92390416d82ed07ca0f2c9928e64830b178c37a8f4d0b05006e015868b0bb213d400d8255030a1c4a12ac6e906fe357c1fc83fd058202a42cc82b4830b0dfc00d84f7012a1a2c14e832f108e02bc0c2401b805613dc27a85d9012a1a2c017801b073a13c46af83fd05820aa417d80a9065e095413387310e6e45fa133d2030d0a3df2015c2671eaa53cc2ee86e70b5a072c057802a8397203c345852f03960de43dd42b58d160cac197871505fa1402133c0050891037634681d3025e229c20487310dd20dfc8f78fc1171a109c3d180dd0dc1094e133825300be2d5407242a3944a1f92124c02d054507ce37c868f0c0e3dfc20781d503e61274247824883e71a3c15a80af1d29056e34786f9005a02fc3038047073231748af411d846e4c9c3858401168a2212029c053023a07cc0ad43a7956a12bc54d43a38066007c15c424d849a0e5e2fb812d06ae12a21cac55d0e4a3f221c9c7ab114a1f421c7c60b0c050e2e33d84a2834f19ec4b1404f809e069c002815a870f157407241738eae20040b941838506060a1c1c11b209d0aae03082070a763f843ad933e854b1eec29742a385560082146c9fd16c900b61c182a5005a519c332811d01221be414682a3091e43c41fa87bc851b00b4a338665023a02441c3844309720a321c3c02d03a61992152c383005a19940489467023a1bac43682ab051b4624247818585fa00d2016c28d005a0612146c2ab111906160c28259030e02c40ed83030d06172476e418585560a3437c831d271618ac0c2428d8d020a3478185d32b46195c0c2831c851b0a3434182a483430bf40d043838556051a1bcc2fb06550dce3498385015a10da1b8c3851dd90dbe07893a486cf195c24c433f8a9e1dba198c6750e0d08261048330865b022c19f4325a2b23c2c266915c80d72e6c0358b90846b08d456b42a3856a0a8c01a4319822a2302189c33b07fd0b2e033808d0a7e1dc215ec33520950ace36492ae855f023c04a852e855b509407a42a78f7a)) (q (ReplayFast.packedGroup 6 0x4940028799010a006a044c08d010e5122042c9f302ea022404390b711e607ac083401b8e7227cc0428089011a021c04589231326006ca0d88ed03a60794a158cf91f821ba46c48d7d0aaa2e343c280a306363a9a092c9f313720f540ba41238d0227ba08fc95f13e6047c0ba8123024a093c4ec412593e605d44f18005126a1be44f9817502460c0c43e86ad104202340438125005a181c4e6940d1305049643e87990112021c0f588f2824727cc0ba887d0f8e021c04589d91216001418882870042266c04489bf0f3227cc04381072836056c479411f92be02140b189f8821b1c2c4f9410b87f6109407241098d7a0bc4308410591ce064a080c00516c503d669c8d2d0d76350a077c41107221152070c68b263903666408a6509ce2afa01ac279006903461258454815f34bc38940a184360e1a04fc21b1d8d01a609280690ded027624c849f00ae0a2a032c06512a102661a0820f07724df4161409598a2002c61b407f8dfe229c21185111ece088414d872880ef081c2a4878280e300141f7406fa87e02fa036c0ef291101a6091809480b7171c03b4055807a4ce2028c25f00e1013e01e809d05790126a6b8c3e80631cd4589845504361b1a017c7130262074ca1e878707f5007e1bd81b91efe51a41ea840f16c20f8417d919708a2113c74a873b03e203fc10a826b0142327c03680af003e0e140179023093900be0028c511dfa041a00fc3e10d5e3dfc2e4868703e60b740ee400b80de002c09a80468017002c00f850500aa013c002802f0b721aac2fb8733238e20c45aa88c50c1a2c74072838d12921d2c1498105144a173c82f8eb920b6131c119906e801700bc4188031003e00bc2dc86ab0e662314028800a803f015402780050bee1ccc01791c7080220c42dc86ab16aa1e5c03788c5032204d410f83f3008e03940248f55003e17748b085ad00b61584314823d020604242e781b704fe040202dc01f118a00bc5aa85b90d5617dc39991c70322087c072804900de015409a804707e6013c00288310c1a25243a58293020a28941f782a30b9e416475c9045208e416c2638233060e027a00fc02f16aa17dc3998191238e1bf402a813500de087c46285b90d560394024804707e613141f8804f000a13f469d85db0066007c02d89490e9628949ca8d2e80b71be4388823d02060b441958d331c32343c15c8a1f04690156027802f16aa1bf4462824d2a95013e0178679000a01540af805b00aa00bc41886fd0a12013c37386f51a2a0a9a02dc0550bee00142f081d302bd01562fb811f000a00bc2dc86ab0e66471c4188b550f2e23140d5894900aa17842ee821f07e61b9c07284ff0206074c253832705ed015601788310356252446287330b721aac37e804f0dce1bd41538051963a0e32027c005005e16e435585f70e66471c4628913043e0e3441480d88093042c0878948805f1ccc58e8049009e2524462805500fe2314024804f129201a402885c701a203d403785f7021a038437686ff0bba244ca37868709fe171c0028733005e0b9c08481550f62146432c402f8956061c0db82e505b600bc32c86b10a3241aa017c51b0ac211d428b87b100f6039c64c805b005e2a6a02dc07b064e016c0c0823515220a345d78e9b01320d8c1908fd680b701ec1938cf50412016c09c815715c90386027894901ea0382086c04f129203d437580e080930124028c04f129201440344049809e0344aa585f7000a034402780690b8e1ccc396804900de04b4376891307e6087ca3785dd08021bbc4a48561084a04ec281851b021e04240db86870906011c080405b80b62ad2080c2e50302082458a40f58bee152c2a8818881a3013c4a480690bee03447d0858701c21bb4371828081c30e5c358812c81a301fc027894901c204b42a880d1032103864a485f70dda177400280d9950e3d22068c04f0bee1ccc3958397025a087c17186b080ff102403f40cf8df21a1a03fc1d3009e25240968551072e17dc0cf85f71f420642027c8c50bee1ccc03f804f04ba07bc48985e10dda0e5c099824c809f01fc00285f7023e013c3998b1d01a21bb42ee8913019e057c317895b0352112c212872d02020d5425382ee819f01fc00280ce81a301fc00280f5019f06ac0af407f8bee1ccc7b3807f019e034406c807e819f00142fb80cf0259036610c800500de011c46285f70d4a09cc3a583ef144a34bc15940d1800a01fc2fb84a9019f1bb422485dc80ff17dc067807e8173289405c8a00819f03840b785f7043205a406780d101ce098c12e810d020a03fc7aa817d0d6204b4376891307e617dc09686ed0bba11a43e9806f000a0fbc306804705462894043905b208a411c804905f20ae418429e8333042203620b4c21901c201bc46285f702d213ec1ab816c82d30864070842502d10606548828d10e608d20b4c12d0dda244c03788c50e6603944778169030105be03788c50e66042c080821905620d240b7812d0dda1024477816904d105be10c806f118a17dc0b6c7210aae1d0412882688203042c2fb873309521cb4376834b0bba155c0b740e18d021be4114806f0bee1ccc08082ad0bc2177431481c30dda16b41cb812d06fa074c38980470d62038400285c7036606c40da4101845201bc46285f70e6605b4096872d000a11a437682191226070c023810104b2) (q (ReplayFast.packedGroup 6 0x40dc2ea8005085e4d5c04f826b005a057c51280e701fe3af480890511d8a41fc031820f066e08cc20587ef0fe21d6c3eb812322a6159c1b6402983121cd404880290496107422982e901a100a60158029017e0242015c031005200ac18a4031806200a4048802b0e6a10543fd80c3013100c6014802b0e6a10540638609005600a420a809101de031c12d822902ea1cd4371925f0e0a221481b88550062319c638902b182d00c621f889c8053024412f87350052024420a825f11721cd432780310bf60212077c70711061d442f88697083200ac39a83e102c62da4228835b0d7e2702048c02b01220306263808a813b3df404e409181de030437e802b01f20ba404840f98c3a0302077c0c101de01ec172861c81df3b0c0608b5504a6017c179817680bf2d5402f86fd0b2e0e342fe8490818303041f08175005631ba060c2990d0d00c62f58454805706240058735082a00c405f80ef1a061cb41a8941500f600ac06040ef801603bc0c484151e6e058c0ba8735000a179c2ff80d906ea1154382822910fa1f740ce40ef8c0207547a540d987da065c2ea8f908063105439a837b08aa08a479b816302ea002c0c48625000a1c1443e87dd006203643964031882a1cd41bd845501f2189479b81630792062400580050062067ca1180ef251a0a4c358816516b5067e0ba870510fa1f7411480d98bce0672018c189082a1cd43128f3702c605d4005837b104600c42f380d8833b4c840838a5d138e30fa0cbc3ed06ea3dc20c8c6830b9106260cb868f0caa008205ecb63017a324a0c0c2cf10c61b0200dc01b072505f600d836e80ab006c02a416f803642c20b6c01b0a2505a600d892c82af006c4564155803622920a5c01b0f05052600d88a08277006c8ba413980364ce209ac01b102504ce00d959c8007006c0014131803654d2096c01b2969049600d881e8247006c3b9411f8036215a08ac01b0ee1043e00d888a821b006c969408d80362222045c08b011903e62ea8d9681d700e43d440df969e2c1c4738c70811b00943428c76811719dc63d808b011a31e205dc7330dfe108c7b380bb2a4e17ec77d408d98de00940c98179011a028e60c8f69186d023628882fb05fa229c1cc8423206e00140468b4b25960f9499240998dde288c59386fd082a1cd4358872d1abe2eda048c4150e6a18246cb408d9876073c1b9408b81162fc43418b0903263d5c639408b98f6022c0c98b0511ce009404686970d062eec1b18630811b023421185112a4e1a0c39988e70d722eec6338363292a4b2c4e78667025608dc52c8ab707ca21a40ec8e12811b239c3418bbb170e006c1b188e7136a4c3429392cb0e0e18c42bf8289068a1014095887d110e14f43e387ff139e08a407c877526660be4a0e809703c607f455b408b832600943418c7b011631cc581930d0e0e0a2443e8c7b011a296447c8c34811b0fb472084151f223dc40d182d91c5e356c04c8dde8117079c0ba8f57161102260448309061637e2044cdb9060e36ea043c70d08aa4e5203bc6690d0d01a652683ad136501060c7804080cb06949ca8068808301dc10381e301d63fdc3ae87a70482183c3ab87ed0f7e0104996842f0eb608b41818061038a02249f38065011602340518d830122091c04340918fda0d04190840d0122355a051c7ed0da2362c16b8ded06820c8420680a301230edca37408d840e03ac0f1822d1fee1d5c020932d085e1d743d382410c1e01dc0e2808927ce01941818e3d0da2384a045c303011a1b440458e3c811b37ec19e9155081a0be42a283b704ea09ec70e8673010d022e18186d11c0a0c2416f8dcc80cb1efc1818e491c5a36440328e0f06120cf46eb82f905a609ec6fb406580360244744810f068e0b5c6fb8065064214d4051821d01c9022600d81c500ee078c7fb875d0f4e081c07582410eae1df4116830300824cb4045830b060e0d7499c85e920fa023406f8089125236441f98e5a811338047048d7f0112354a06fcdd11b8635e40448d4a811b39246df89291bf9022e03b820703c603ac7fb875d0f4e0904307822d00824cb42178303011638f470986d11c91022e10381e301d63fdc3ae87a7048208b4020932d08661fe442187e90fee20dc3e381c500ee183c3ac8765095a1dec3ab884525ce1df421783030116023408680df1ca61b4472d410d8036078c0208115029605249d685b308ee52d206fc01b06060efc96b830d058e4f5406285f30b8612bc25891190226028c1e39160814735d43688d6a811b385c6c190bd07e637ea045c303077a0c6404382d71c4e355c70b8d8301130f1c0d282232039021e6ee8ded0da237da03bc01b040e078c0758ff70eae1df4020932d0eb601842a4832d00ee40d41a1834508661fe43f481c5077a0c6404380891be2378c6a781a526050226044808b05ae37ea045c3f305ae360a044c2d71c2d021e7178dfd07e63612042c72d09fe18d2014c0df0826073401481f703f2224ca5483fa805b0e44130401b805a006c4c1810d10fa2084044899a803727e400d89cd001626fa00dc9f3003600b4002810711ce242c04288f30f36501a042c9f300364c3414394950c0a4b2a016c9f913b21be4086887d10421f1c3cc801b010e022c091941d12161ab49c689cd280e504c479802d1305006e4f9870712be21f408f812313de) (ReplayFast.packedGroup 6 0x444c81a88151a4d01d627280991b7603cc338814f1b6e01cc6a48321031a061c9e28d9280e706942e7404b8352008a021c4c70cb602646758e251ce6138401e80f31cce01e422d8757100e4b9c25b85471d1e19ac6f782772a59001e0598043010a001c38680b301321be434384dd09ca131c14a8633009633ac72a80731ba638a473b833700ea07fc107820b047a35c46c7946f02420b3404f4075813238a407980790eb604d416585471cfe3a4425582e11c1501ce04c82131c4a39cc07983370a8a04d2003c04300e6419467580b30b42138402584dd20ca1c34371872b0f9e0a5c2638075112e030472a8e8f068a001c06482db1c8501d62d086e70dc64194059870d0e561ba42ee807501e602ec16d83f70dc649640dd82470dd21b8c1e980990e220cbca998fe51ded01d604c8e2480e702cc04c86f90e2201d4197832902061494343870d0dc6010c395807301660264263858509ba139467580a3017603cc0638e2a81470d3492c82db02f606ea03ac70d0dc6010c39580b30e22029c03a90ab019e131c27084dd09ca012c67580991c4a03cc72a8e8f066e032407982470145032610985490269001e06080790eae1d6c72a80071cee379c2a48124800f01842a38007023e084c6f940c78132386470d8dbb002a376a060c09901e603a468340bb898e01cc26e84e51d1e39cc0038dee814f1be42c28686810b1c4406480d7006216a42d384e120ed00c637c87110df600c2021c0b30df21b8c38687110df6153c02180c901a603542df84b5006300c4042807b13e9010e05980bb00961be434384c709ba139402180c1014d030e1478b1e8183373c6758e551ce636bc0798337040a01e409a875f0a8e14fc3ec8e8f1cfa13542558e06814f02642728e2480871be434384e50132389437c868709ca137473980b30176010c025c0a719b6012c66540438df21a1c27280b31b9e098431187cf0a0a1be434384e5098e010c060889719d639f4079817300f1030637c868709ca346a021c6f90d0e131c02187670eb6271465140bb8df2138434340b7830e02640d681a5197a34b46948d3112023482059c2e505aa02dc7188cd500c2026470880f30df21bec6ef833509c201741b380bb1efa38d4282851701660e8c71c80391c7e0c0c29f916902ba1ecc6cf822b045e121a05bccd5007e02dc72380991c220b546ef80bb09ba38fc94085c90b9e38e430d8629030e150c7218d9f040e055a05dc0991c2203cc72386f90dca1b8c7a28e35098e001a05bc07719aa38d42658025016b139471f40778df2137403b40b39c62149468440a7807e00f46e240a39d2237cc0038e76813f1b8c374936707a102661748cac812b535c525409182921d5a03fcd5919aa06346cf40638a8640d2028cccd19be197467940499c76133471a402d81da0c2c1b4402b80560044627402b800a041c00e8011800a00ac048806300560254082802d0e0e21f442d800500fe2ae4a72801111ea29d4453851105f60a1c54f847509020754349802510ea04a2015c063155600b438388870ffe00a40288005175a30fc11b8435080210ec44288551106217c024802b01323134625839922e2198415d81af21464d845274099805201445d68c3f00561cc408e409580c6001405a8707110a2154031805100521a0404a8c3f175a313455582370d063c9c5f240958d02018c04a8ac7000a018c04a81af29b6281401683e500a206447204095800a0246a6b810681170b6c71f40498cf2018c33e80250e0e221442a808b03262afc0148051000a018c015804929ae2eb411b811d0c321cc4048408b805a014433e8025005200ac04a8c3f175a022c04c811d0e62313204cc0630cf62ab204ac70710fa19f4065408b80a21c1c442885511061d4443e8423011502462b98ac080ff4c340834063805a01fc124806280ff1cbc03f80a318dd01fe028806300fe144417e88690e5e229c0e7839918763c442118707110a2154441875110fa0dcc012809118ee022e0159509011630fa048c72f18dd022e2b9810880ff018c02880290e62037403f4063817e0146005808b00c60144016809100a202ea048c3e5098e1ccc2418f6d0d0d0216a5c8b2c80c700b42118399114e1ccc7b385e700161c1c43e883700c6021402880050116037c61c88d1285a306a042c02b0e661c1c43d8841001600a443f808b17624b240c08bbc80c7022c57888d11d2e2ba4a168b0280a300b4383887d00c63c44214842b0056451c340805100160f0c07281950016029a031c429085600ac8a3868100a2002c03188dd04da0f0a031c85b186a022ca878c0680a302540058ab9000a002ca6b8b4c806300642c782ae80571bfc015802d8052011a015cc4f18f2064c204801d84725332004c02b04fa00a420a9037005600b439a826504ae15d411480050dde288c94a83ed123e0364312946f1ee202dc07180c30bfe4734180872d003a1a5c46982eb037a17242718c85001230b408389fd016500260048c28805700ac005802d805231e2015c029082a1cd4015872d1d26340c41186ed0dc61adc01880bf0bba1fec127802c8063105439a802b0e5a340c1a8882300520014946815f144a1ac4340868503d900ae1418029082a1cd401580bf0ff6014439486ef08124a540f8886b005b03040f0402b8f8a00a453585cd082a)))) (q (q (ReplayFast.packedGroup 6 0xe603c87590eca1d5c97380990df6057c0ed8039103a026c044806d00b312ac6e440398df6057c0fa8cff04ee013c1db8071087a022a01bc0990006328c872805d00ea017c37c86fb020e016401b82ef050e377c0358187007201943d4406b813243e46cf80930df6028c083403780b21bec08380990006328c872805d00ea017c37c870d006e0cd403b842f07c20fb422a836d00d610043ea875b249e01e401d803f074a1f6c3f383bf2682364c6918da11236057c0348083094101de03a800300be01746518059006e1bec0838077272a0edc027809f0126028e5ea8bad14621c1c09f8ede813f0b946c940938df6041c04980110ea63152049ca6b0476322463e800b194101de04c80031946439403a805f00ba016401b8335030e01f43af87d906d601dc37d81070132000c65190e500ea017c02e8059006e0cd40c3807d0ebe1f64049836a80731bec083833500fa1d7c3ec836b0df200fc01e83a10fc221343268c950022325a01bc09921ca37ac6ca8039013e00ec01b8d29035a37ba04fc0790eae1d7c3b0877d0fb220cc3d587b51bc237cc04f83e50f4637d419c853d116a209c1188134813f1bec0839395076e0f1c6a6818d0f424b2c53540399b2a0264386842f07da11547ff803700f21d7c3b087d910660db441387b5018a37d46f98581047e1c9430680cc806f1be437d8037007600fc01c803d1a5237946808db702c2057c02980690cca4dca045c6fb02be1ee40fa8cf705863432011c6fb1a02008c694405980b2328c02e807500be022c04f804b0f5232a2025c6fb007600e401e8d27009633fa04fc0770df6041c049c6f90022239c64b408b85ca016203fc0392796271203bc6f9192a1bec7ab810680b31bec08380990006328c872805d00ea017c37c82ef050e377c19a8059030e01f43af87d906d601969868f571929016637d81070e1a1c4402c80af200e004403240598df21bec02c816102be0a140fa830301d63422032ca71027e315202ecca3000632c4263807500be1be426784cd00ca37946f384991512017426c85051a0236dc6fa83390d761d32032c4cd099e01941728e3100ba38d2032c075066a133c263805f0006026437c82ef0d0e01940188dc51b9e118454484d909ae01cc7d68cff1baa374c6a48d270a7a084488940658cb61334267809921ca131c16292e70eae4cf40c380650b9e399a032c18700ca173c73940658df21264388806480eb02646554065951207a202fc2db1959010e37c86fb01862f22018d1391b9500566ea8dc12766374a003c0990112341c67f83051a09000e00184e519d6000c26380070166373c27084dd1cce010c00a808b1bdd005601e80991c4a1dfc3ab88071ce6116c3ad80f300c20cd40278015025a0edc747811327663a2c2a29161022a4ef40b88d6c80270b846ec400399661be43438003002601d42f380071946027c05980990cb600c487c82ef1b7a367c708814f1c8e445c1a9803d01e2081c19c82a1028201fc09c4031813e026416d8073006236ec6cd8e2b1bb635542a490a5011900c603080f30062364c6ea8db71a92081c2a4814b026206349a340318062152465b403181e600c46ca8d45042204ca018c0f3040e04cc6fa8d4d06720232001c01300ea001c65180b3013215449d183650aa24e8c04f86f90df601dc33585c90062000c0d29393026e02e465240038aa24e8c32d8357013e026437485cf030e1a6c216889107e607fc42e805f0006371c6d28de71cda15040b6400381e615140018d4902663532001c5450b7a000c6f481191af5017e04c8e1b1aaa360408c8e1e802701d42f380b301321be4371870d0e4e004c343836500630f942e7401380ea179c371870d0e4e15446518025000e02cc04c86f90dd21a1c03b866b06ca17240098e1b0996386424c8597084d004e37185c90062196c04f80250df21b9407980931b26371c6db82070996151419a8dc5002612642de805f00ca3522049c0f30bce1b8c38687270aa200440128093020616942488525272a061c7a0875725ce028c16284cb1bc9024e04c8711065e2c541858d0119fa344419a8277040e1514087407585ea32d2003c0071945010616d8cd4800f32cc27280411966001c32d80b300ea024c04f85c90c1a186c05381b70b9d029e04c870d08aa1b8c37482db07b24e540c380b7014e03cc7a087570eba4b9c3d382c51be636546f082130489029e04c8e151b36376c1648d548147026470d82c51bcd027e31485c88127024c3149272812704ac04c86e30dd2024c338814f07b202dc0434093813200942e78187035a0d9404984cb1c69024e04c809f1c36024c72e409f8132027c70a8d9b1c5635542a383450119027e0308f410eae024c7258da11cd6151c0aa40938df21bec24c80170a4a41240ed8f410eb21d9401e93771a1a4f9c67e4075996601d42e740858132386c7268da501fa344203ac025008200f4659800701660264374818710c606940d1814f06ca01d471a84cb1c9638647358da1040a05ba03ac70d0dc61ca437c86e70932005c28b882b0bba31ea020ccb3000e02cc04c86f90df636ec6e084e5066e009403a8dc70996371424c80170a2e14946e48cff0a7e02146a480931a4e01040c381a3206a08146c940418ba64cc43148dd30082364a042c0991b760cdc37c86fb041e) (ReplayFast.packedGroup 6 0x3d0201ccdab0132388401186f908c6404c7d68f7d1a2e044469c8dcb047e063c0f188ab1ca100b601284cd0b9200ae01180030dce3a142a785950a2e0e3c00186cb0b32008c2a786e30dd21c3421387288047000c37c86e30e1a1b9c011802b006e009401c802d007a03dc24c85170a4a14142ee8e731cfa346c2a2845f0d961c9c63a8c7f020a0f5c3cf403d804600dc01dc1a7000500b601b86f9005a008c00182bf093100b6011802d006e4f1c01c80250056000c04c86fb0076132c01e858d007e36946cd807301e61b2c6a28db504220ce42a482e51b2601540c3818b097e246c691403f807e009426586f90b2a0664020858d0c1a4f1c35c86fb0d9601140218187031e0b9403d81db0486012403984bf12363482024cd65026e3932021c2070df200940cc860d0996018437d80431cf2359419c8549034a05f408381bf01290116365803f004a132c2ca8041040e03c42cf860d00c206340218e790b9e0ce42a481ad00aa05f469a8dc703b6078c7b98d10808700fc02185490a820e2c7414043840e055c021833905b637d2021c20701e204e2020c20701e2026436580731c5635542a4818d0272026485282db1bb500f601b85c880770afc01d803d0a823d3c730403da78e368401e86cb1cd500f60398d61031a081c04c8e1901e60ce402a82e51b8900ee9e38da1040e026470c80611cba1b2c2a28e6b02961e0401d8d610b9e16f40c681ad1ff234ca01dc1a523c100e601b802d0056008c00180391ae201cc74540399d164f1c6d9818d0406026471486cb1d220ce40798025007239a401f84cb027239dc2a1838b1cfd00e604c8e2906721be424c85170a4a39fc0318d1c806f1a14001402d804602d4015802300061be40128e3f0b9216542c684991c62132c71a867b27b100ae6758cef005633041088023000647840c3802d098e136c26f8cdf19b616f42a293bd101a4a1c7fc8aa9197900b666085c9006e337c2de802d19a900de00185c90b2a1be424c8cdb05a200942b084a5039100ae011800300564784675402d99be1514033809919a6000c37c859b0b2a18a424c8cc719b6081c22d86cb19e6052c40584bb05b60142015ccd5034a33aa011c00301321c3438886e10d0a00948b7802b009244042e7870d004500ae00186850e1a33ac66a85cf004717240d98634802b397473184cd19b5004e19a80411999001e04c90e501f6334a001c007195a000c0d98cb280070174651809900064394003818700fa1d7c3ec8cad07da0f9403a805f0026008c00a802b06d20cd4654402b8df2010c08280111795008e0018cb100ea00dc35d800300ba00940038ca3013243940c3807d00c21d5c33e835f194e10c40a48cb7195e4ecc65a40158df62eb400a8ee9163d005637c801102f22f2a009ccad05ca000c02e8025000e328c65683ed07ca00dc03a805f0cfa004c6538047004a00ac00a802280571c349b840238056061200ac6bb02560264872818700fa1d5c0ed81f70ac600541f98de11b82396419a84ab1c9e14dc046946f1ab9005635d80151bea37846ec93b3055637ca00ac6bb00c20cd40a4802305c20052011cdff1c1a4ecc7054013800632c2003ccad1946001c00982e5194e1be40c78a6b00221c1c43e885b14ce29ac00886fb020e0264473862714aa285ca72831d1491004e65682e5000e32b401b800319460174012807500be19f465480130132439403086fb066a008c0af80f51a46349c927804f0eae0edc0a48087276634fa011c33500261aec04c90e5004a1be437186e90e1a1c4437d80231b263754693802d08aa021c6e083d90862046c0938161209e02b47d78ba724c62eaa016cd9300c204dc9d98d491ba602449a0402383b60cd403080990df6493c027881d0eae1d743af83b70f4e1f640388087085e04dc1b4830500463a8c6da8cfd1b3212ac9d98da91b6652cc691805302cd008e6a28d7302924ecc6b8401381321bec6f58dab1a72372c0af803d009e076c1db8071010e10bc09b89551ad1001e6568ca300ba01d402f80030df6001c6f580231a72057c00981db03ea372c40e8d16804701d4001805f000e37ac65680991946439402e86f90df600ec03c875705ca4b9c6e5804f076e01c405c843d0496394423681831ad1004e04c90e50df21bec0af806903b607d4181807f1a2d001e02e80250cfa01d401b86bb195a02640018ca321ca018402e805f05ca012c03c875725ce001c6fa8dd5066a013c1db8071087a396409d846d1d2235cc10d8182800f026487280790eb21d943ab878f0df6001c6db8013004634a49bb81db02bd004e6db88b3005a076c9bb8d0101fe07c46bd811700260d440508df3041a071a016c6fb144a0cc450140078132439403c875f0fb21d5c03086f90df60cd401c8007005a33fc693805901fe023c973878f03b607c46bb8117008a36e41a884ab014237246e9820d2965011696b93c3076e370421e8070805b0cd4973809921ca018402783b700e23ffc217843d06d20c0c182802d04b6092c0228dff027611b470582251aa101161a8800101ca14d408f8caf0276082c68e81f11b1d00b637c87110df602e467a8d2b01fe47342558044800f0cd403c875f0fb21d643b28007009e00b41db842f00e1001e37c86fb1a4e001c0ed80599402498c5124007812e026c0368059000d)) (q (ReplayFast.packedGroup 5 0x30aa009c01118a1003e008800f004a1c1c09e887c801f1a140158179001e3c3400f400f8046003c01784c7032605e4383887d0a0a0f9404080310916147c5a0958d00260a4430685c71ec24864599882e806300bc015805b0027004439e80130055008e0178187098e05e401586930a0a0c0c1f2808102fe139406d400f805e00440c9870710fa00ac018816b28ce095c0588693001e008a018c02b0022064c383887d016200bc44387ff106e1a4c095814d02a653fc143831d06b600c40098033015202c40fc86930b1e4fa4100892b0a5d00ce14381470b22068421b40318452095c21d85b5175900be0c9839f02f21c1c43e802b0d2600b40588b2d005e04aca7f8287028e0c7417d80312a66199421082b106e213d40034031839e074c0ac402fa87e001a016c02d0e0e21f4aa48192805b00440c9839f0c4d00ae002801114b500a62b78dad1c7a06cc7434001800200ba011c00102a1006e000812e8033000436f401780021c4a00ac015008d000e0088003002209c200ac02902ea324a003c00718f1004e000925e800f004463d4003800a2d62000ccad05da00dc00a8ceb0046006466f80250002336c26482f519cd000600a8ceb00461be400b80011982452c99840018df2126400a8ceb0032337c033809919a6000c3868711003600ac292805720261b84673849f000e425c0098ccb19c614dc04c8cd30046000c35c8001005a333c85683950fb205a466c402d80660d4418040018046000c35c80990e220c0c43a8329021a07fc000402b802a1be424c85050132334c00186b9197200ac67983390e9a425c665402b99721be424c85050132334c00186b90e221b2c29784631efa0274665874d066a0ccc6668247199d006e33d80028033008c00180990e1a1c442e4861b0035005600a8019000602643868711003745bc37040198076005601280230bce1be400c849901ee005426784cb033239c430d92a10099005601286f90932005200cc0250046006407b801b099e132c17a8e708037009400ac0f700460bd400a40198a0a008c04c86f90df6006c7398e1b0032186c29285d31a22061c0ae8303061641046e340198b92000c04c870d0e221b8437c8019004a008c30f8da5005639b423190131f5a3df40888d111a6a00c411f81e3010900ae3068e71000602643888e1b01e61be428286b909d614dc93a91e5105a116436a401b8df2005c388801900c20094011800301321c34266802b005a165430f80e11b5600e48f28e7b08b214fc00d8dcb007a061c0c693311ad1006e0198dab0132388401180030d721be437d88b1042e006c11f8e50807b026471085050286) (q (ReplayFast.packedGroup 3 0x2408340018006074c0028107000207ec004c12b299a313a000c00313ea002c05f8017163a00640e8800f0452074c0048c29190a07d4052831f00023c5c3508425067e00a2007c1d3238207e401a80a5063e0034085400980120c8c0fc40038042000c12480110059000e008800f000500460088021002a004c00f94d704922b2a00ac013004650e40958025002a004c011943902561c1c44387ff0022003c12b8c7b0eaa2f2a012c0112a9631ea011c023002500860098025003e0044003802b0042056c67d402b850e4c3400f40258022001405e4023a8720044002800f0289007e0088100801f0044009800f1ed2) (ReplayFast.packedGroup 2 0x6327c0018c4f000a041c00e8007000627d400581d3017e006c64d8001001219948e081f903a200d401380a5001a180438f90d501c900260018005020e002c05f801b193632140e989f504520024a1e806f189e02ac61481d106c200d4535800d033600a2004c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36366 : (runProg 6 (evenMask 217) (s36366,get4 s36366 0) p36366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 34] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6631 := (m.poolC false [34, 36] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6663 := (m.poolC false [36, 46] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h61 h64 h84 h93 h94 h106 h107 h110 h116 h117 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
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
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s36366 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7038,(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z4745,(R Z7743 u28 28),(R u7 Z707 7)⟩,⟨Z1553,(R (R (R Z5704 u53 53) u63 63) u117 117),Z1553,Z1553⟩,⟨Z2443,(R u61 Z6459 61),Z2443,Z2443⟩⟩,⟨⟨(R u84 Z187 84),Z3861,Z7164,(R u84 Z187 84)⟩,⟨(R u65 Z854 65),Z4947,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R (R Z5839 u53 53) u117 117),Z1726,Z1726⟩,⟨(R u116 (R u84 Z2705 84) 116),(R u61 Z6663 61),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4214 u106 106),(R Z7289 u44 44),(R u71 Z363 71)⟩,⟨(R Z1072 u117 117),(R Z5285 u45 45),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1922 u117 117),Z6050,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3059 121),Z6784,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4538 u53 53) u117 117),(R Z7542 u44 44),(R Z543 u107 107)⟩,⟨Z1222,(R (R Z5471 u106 106) u124 124),Z1222,Z1222⟩,⟨Z2055,Z6250,Z2055,Z2055⟩,⟨Z3425,Z6864,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3672,Z7077,(R u65 Z24 65)⟩,⟨(R u71 Z746 71),(R (R Z4795 u53 53) u117 117),Z7769,(R u71 Z746 71)⟩,⟨(R u93 Z1591 93),(R Z5736 u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2488,Z6514,Z2488,Z2488⟩⟩,⟨⟨Z272,(R Z3939 u107 107),Z7197,Z272⟩,⟨(R u84 Z894 84),Z5009,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1763 u106 106),(R (R Z5872 u63 63) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2850 u63 63),Z6720,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4290,Z7400,(R u65 Z424 65)⟩,⟨Z1114,(R Z5353 u106 106),Z1114,Z1114⟩,⟨Z1960,Z6102,Z1960,Z1960⟩,⟨Z3255,Z6806,Z3255,Z3255⟩⟩,⟨⟨Z578,(R (R Z4582 u106 106) u124 124),Z7598,Z578⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5595,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2077,Z6318,Z2077,Z2077⟩,⟨Z3469,Z6893,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7106,(R u1 Z40 1)⟩,⟨Z780,(R Z4849 u106 106),(R Z7819 u44 44),Z780⟩,⟨Z1640,(R (R Z5772 u106 106) u124 124),Z1640,Z1640⟩,⟨(R u121 Z2548 121),(R u61 (R (R Z6555 u28 28) u44 44) 61),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4006,Z7222,(R u7 Z314 7)⟩,⟨Z935,Z5044,Z935,Z935⟩,⟨(R Z1815 u107 107),Z5962,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6742,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z457,Z4342,Z7441,Z457⟩,⟨(R u7 Z1146 7),(R (R (R Z5378 u53 53) u106 106) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R u61 Z6159 61),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,Z6824,Z3318,Z3318⟩⟩,⟨⟨Z598,(R Z4640 u45 45),(R Z7645 u28 28),Z598⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5630 u45 45) u124 124),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2212 u41 41) u44 44) u59 59),Z6366,(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R (R Z2212 u41 41) u44 44) u59 59)⟩,⟨Z3519,Z6932,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,(R Z7136 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z801,Z4886,Z801,Z801⟩,⟨(R u65 Z1689 65),(R (R (R Z5811 u53 53) u107 107) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6606,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z331 71),Z4070,Z7258,(R u71 Z331 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5249 u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1856 116),(R u61 Z6003 61),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2928,(R Z6760 u44 44),Z2928,Z2928⟩⟩,⟨⟨(R Z490 u106 106),(R Z4462 u124 124),(R Z7483 u44 44),(R Z490 u106 106)⟩,⟨Z1196,(R (R (R Z5413 u53 53) u117 117) u124 124),Z1196,Z1196⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨Z3359,(R (R Z6844 u28 28) u44 44),Z3359,Z3359⟩⟩,⟨⟨Z657,(R Z4690 u63 63),Z7707,Z657⟩,⟨(R u84 Z1425 84),(R (R Z5664 u45 45) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6414,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3568,(R Z6982 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z7043 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),(R Z4749 u124 124),(R Z7748 u28 28),(R u7 Z716 7)⟩,⟨(R (R Z1576 u29 29) u63 63),(R Z5710 u106 106),(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨Z2451,(R u61 (R Z6479 u44 44) 61),Z2451,Z2451⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R Z7178 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z869,(R Z4951 u63 63),Z869,Z869⟩,⟨Z1735,(R Z5850 u124 124),Z1735,Z1735⟩,⟨(R u126 Z2809 126),(R u61 Z6687 61),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4238 u53 53) u117 117),Z7325,(R u71 Z367 71)⟩,⟨Z1082,(R (R Z5290 u45 45) u124 124),Z1082,Z1082⟩,⟨Z1928,(R Z6062 u28 28),Z1928,Z1928⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z6788,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z547,(R Z4546 u124 124),Z7549,Z547⟩,⟨(R u84 Z1226 84),(R (R (R Z5484 u45 45) u53 53) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2059,Z6270,Z2059,Z2059⟩,⟨Z3433,(R Z6870 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3679,Z7083,(R u65 Z28 65)⟩,⟨Z758,(R Z4803 u106 106),(R Z7778 u44 44),Z758⟩,⟨Z1597,(R (R (R Z5748 u53 53) u117 117) u124 124),Z1597,Z1597⟩,⟨Z2498,Z6522,Z2498,Z2498⟩⟩,⟨⟨Z289,(R (R Z3959 u53 53) u117 117),Z7202,Z289⟩,⟨(R u84 Z902 84),(R Z5016 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1768,(R u61 Z5903 61),Z1768,Z1768⟩,⟨Z2868,Z6725,Z2868,Z2868⟩⟩,⟨⟨Z436,(R (R Z4298 u53 53) u117 117),Z7412,Z436⟩,⟨(R Z1124 u94 94),Z5360,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1969,Z6118,Z1969,Z1969⟩,⟨(R Z3259 u125 125),Z6810,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z584,(R Z4598 u107 107),(R Z7608 u44 44),Z584⟩,⟨Z1317,(R (R Z5604 u53 53) u117 117),Z1317,Z1317⟩,⟨Z2081,Z6326,Z2081,Z2081⟩,⟨Z3475,Z6903,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3755,Z7120,(R u1 Z44 1)⟩,⟨Z785,(R Z4858 u63 63),Z7824,Z785⟩,⟨Z1650,(R (R Z5778 u63 63) u106 106),Z1650,Z1650⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R u61 (R Z6567 u28 28) 61),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4018 u45 45),Z7237,(R u71 Z318 71)⟩,⟨(R Z942 u20 20),(R (R (R Z5052 u53 53) u117 117) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1819,(R u61 Z5971 61),Z1819,Z1819⟩,⟨(R u116 Z2909 116),Z6747,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z461,(R (R Z4356 u53 53) u117 117),(R (R Z7449 u28 28) u44 44),Z461⟩,⟨(R u71 Z1163 71),(R (R (R Z5386 u53 53) u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z6178,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,Z6830,Z3326,Z3326⟩⟩,⟨⟨(R (R Z624 u29 29) u45 45),Z4654,Z7667,(R (R Z624 u29 29) u45 45)⟩,⟨Z1374,(R Z5641 u124 124),Z1374,Z1374⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z6378,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨Z3530,Z6938,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,Z7146,(R u71 (R u65 Z115 65) 71)⟩,⟨Z805,(R (R Z4898 u53 53) u117 117),Z805,Z805⟩,⟨(R u65 Z1698 65),(R (R (R Z5819 u45 45) u53 53) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2645 116),Z6618,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4086 u107 107),Z7266,(R u7 Z335 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5260 u45 45),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1866,(R u61 Z6011 61),Z1866,Z1866⟩,⟨(R u121 Z2953 121),Z6766,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z497,(R Z4478 u107 107),Z7505,Z497⟩,⟨(R Z1203 u20 20),(R (R Z5417 u63 63) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2038,Z6214,Z2038,Z2038⟩,⟨Z3378,Z6849,Z3378,Z3378⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4702 u124 124),Z7713,(R (R Z676 u30 30) u46 46)⟩,⟨Z1432,(R (R Z5670 u106 106) u124 124),Z1432,Z1432⟩,⟨Z2406,Z6426,Z2406,Z2406⟩,⟨Z3575,Z6989,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R Z7049 u44 44),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),(R (R Z4780 u53 53) u117 117),(R Z7753 u28 28),(R u7 Z723 7)⟩,⟨(R u93 Z1581 93),(R (R Z5716 u63 63) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6494 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3895,Z7185,(R u71 (R u65 Z231 65) 71)⟩,⟨Z884,(R Z4989 u124 124),Z884,Z884⟩,⟨Z1750,(R (R (R Z5858 u53 53) u117 117) u124 124),Z1750,Z1750⟩,⟨(R u126 Z2816 126),Z6706,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z386,Z4254,(R (R Z7358 u28 28) u44 44),Z386⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5299 u53 53) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6074,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z3204 126),Z6794,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4566 u106 106),Z7581,(R (R Z569 u28 28) u44 44)⟩,⟨(R u121 Z1265 121),Z5496,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2068,(R u61 Z6291 61),Z2068,Z2068⟩,⟨Z3443,Z6875,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,Z7092,(R u65 Z32 65)⟩,⟨Z768,Z4835,(R Z7799 u44 44),Z768⟩,⟨Z1614,(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),Z1614,Z1614⟩,⟨(R Z2502 u110 110),(R Z6538 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z293,Z3974,Z7207,Z293⟩,⟨Z907,(R (R Z5020 u63 63) u106 106),Z907,Z907⟩,⟨Z1779,(R u61 Z5935 61),Z1779,Z1779⟩,⟨(R Z2874 u117 117),Z6731,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z444,(R Z4306 u124 124),Z7417,Z444⟩,⟨Z1129,Z5366,Z1129,Z1129⟩,⟨(R Z1975 u110 110),Z6134,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3292 126),(R Z6814 u44 44),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z590,(R (R Z4618 u63 63) u107 107),(R Z7614 u44 44),Z590⟩,⟨(R Z1337 u94 94),(R (R Z5617 u45 45) u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2131 u106 106) u107 107),(R u61 (R Z6335 u44 44) 61),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3495,(R Z6907 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R Z7124 u44 44),(R u65 Z64 65)⟩,⟨Z791,(R Z4865 u106 106),(R Z7837 u44 44),Z791⟩,⟨(R Z1654 u94 94),(R (R (R (R Z5785 u53 53) u63 63) u106 106) u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2596,Z6582,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4034 u53 53) u117 117),Z7243,(R u71 Z322 71)⟩,⟨Z969,(R (R Z5056 u63 63) u124 124),Z969,Z969⟩,⟨(R (R Z1839 u44 44) u52 52),(R u61 Z5983 61),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2914,Z6752,Z2914,Z2914⟩⟩,⟨⟨Z472,Z4422,(R Z7464 u44 44),Z472⟩,⟨(R u71 Z1171 71),(R (R Z5396 u45 45) u63 63),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),Z6186,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3335,Z6834,Z3335,Z3335⟩⟩,⟨⟨Z632,(R Z4666 u124 124),(R Z7689 u28 28),Z632⟩,⟨Z1389,(R (R Z5647 u53 53) u117 117),Z1389,Z1389⟩,⟨(R (R Z2293 u107 107) u124 124),(R u61 (R Z6387 u44 44) 61),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨Z3545,Z6943,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z156,Z3828,Z7152,Z156⟩,⟨Z809,(R Z4902 u63 63),Z809,Z809⟩,⟨(R u65 Z1704 65),(R Z5825 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2649 116),Z6634,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4106 u53 53) u117 117),Z7272,(R u7 Z339 7)⟩,⟨Z1023,(R (R Z5269 u45 45) u106 106),Z1023,Z1023⟩,⟨(R (R Z1897 u45 45) u53 53),(R u61 Z6019 61),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u121 Z2961 121),Z6773,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z512,(R (R Z4498 u53 53) u117 117),(R Z7522 u28 28),Z512⟩,⟨Z1210,(R Z5441 u124 124),Z1210,Z1210⟩,⟨Z2045,Z6222,Z2045,Z2045⟩,⟨Z3385,Z6853,Z3385,Z3385⟩⟩,⟨⟨Z680,(R (R (R Z4714 u53 53) u117 117) u124 124),(R Z7723 u44 44),Z680⟩,⟨(R u93 Z1485 93),(R (R Z5685 u45 45) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2426 u63 63),(R u61 (R Z6435 u44 44) 61),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3610,Z7009,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z7071,(R u65 Z20 65)⟩,⟨(R u71 Z739 71),Z4788,(R (R Z7759 u28 28) u44 44),(R u71 Z739 71)⟩,⟨Z1586,(R (R (R Z5728 u45 45) u53 53) u117 117),Z1586,Z1586⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6502,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z267,Z3915,(R Z7192 u28 28),Z267⟩,⟨(R Z888 u20 20),Z4999,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1759 u106 106),(R (R (R Z5864 u53 53) u117 117) u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2831,Z6716,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z398 1),(R Z4274 u106 106),Z7378,(R u1 Z398 1)⟩,⟨Z1106,Z5315,Z1106,Z1106⟩,⟨Z1953,(R u61 Z6083 61),Z1953,Z1953⟩,⟨Z3244,Z6798,Z3244,Z3244⟩⟩,⟨⟨Z573,(R (R (R Z4574 u53 53) u106 106) u117 117),(R Z7590 u28 28),Z573⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5505 u53 53) u63 63) u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2072,Z6302,Z2072,Z2072⟩,⟨Z3452,Z6884,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,Z7100,(R u1 Z36 1)⟩,⟨Z775,(R Z4841 u45 45),Z7809,Z775⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5765 u45 45) u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6546 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z297,Z3988,Z7216,Z297⟩,⟨Z915,(R (R (R Z5032 u45 45) u53 53) u117 117),Z915,Z915⟩,⟨Z1790,Z5954,Z1790,Z1790⟩,⟨Z2878,(R Z6738 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z453,Z4321,Z7436,Z453⟩,⟨(R u7 Z1139 7),(R Z5372 u63 63),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z6150,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3305 126),(R Z6819 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z594,(R Z4627 u45 45),(R Z7627 u44 44),Z594⟩,⟨Z1358,(R Z5625 u45 45),Z1358,Z1358⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6354,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3503,Z6912,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R Z7131 u28 28),(R u65 Z69 65)⟩,⟨Z797,(R Z4877 u45 45),Z797,Z797⟩,⟨Z1659,(R (R (R Z5795 u45 45) u63 63) u107 107),Z1659,Z1659⟩,⟨Z2611,Z6598,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z327 71),(R Z4046 u63 63),(R Z7252 u28 28),(R u71 Z327 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5210,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1847 116),Z5994,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2921 116),Z6756,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z483,(R Z4438 u45 45),(R Z7470 u44 44),Z483⟩,⟨Z1177,(R Z5407 u63 63),Z1177,Z1177⟩,⟨(R u71 Z2021 71),(R Z6194 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3352,(R Z6840 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z647,(R (R Z4679 u53 53) u117 117),(R Z7694 u28 28),Z647⟩,⟨Z1393,Z5656,Z1393,Z1393⟩,⟨Z2336,Z6402,Z2336,Z2336⟩,⟨Z3550,Z6963,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3854,Z7157,(R Z164 u20 20)⟩,⟨(R u1 Z817 1),(R Z4935 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,(R (R (R (R Z5833 u45 45) u53 53) u117 117) u124 124),Z1718,Z1718⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6650,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4118 u63 63),Z7278,(R u7 Z343 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5275 u106 106) u124 124),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1908,Z6038,Z1908,Z1908⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6780,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z519,(R Z4510 u63 63),Z7532,Z519⟩,⟨Z1217,(R Z5452 u124 124),Z1217,Z1217⟩,⟨Z2050,(R u61 Z6239 61),Z2050,Z2050⟩,⟨Z3412,(R Z6859 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4719 u53 53) u63 63) u117 117),(R Z7734 u28 28),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5694 u53 53) u117 117),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2431,Z6450,Z2431,Z2431⟩,⟨Z3616,Z7017,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z7039,(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z4746,(R (R Z7744 u28 28) u44 44),(R u7 Z710 7)⟩,⟨Z1558,(R Z5705 u124 124),Z1558,Z1558⟩,⟨(R Z2448 u107 107),(R u61 Z6467 61),(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨Z189,Z3862,Z7166,Z189⟩,⟨(R u65 Z856 65),(R (R Z4948 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1727,(R (R Z5847 u53 53) u117 117),Z1727,Z1727⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6670,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4218 u107 107),Z7293,(R u71 Z364 71)⟩,⟨Z1076,(R Z5286 u45 45),Z1076,Z1076⟩,⟨(R Z1923 u117 117),(R u61 Z6051 61),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3069 u107 107) u124 124),Z6785,(R (R Z3069 u107 107) u124 124),(R (R Z3069 u107 107) u124 124)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4539 u53 53) u117 117),Z7543,(R Z544 u107 107)⟩,⟨Z1223,(R (R Z5472 u63 63) u106 106),Z1223,Z1223⟩,⟨Z2056,(R u61 Z6251 61),Z2056,Z2056⟩,⟨Z3427,(R Z6865 u44 44),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3674,(R Z7078 u44 44),(R u65 Z25 65)⟩,⟨(R u71 Z748 71),Z4796,(R Z7772 u44 44),(R u71 Z748 71)⟩,⟨(R u93 Z1592 93),(R (R Z5739 u53 53) u117 117),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2489,(R u61 Z6515 61),Z2489,Z2489⟩⟩,⟨⟨Z286,(R Z3943 u45 45),(R Z7198 u44 44),Z286⟩,⟨Z897,(R Z5010 u124 124),Z897,Z897⟩,⟨(R Z1764 u106 106),(R u61 Z5875 61),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2856,(R Z6721 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z427 65),Z4291,Z7402,(R u65 Z427 65)⟩,⟨Z1118,(R Z5354 u107 107),Z1118,Z1118⟩,⟨Z1962,Z6110,Z1962,Z1962⟩,⟨Z3256,Z6807,Z3256,Z3256⟩⟩,⟨⟨Z579,(R (R Z4586 u63 63) u106 106),Z7602,Z579⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5596 u124 124),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2078,(R u61 Z6319 61),Z2078,Z2078⟩,⟨Z3470,Z6894,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z7107,(R u1 Z41 1)⟩,⟨Z782,Z4852,Z7820,Z782⟩,⟨Z1641,(R (R (R Z5775 u53 53) u106 106) u117 117),Z1641,Z1641⟩,⟨(R Z2556 u117 117),(R Z6558 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4010 u106 106),(R Z7223 u44 44),(R u7 Z315 7)⟩,⟨(R Z938 u20 20),(R Z5046 u63 63),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1816 u107 107),(R u61 Z5963 61),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6743,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z458,Z4346,(R Z7445 u28 28),Z458⟩,⟨(R u7 Z1148 7),(R Z5379 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z6166,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,(R Z6825 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z599,(R (R Z4642 u45 45) u124 124),(R (R Z7648 u28 28) u44 44),Z599⟩,⟨(R (R Z1367 u25 25) u59 59),(R (R Z5634 u53 53) u117 117),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R (R (R Z2213 u41 41) u44 44) u59 59),(R u61 Z6367 61),(R (R (R Z2213 u41 41) u44 44) u59 59),(R (R (R Z2213 u41 41) u44 44) u59 59)⟩,⟨Z3521,Z6933,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,Z7140,(R u7 (R u1 Z99 1) 7)⟩,⟨Z802,(R Z4887 u124 124),Z802,Z802⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5812 u53 53) u107 107) u117 117) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6610,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z332 71),Z4074,(R Z7261 u44 44),(R u71 Z332 71)⟩,⟨(R u84 Z1010 84),(R (R Z5254 u53 53) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1858 116),Z6006,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2949 121),Z6761,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4466 u63 63),(R Z7491 u28 28),(R Z491 u106 106)⟩,⟨Z1197,(R (R (R Z5414 u53 53) u63 63) u117 117),Z1197,Z1197⟩,⟨Z2031,(R u61 Z6203 61),Z2031,Z2031⟩,⟨Z3372,(R Z6845 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z663,(R Z4691 u63 63),(R Z7708 u44 44),Z663⟩,⟨Z1426,(R Z5665 u106 106),Z1426,Z1426⟩,⟨(R (R Z2346 u110 110) u125 125),(R u61 Z6415 61),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3569,Z6984,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,Z7045,(R u1 Z13 1)⟩,⟨(R u7 Z719 7),(R Z4750 u63 63),(R Z7749 u28 28),(R u7 Z719 7)⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R (R Z5713 u53 53) u106 106) u117 117),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R Z2452 u107 107),Z6482,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,Z7179,(R u7 (R u1 Z206 1) 7)⟩,⟨Z871,Z4954,Z871,Z871⟩,⟨Z1739,(R (R Z5852 u63 63) u124 124),Z1739,Z1739⟩,⟨(R u126 Z2812 126),(R Z6690 u44 44),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4239 u53 53) u117 117),Z7329,(R u71 Z368 71)⟩,⟨Z1088,Z5292,Z1088,Z1088⟩,⟨Z1931,(R u61 (R Z6063 u28 28) 61),Z1931,Z1931⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6789 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4554 u106 106) u107 107),(R Z7557 u44 44),Z548⟩,⟨(R u84 Z1227 84),(R (R Z5490 u53 53) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2061,(R u61 Z6275 61),Z2061,Z2061⟩,⟨Z3437,Z6871,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,Z7084,(R u65 Z29 65)⟩,⟨Z759,(R (R Z4809 u53 53) u117 117),Z7779,Z759⟩,⟨Z1598,(R (R (R Z5749 u53 53) u63 63) u117 117),Z1598,Z1598⟩,⟨Z2499,Z6530,Z2499,Z2499⟩⟩,⟨⟨Z290,Z3963,Z7203,Z290⟩,⟨(R u84 Z903 84),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1770,(R u61 Z5911 61),Z1770,Z1770⟩,⟨Z2869,Z6726,Z2869,Z2869⟩⟩,⟨⟨Z440,(R (R Z4299 u53 53) u117 117),(R Z7413 u28 28),Z440⟩,⟨(R Z1126 u94 94),(R Z5361 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1971 u110 110),Z6122,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z3260 u125 125),Z6811,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z585,(R Z4602 u107 107),Z7609,Z585⟩,⟨Z1322,(R Z5606 u124 124),Z1322,Z1322⟩,⟨Z2082,Z6330,Z2082,Z2082⟩,⟨Z3488,Z6904,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7121,(R u1 Z45 1)⟩,⟨Z787,(R Z4862 u106 106),(R Z7827 u44 44),Z787⟩,⟨Z1651,(R (R (R Z5779 u53 53) u106 106) u117 117),Z1651,Z1651⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6570,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z4022,(R Z7238 u28 28),(R u71 Z319 71)⟩,⟨(R u84 Z947 84),(R (R (R Z5053 u53 53) u63 63) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1822,Z5974,Z1822,Z1822⟩,⟨(R u116 Z2910 116),Z6749,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z462,Z4358,(R Z7450 u28 28),Z462⟩,⟨(R u71 Z1165 71),(R (R Z5389 u63 63) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),(R u61 Z6179 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3327,Z6831,Z3327,Z3327⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4658 u53 53) u117 117),Z7668,(R (R Z625 u29 29) u45 45)⟩,⟨Z1377,(R Z5642 u63 63),Z1377,Z1377⟩,⟨(R (R Z2290 u106 106) u107 107),Z6382,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3531,Z6939,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,Z7147,(R u71 (R u65 Z125 65) 71)⟩,⟨Z806,(R (R (R Z4899 u53 53) u117 117) u124 124),Z806,Z806⟩,⟨(R u65 Z1700 65),(R Z5820 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2646 116),Z6626,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4098,Z7267,(R u7 Z336 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5261,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1871,(R Z6014 u44 44),Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z6769 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z500,(R Z4482 u45 45),(R Z7508 u44 44),Z500⟩,⟨(R Z1205 u20 20),(R Z5433 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2041,(R u61 Z6215 61),Z2041,Z2041⟩,⟨Z3380,Z6850,Z3380,Z3380⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4706 u63 63),(R Z7714 u44 44),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1434 84),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2408,Z6430,Z2408,Z2408⟩,⟨Z3579,(R Z6994 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3653,Z7050,(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z4781,(R Z7754 u28 28),(R u7 Z725 7)⟩,⟨(R u93 Z1582 93),(R (R (R Z5721 u53 53) u107 107) u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R u61 (R Z6495 u28 28) 61),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3899,Z7188,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z885 u20 20),(R Z4993 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1751,(R (R (R Z5859 u53 53) u63 63) u117 117),Z1751,Z1751⟩,⟨(R u126 Z2818 126),Z6713,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z387,Z4262,Z7367,Z387⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5307 u53 53) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R u61 Z6075 61),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z6795,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4567 u106 106),Z7583,(R (R Z570 u28 28) u44 44)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5499 u53 53) u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2069,Z6294,Z2069,Z2069⟩,⟨Z3445,Z6877,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,Z7096,(R u65 Z33 65)⟩,⟨Z770,(R Z4836 u124 124),Z7800,Z770⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5761 u45 45) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u110 110),(R u61 (R Z6539 u28 28) 61),(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨Z294,Z3976,Z7208,Z294⟩,⟨Z908,(R (R (R Z5025 u53 53) u107 107) u117 117),Z908,Z908⟩,⟨Z1782,(R u61 (R Z5939 u44 44) 61),Z1782,Z1782⟩,⟨(R Z2875 u117 117),Z6733,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z446,(R Z4310 u63 63),Z7418,Z446⟩,⟨(R u7 Z1132 7),(R (R Z5369 u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u110 110),Z6138,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3293 126),Z6815,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z591,(R Z4622 u45 45),Z7615,Z591⟩,⟨(R Z1339 u94 94),(R (R (R Z5621 u53 53) u107 107) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z6338,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3498,Z6909,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,Z7125,(R u65 Z66 65)⟩,⟨Z794,(R (R Z4866 u106 106) u124 124),(R Z7843 u44 44),Z794⟩,⟨(R Z1655 u94 94),(R (R Z5786 u106 106) u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 Z2598 116),(R u61 Z6583 61),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4035 u53 53) u117 117),(R Z7244 u44 44),(R u71 Z324 71)⟩,⟨(R u84 Z997 84),(R (R Z5204 u53 53) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5986,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2916 116),Z6753,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z477,Z4426,Z7465,Z477⟩,⟨(R u71 Z1172 71),(R (R Z5399 u53 53) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),(R u61 Z6187 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3337,(R Z6835 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u93 Z635 93),(R Z4670 u63 63),(R Z7690 u28 28),(R u93 Z635 93)⟩,⟨Z1390,(R (R (R Z5648 u53 53) u117 117) u124 124),Z1390,Z1390⟩,⟨(R (R Z2294 u106 106) u124 124),Z6390,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3546,Z6952,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z159,Z3829,Z7153,Z159⟩,⟨Z810,(R Z4927 u106 106),Z810,Z810⟩,⟨Z1706,(R (R Z5826 u45 45) u124 124),Z1706,Z1706⟩,⟨Z2658,(R Z6638 u44 44),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4107 u53 53) u117 117),Z7273,(R u7 Z340 7)⟩,⟨(R Z1044 u29 29),(R Z5270 u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1898,Z6026,Z1898,Z1898⟩,⟨(R u121 Z2962 121),Z6774,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,(R (R Z4499 u53 53) u117 117),(R Z7524 u28 28),Z514⟩,⟨Z1212,(R Z5444 u106 106),Z1212,Z1212⟩,⟨Z2047,Z6230,Z2047,Z2047⟩,⟨Z3386,Z6856,Z3386,Z3386⟩⟩,⟨⟨Z683,(R (R (R Z4715 u53 53) u117 117) u124 124),Z7724,Z683⟩,⟨(R u93 Z1487 93),(R (R Z5689 u53 53) u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2427 u45 45) u63 63),Z6438,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3611,(R Z7012 u44 44),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R Z7072 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),(R Z4789 u106 106),(R Z7760 u28 28),(R u71 Z740 71)⟩,⟨Z1588,(R Z5729 u45 45),Z1588,Z1588⟩,⟨Z2485,Z6506,Z2485,Z2485⟩⟩,⟨⟨Z268,Z3923,Z7194,Z268⟩,⟨(R Z890 u20 20),(R Z5000 u124 124),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1760 u106 106),(R (R (R Z5869 u53 53) u117 117) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2832,Z6717,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z415 65),(R Z4276 u106 106),(R Z7379 u44 44),(R u65 Z415 65)⟩,⟨Z1108,(R (R Z5323 u53 53) u117 117),Z1108,Z1108⟩,⟨Z1954,(R Z6086 u44 44),Z1954,Z1954⟩,⟨Z3245,Z6799,Z3245,Z3245⟩⟩,⟨⟨Z575,(R (R (R Z4575 u53 53) u106 106) u117 117),(R Z7592 u28 28),Z575⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5506 u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2073,Z6306,Z2073,Z2073⟩,⟨Z3454,Z6886,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,Z7102,(R u1 Z37 1)⟩,⟨Z777,Z4843,(R Z7812 u44 44),Z777⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5766 u45 45) u106 106) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6550 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z298,Z3990,(R Z7217 u28 28),Z298⟩,⟨Z917,Z5036,Z917,Z917⟩,⟨Z1791,(R u61 Z5955 61),Z1791,Z1791⟩,⟨Z2888,Z6739,Z2888,Z2888⟩⟩,⟨⟨Z454,(R Z4330 u106 106),Z7437,Z454⟩,⟨(R u7 Z1141 7),(R Z5375 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R u61 Z6151 61),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3306 126),Z6821,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z595,(R Z4630 u45 45),Z7636,Z595⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5626 u45 45),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6358,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3505,(R Z6913 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R Z7132 u28 28),(R u65 Z70 65)⟩,⟨Z798,(R (R (R Z4879 u45 45) u53 53) u117 117),Z798,Z798⟩,⟨(R u1 Z1663 1),(R (R (R Z5798 u53 53) u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R u61 Z6599 61),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),Z4058,(R (R Z7253 u28 28) u44 44),(R u71 Z328 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5218 u53 53) u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1849,Z5998,Z1849,Z1849⟩,⟨(R u116 Z2922 116),Z6757,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z487,Z4446,Z7471,Z487⟩,⟨Z1182,(R (R Z5408 u53 53) u117 117),Z1182,Z1182⟩,⟨(R u71 Z2022 71),(R u61 (R Z6195 u28 28) 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3353,(R Z6841 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z652,(R (R Z4680 u53 53) u117 117),Z7698,Z652⟩,⟨Z1421,(R (R Z5659 u53 53) u117 117),Z1421,Z1421⟩,⟨Z2339,Z6406,Z2339,Z2339⟩,⟨Z3563,Z6964,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3858,Z7158,(R Z165 u20 20)⟩,⟨(R u1 Z823 1),Z4941,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),Z1720,Z1720⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6654,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4190,(R Z7283 u44 44),(R u7 Z344 7)⟩,⟨(R u93 Z1051 93),(R (R Z5276 u63 63) u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1919,(R u61 Z6039 61),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6781,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z525,(R Z4514 u106 106),(R Z7535 u44 44),Z525⟩,⟨(R u84 Z1219 84),(R (R Z5460 u53 53) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2052,Z6242,Z2052,Z2052⟩,⟨Z3413,Z6860,Z3413,Z3413⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4722 u124 124),(R Z7736 u28 28),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5698 u53 53) u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2435,(R u61 Z6451 61),Z2435,Z2435⟩,⟨Z3617,(R Z7018 u44 44),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,Z7040,(R u1 Z6 1)⟩,⟨(R u7 Z713 7),(R (R Z4747 u53 53) u117 117),(R Z7745 u28 28),(R u7 Z713 7)⟩,⟨Z1559,(R Z5706 u63 63),Z1559,Z1559⟩,⟨(R Z2449 u107 107),(R u61 Z6475 61),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z194,Z3863,(R Z7167 u44 44),Z194⟩,⟨Z859,Z4949,Z859,Z859⟩,⟨Z1729,(R (R (R Z5848 u53 53) u117 117) u124 124),Z1729,Z1729⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6674 u44 44),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4222 u45 45),Z7300,(R u71 Z365 71)⟩,⟨Z1077,(R (R (R Z5288 u45 45) u53 53) u117 117),Z1077,Z1077⟩,⟨Z1924,Z6054,Z1924,Z1924⟩,⟨(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),Z6786,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4540 u53 53) u117 117),Z7547,(R Z545 u107 107)⟩,⟨Z1224,(R (R (R Z5477 u53 53) u107 107) u117 117),Z1224,Z1224⟩,⟨Z2057,(R u61 (R Z6255 u28 28) 61),Z2057,Z2057⟩,⟨Z3428,Z6866,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,Z7079,(R u65 Z26 65)⟩,⟨(R u71 Z749 71),(R Z4797 u124 124),Z7776,(R u71 Z749 71)⟩,⟨(R u93 Z1594 93),(R Z5741 u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2490,(R Z6518 u44 44),Z2490,Z2490⟩⟩,⟨⟨Z287,Z3947,Z7199,Z287⟩,⟨Z899,(R Z5011 u63 63),Z899,Z899⟩,⟨Z1765,(R u61 Z5883 61),Z1765,Z1765⟩,⟨Z2859,Z6723,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),Z4294,Z7403,(R u65 Z428 65)⟩,⟨Z1121,(R Z5355 u45 45),Z1121,Z1121⟩,⟨Z1963,(R u61 Z6111 61),Z1963,Z1963⟩,⟨Z3257,(R Z6808 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z582,(R (R Z4590 u45 45) u107 107),Z7605,Z582⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5597 u63 63),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2079,Z6322,Z2079,Z2079⟩,⟨Z3471,Z6895,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R Z7108 u28 28),(R u1 Z42 1)⟩,⟨Z783,(R (R Z4855 u53 53) u117 117),Z7822,Z783⟩,⟨Z1642,(R Z5776 u106 106),Z1642,Z1642⟩,⟨Z2560,(R u61 (R Z6559 u28 28) 61),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z316 7),(R Z4012 u106 106),Z7224,(R u7 Z316 7)⟩,⟨(R Z940 u20 20),(R (R Z5047 u53 53) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1817 u107 107),(R u61 Z5967 61),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2905 116),(R Z6744 u44 44),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z459,Z4350,(R Z7446 u28 28),Z459⟩,⟨(R u7 Z1149 7),(R (R Z5380 u106 106) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z6174,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3321,Z6826,Z3321,Z3321⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4646 u45 45) u63 63),(R Z7656 u44 44),(R Z620 u29 29)⟩,⟨Z1370,(R Z5636 u124 124),Z1370,Z1370⟩,⟨(R (R Z2214 u44 44) u59 59),Z6370,(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,⟨Z3524,Z6935,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R Z7141 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z803,(R (R Z4890 u53 53) u117 117),Z803,Z803⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2642 116),(R u61 Z6611 61),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4082 u106 106),Z7262,(R u71 Z333 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5256 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1861 116),(R u61 Z6007 61),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2951 121),Z6763,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z492 u106 106),Z4470,Z7494,(R Z492 u106 106)⟩,⟨Z1198,(R Z5415 u124 124),Z1198,Z1198⟩,⟨Z2035,Z6206,Z2035,Z2035⟩,⟨Z3373,(R Z6847 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4695 u53 53) u117 117),Z7709,(R Z674 u46 46)⟩,⟨(R u84 Z1428 84),(R (R (R Z5668 u53 53) u106 106) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2347 u125 125),Z6418,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3570,Z6987,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,Z7046,(R u1 Z14 1)⟩,⟨(R u7 Z720 7),Z4773,(R (R Z7750 u28 28) u44 44),(R u7 Z720 7)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5714 u106 106),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2454,Z6490,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,Z7181,(R u7 (R u1 Z207 1) 7)⟩,⟨Z873,(R (R Z4962 u53 53) u117 117),Z873,Z873⟩,⟨Z1741,(R (R Z5853 u53 53) u117 117),Z1741,Z1741⟩,⟨(R u126 Z2813 126),(R u61 (R Z6691 u44 44) 61),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4242,Z7346,(R u71 Z369 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5294 u53 53) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1937,Z6066,Z1937,Z1937⟩,⟨(R u126 Z3200 126),Z6790,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z551,(R (R Z4558 u45 45) u106 106),Z7558,Z551⟩,⟨Z1228,(R Z5492 u124 124),Z1228,Z1228⟩,⟨Z2064,(R u61 (R Z6279 u44 44) 61),Z2064,Z2064⟩,⟨Z3439,Z6873,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7088,(R u65 Z30 65)⟩,⟨Z761,Z4831,(R Z7787 u44 44),Z761⟩,⟨Z1604,(R Z5750 u124 124),Z1604,Z1604⟩,⟨Z2500,(R u61 Z6531 61),Z2500,Z2500⟩⟩,⟨⟨Z291,(R Z3967 u124 124),Z7204,Z291⟩,⟨(R u84 Z904 84),(R Z5018 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1771,(R u61 (R Z5915 u28 28) 61),Z1771,Z1771⟩,⟨(R Z2872 u117 117),(R Z6727 u44 44),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z441,(R (R Z4300 u53 53) u117 117),Z7415,Z441⟩,⟨(R Z1127 u94 94),(R Z5362 u63 63),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1972 u110 110),Z6126,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3261 u125 125),Z6812,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z588,(R Z4610 u107 107),Z7612,Z588⟩,⟨Z1328,(R (R (R Z5613 u53 53) u106 106) u117 117),Z1328,Z1328⟩,⟨(R u121 Z2126 121),(R u61 Z6331 61),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3489,Z6905,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,Z7122,(R u65 Z62 65)⟩,⟨Z788,(R Z4863 u106 106),(R Z7829 u44 44),Z788⟩,⟨Z1652,(R (R (R Z5783 u53 53) u106 106) u117 117),Z1652,Z1652⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6574,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z4026,Z7240,(R u71 Z320 71)⟩,⟨(R u84 Z948 84),(R Z5054 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1825,Z5978,Z1825,Z1825⟩,⟨(R u116 Z2911 116),Z6750,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z467,(R Z4362 u124 124),Z7461,Z467⟩,⟨(R u71 Z1167 71),(R (R (R Z5393 u45 45) u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),Z6182,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3328,Z6832,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4659 u53 53) u117 117),(R Z7669 u44 44),(R u93 Z628 93)⟩,⟨Z1379,(R (R Z5643 u53 53) u117 117),Z1379,Z1379⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R u61 Z6383 61),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,⟨Z3533,Z6940,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R Z7148 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z807,(R (R (R Z4900 u53 53) u63 63) u117 117),Z807,Z807⟩,⟨(R u65 Z1701 65),(R (R Z5821 u45 45) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),Z6630,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4099,(R Z7268 u44 44),(R u7 Z337 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5264 u53 53) u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1893 u45 45),(R u61 (R Z6015 u44 44) 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2956 121),Z6771,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z503,Z4490,Z7517,Z503⟩,⟨(R Z1207 u20 20),Z5436,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2042,(R Z6218 u44 44),Z2042,Z2042⟩,⟨Z3382,Z6851,Z3382,Z3382⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4710 u53 53) u117 117),Z7715,(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1437 84),(R (R Z5678 u107 107) u124 124),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2423 u45 45),(R u61 Z6431 61),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3606,(R Z6996 u28 28),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,Z7068,(R u1 Z18 1)⟩,⟨(R u71 Z733 71),(R Z4782 u124 124),(R (R Z7755 u28 28) u44 44),(R u71 Z733 71)⟩,⟨(R u93 Z1583 93),(R (R Z5723 u107 107) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6498,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3907,Z7189,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z886 u20 20),(R Z4994 u45 45),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1754,(R Z5860 u124 124),Z1754,Z1754⟩,⟨(R Z2821 u117 117),Z6714,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4266,Z7370,(R u1 Z389 1)⟩,⟨Z1103,(R (R (R Z5308 u53 53) u117 117) u124 124),Z1103,Z1103⟩,⟨(R (R Z1950 u46 46) u54 54),(R u61 Z6079 61),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3242,(R Z6796 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4570 u106 106),(R Z7584 u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u121 Z1270 121),(R (R Z5503 u53 53) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,Z6298,Z2070,Z2070⟩,⟨Z3446,(R Z6878 u44 44),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R Z7097 u28 28),(R u65 Z34 65)⟩,⟨Z771,Z4838,(R Z7804 u44 44),Z771⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5762 u45 45) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),(R Z6542 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z295,Z3982,Z7210,Z295⟩,⟨Z909,(R (R Z5027 u107 107) u124 124),Z909,Z909⟩,⟨Z1787,(R u61 Z5943 61),Z1787,Z1787⟩,⟨Z2876,Z6735,Z2876,Z2876⟩⟩,⟨⟨Z450,(R Z4311 u63 63),Z7420,Z450⟩,⟨(R u7 Z1135 7),Z5370,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R u126 Z3294 126),Z6817,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z592,(R Z4625 u45 45),(R Z7623 u44 44),Z592⟩,⟨(R Z1340 u94 94),(R (R Z5623 u107 107) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z6346,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3500,Z6910,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R Z7129 u28 28),(R u65 Z67 65)⟩,⟨Z795,(R (R Z4867 u63 63) u106 106),(R Z7845 u44 44),Z795⟩,⟨(R Z1656 u94 94),(R (R Z5787 u63 63) u106 106),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u116 Z2599 116),(R Z6586 u44 44),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4038,(R Z7249 u28 28),(R u71 Z325 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5205,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5990 u28 28),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2917 116),(R Z6754 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z478,(R Z4430 u106 106),Z7468,Z478⟩,⟨(R u71 Z1174 71),(R (R Z5404 u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),Z6190,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3339,Z6836,Z3339,Z3339⟩⟩,⟨⟨(R u93 Z641 93),Z4674,(R Z7692 u28 28),(R u93 Z641 93)⟩,⟨Z1391,(R Z5650 u124 124),Z1391,Z1391⟩,⟨Z2332,Z6398,Z2332,Z2332⟩,⟨Z3547,(R Z6955 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3830,(R Z7154 u44 44),(R Z162 u20 20)⟩,⟨Z811,(R (R Z4933 u53 53) u117 117),Z811,Z811⟩,⟨Z1712,(R (R Z5827 u45 45) u63 63),Z1712,Z1712⟩,⟨Z2665,(R u61 (R Z6639 u44 44) 61),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4108 u53 53) u117 117),(R Z7274 u44 44),(R u7 Z341 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z5273 u53 53) u106 106) u117 117),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1899,(R u61 Z6031 61),Z1899,Z1899⟩,⟨(R u121 Z2963 121),(R Z6775 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z515,Z4502,(R Z7526 u28 28),Z515⟩,⟨(R u84 Z1213 84),(R Z5445 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2048,(R u61 Z6231 61),Z2048,Z2048⟩,⟨Z3388,Z6857,Z3388,Z3388⟩⟩,⟨⟨Z689,(R (R (R Z4716 u53 53) u117 117) u124 124),(R Z7727 u44 44),Z689⟩,⟨(R u93 Z1490 93),Z5690,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2429,Z6446,Z2429,Z2429⟩,⟨Z3613,Z7013,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,Z7074,(R u65 Z22 65)⟩,⟨(R u71 Z742 71),Z4793,(R (R Z7763 u28 28) u44 44),(R u71 Z742 71)⟩,⟨Z1589,Z5732,Z1589,Z1589⟩,⟨Z2486,(R u61 Z6507 61),Z2486,Z2486⟩⟩,⟨⟨Z269,Z3931,Z7195,Z269⟩,⟨(R u84 Z891 84),Z5005,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1761,(R (R (R Z5870 u53 53) u63 63) u117 117),Z1761,Z1761⟩,⟨(R Z2848 u53 53),Z6718,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4278 u107 107),Z7398,(R u65 Z418 65)⟩,⟨Z1109,(R (R Z5348 u53 53) u117 117),Z1109,Z1109⟩,⟨Z1956,Z6090,Z1956,Z1956⟩,⟨Z3246,Z6801,Z3246,Z3246⟩⟩,⟨⟨Z576,(R (R (R Z4576 u53 53) u106 106) u117 117),(R (R Z7593 u28 28) u44 44),Z576⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5508 u63 63) u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2074,(R u61 Z6307 61),Z2074,Z2074⟩,⟨Z3455,Z6888,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R Z7103 u44 44),(R u1 Z38 1)⟩,⟨Z778,(R (R Z4845 u53 53) u117 117),(R Z7814 u44 44),Z778⟩,⟨Z1638,(R Z5768 u106 106),Z1638,Z1638⟩,⟨(R u121 Z2542 121),(R u61 (R Z6551 u28 28) 61),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3998,Z7219,(R u7 Z306 7)⟩,⟨Z928,(R (R Z5038 u53 53) u117 117),Z928,Z928⟩,⟨(R Z1813 u107 107),Z5958,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6740,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z455,(R Z4334 u107 107),Z7439,Z455⟩,⟨(R u7 Z1143 7),(R Z5376 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),(R u61 (R Z6155 u44 44) 61),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3315 u124 124),Z6822,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z596,(R (R (R Z4634 u45 45) u53 53) u117 117),(R Z7639 u44 44),Z596⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5627 u45 45),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2207,(R Z6362 u28 28),Z2207,Z2207⟩,⟨Z3506,Z6916,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,(R (R Z7133 u28 28) u44 44),(R u65 Z71 65)⟩,⟨Z799,Z4883,Z799,Z799⟩,⟨(R u1 Z1666 1),(R (R Z5800 u107 107) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6602,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),Z4060,(R Z7254 u28 28),(R u71 Z329 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5243 u53 53) u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1850 116),(R u61 Z5999 61),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2923 116),Z6758,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4454 u53 53) u117 117),(R Z7479 u44 44),(R Z488 u106 106)⟩,⟨Z1184,(R Z5411 u63 63),Z1184,Z1184⟩,⟨(R u71 Z2023 71),Z6198,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3355,(R Z6842 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z653,Z4682,(R Z7701 u44 44),Z653⟩,⟨(R u84 Z1422 84),(R Z5661 u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R u61 Z6407 61),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3564,Z6968,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3859,Z7160,(R Z166 u20 20)⟩,⟨(R u65 Z843 65),(R Z4942 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R (R Z5835 u45 45) u124 124),Z1723,Z1723⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6658 u44 44),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4206,Z7284,(R u71 Z361 71)⟩,⟨(R u93 Z1054 93),(R (R (R Z5281 u53 53) u107 107) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1920 u117 117),Z6042,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3055 121),Z6782,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z540,(R Z4518 u107 107),Z7539,Z540⟩,⟨(R u84 Z1220 84),(R Z5463 u63 63),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2053,Z6246,Z2053,Z2053⟩,⟨Z3422,Z6862,Z3422,Z3422⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4726 u63 63),(R (R Z7737 u28 28) u44 44),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5702 u53 53) u117 117),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2437,(R u61 (R Z6455 u28 28) 61),Z2437,Z2437⟩,⟨Z3618,(R Z7027 u44 44),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,Z7042,(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z4748,(R Z7747 u28 28),(R u7 Z714 7)⟩,⟨(R Z1574 u29 29),(R (R Z5709 u45 45) u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2450 u107 107),(R Z6478 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,Z7175,(R u7 (R u1 Z195 1) 7)⟩,⟨Z864,(R Z4950 u124 124),Z864,Z864⟩,⟨Z1734,(R (R (R Z5849 u53 53) u63 63) u117 117),Z1734,Z1734⟩,⟨(R (R u116 Z2713 116) u124 124),(R u61 (R Z6675 u44 44) 61),(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩⟩,⟨⟨(R u71 Z366 71),Z4230,Z7304,(R u71 Z366 71)⟩,⟨Z1079,(R Z5289 u45 45),Z1079,Z1079⟩,⟨Z1925,Z6058,Z1925,Z1925⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z6787,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z546,Z4542,(R Z7548 u44 44),Z546⟩,⟨(R u84 Z1225 84),(R Z5482 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2058,Z6266,Z2058,Z2058⟩,⟨Z3430,Z6869,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,Z7082,(R u65 Z27 65)⟩,⟨(R u71 Z751 71),(R Z4798 u63 63),Z7777,(R u71 Z751 71)⟩,⟨(R u93 Z1595 93),(R (R Z5747 u53 53) u117 117),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2497,(R u61 (R Z6519 u44 44) 61),Z2497,Z2497⟩⟩,⟨⟨Z288,Z3955,Z7201,Z288⟩,⟨(R u84 Z901 84),(R Z5015 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1767,(R u61 Z5895 61),Z1767,Z1767⟩,⟨Z2860,Z6724,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4297 u53 53) u117 117),(R Z7407 u44 44),(R u65 Z431 65)⟩,⟨(R Z1123 u94 94),(R (R Z5359 u53 53) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨(R Z3258 u125 125),Z6809,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z583,(R Z4594 u107 107),Z7607,Z583⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5602,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2080,(R u61 Z6323 61),Z2080,Z2080⟩,⟨Z3472,Z6896,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,(R Z7118 u28 28),(R u1 Z43 1)⟩,⟨Z784,Z4856,(R Z7823 u44 44),Z784⟩,⟨Z1649,(R (R Z5777 u106 106) u124 124),Z1649,Z1649⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z6566 u28 28),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4014 u107 107),Z7227,(R u7 Z317 7)⟩,⟨(R Z941 u20 20),(R (R Z5051 u53 53) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1818,Z5970,Z1818,Z1818⟩,⟨Z2908,Z6745,Z2908,Z2908⟩⟩,⟨⟨Z460,(R (R Z4354 u53 53) u117 117),(R Z7448 u28 28),Z460⟩,⟨(R u71 Z1158 71),(R (R Z5381 u63 63) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),(R u61 Z6175 61),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3325,(R Z6829 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z621 u45 45),Z4650,(R Z7663 u44 44),(R Z621 u45 45)⟩,⟨Z1373,(R (R Z5639 u53 53) u117 117),Z1373,Z1373⟩,⟨Z2286,Z6374,Z2286,Z2286⟩,⟨Z3528,(R Z6936 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,Z7145,(R u7 (R u1 Z101 1) 7)⟩,⟨Z804,(R Z4893 u63 63),Z804,Z804⟩,⟨(R u65 Z1695 65),(R Z5817 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2644 116),(R Z6614 u44 44),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z334,(R Z4084 u106 106),Z7265,Z334⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5257 u63 63),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1864 116),Z6010,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2952 121),Z6764,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,(R Z4474 u106 106),Z7504,Z493⟩,⟨Z1202,(R Z5416 u63 63),Z1202,Z1202⟩,⟨Z2036,(R u61 Z6207 61),Z2036,Z2036⟩,⟨Z3375,Z6848,Z3375,Z3375⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4698,Z7712,(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1431 84),(R Z5669 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨Z3572,(R Z6988 u44 44),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,Z7048,(R u1 Z15 1)⟩,⟨(R u7 Z722 7),(R Z4774 u106 106),(R Z7751 u28 28),(R u7 Z722 7)⟩,⟨(R u93 Z1580 93),(R (R Z5715 u106 106) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2463,(R u61 Z6491 61),Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,Z7182,(R u71 (R u65 Z221 65) 71)⟩,⟨Z882,(R (R Z4987 u53 53) u117 117),Z882,Z882⟩,⟨Z1744,(R (R Z5857 u53 53) u117 117),Z1744,Z1744⟩,⟨(R u126 Z2815 126),(R Z6698 u44 44),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4246 u124 124),(R Z7355 u28 28),(R u71 Z370 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5296 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6070,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z3201 126),Z6793,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z557,(R Z4562 u106 106),(R Z7561 u44 44),Z557⟩,⟨Z1232,(R (R Z5495 u53 53) u117 117),Z1232,Z1232⟩,⟨Z2067,Z6282,Z2067,Z2067⟩,⟨Z3441,(R Z6874 u44 44),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7090,(R u65 Z31 65)⟩,⟨Z764,(R (R Z4834 u53 53) u117 117),Z7788,Z764⟩,⟨Z1606,(R Z5751 u63 63),Z1606,Z1606⟩,⟨(R Z2501 u110 110),(R u61 (R Z6535 u28 28) 61),(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨Z292,(R Z3971 u63 63),(R Z7205 u28 28),Z292⟩,⟨(R u84 Z905 84),(R (R Z5019 u106 106) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1773,(R u61 Z5919 61),Z1773,Z1773⟩,⟨(R Z2873 u117 117),Z6728,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z443,Z4302,Z7416,Z443⟩,⟨(R Z1128 u94 94),(R Z5363 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1974 u110 110),(R Z6130 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z3263 u125 125),Z6813,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z589,(R (R Z4614 u107 107) u124 124),Z7613,Z589⟩,⟨(R Z1336 u94 94),(R (R Z5615 u106 106) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2128 121),(R Z6334 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3491,Z6906,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z7123,(R u65 Z63 65)⟩,⟨Z790,(R (R (R Z4864 u53 53) u106 106) u117 117),Z7834,Z790⟩,⟨(R Z1653 u94 94),(R (R (R (R Z5784 u53 53) u106 106) u117 117) u124 124),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2589 116),Z6578,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4030,Z7241,(R u71 Z321 71)⟩,⟨(R u84 Z952 84),(R Z5055 u63 63),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,Z5982,Z1831,Z1831⟩,⟨Z2913,Z6751,Z2913,Z2913⟩⟩,⟨⟨Z469,(R Z4365 u63 63),Z7463,Z469⟩,⟨(R u71 Z1169 71),(R Z5394 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),(R u61 Z6183 61),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3333,Z6833,Z3333,Z3333⟩⟩,⟨⟨(R u93 Z631 93),Z4662,(R Z7678 u44 44),(R u93 Z631 93)⟩,⟨Z1388,(R Z5646 u63 63),Z1388,Z1388⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z6386 u44 44),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨Z3534,(R Z6942 u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3827,Z7149,(R u71 (R u65 Z127 65) 71)⟩,⟨Z808,(R Z4901 u124 124),Z808,Z808⟩,⟨(R u65 Z1703 65),(R (R (R Z5824 u45 45) u53 53) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2648 116),(R u61 Z6631 61),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4102,Z7269,(R u7 Z338 7)⟩,⟨(R u84 Z1017 84),(R Z5267 u63 63),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1896 u45 45) u53 53),Z6018,(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨(R u121 Z2957 121),Z6772,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z509,Z4494,(R Z7518 u44 44),Z509⟩,⟨(R u84 Z1209 84),(R (R Z5439 u53 53) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2044,(R u61 (R Z6219 u44 44) 61),Z2044,Z2044⟩,⟨Z3384,(R Z6852 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z679,(R (R Z4711 u53 53) u117 117),(R Z7719 u44 44),Z679⟩,⟨(R Z1443 u124 124),(R (R (R Z5683 u45 45) u53 53) u117 117),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z6434 u44 44),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3609,(R (R Z6997 u28 28) u44 44),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,Z7069,(R u65 Z19 65)⟩,⟨(R u71 Z736 71),(R Z4783 u63 63),(R Z7758 u28 28),(R u71 Z736 71)⟩,⟨Z1585,(R Z5726 u45 45),Z1585,Z1585⟩,⟨(R (R Z2479 u44 44) u64 64),(R u61 Z6499 61),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z247,Z3911,Z7191,Z247⟩,⟨(R Z887 u20 20),(R (R Z4998 u53 53) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1757,(R Z5861 u63 63),Z1757,Z1757⟩,⟨Z2825,Z6715,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),Z4270,Z7377,(R u1 Z392 1)⟩,⟨Z1105,(R (R (R Z5309 u53 53) u63 63) u117 117),Z1105,Z1105⟩,⟨Z1951,Z6082,Z1951,Z1951⟩,⟨Z3243,Z6797,Z3243,Z3243⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z4573 u53 53) u106 106) u117 117),(R Z7589 u28 28),(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1271 121),(R (R (R Z5504 u53 53) u117 117) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,(R u61 Z6299 61),Z2071,Z2071⟩,⟨Z3447,(R Z6880 u44 44),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z7099,Z35⟩,⟨Z774,(R Z4839 u106 106),(R Z7808 u44 44),Z774⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R (R Z5764 u45 45) u53 53) u106 106) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2506 u110 110),(R u61 (R Z6543 u28 28) 61),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z296,Z3986,(R Z7211 u44 44),Z296⟩,⟨Z910,(R Z5030 u45 45),Z910,Z910⟩,⟨Z1788,(R u61 Z5951 61),Z1788,Z1788⟩,⟨(R Z2877 u117 117),Z6737,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z452,Z4318,(R Z7434 u28 28),Z452⟩,⟨(R u7 Z1137 7),(R Z5371 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R u61 Z6143 61),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3304 126),Z6818,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z593,(R Z4626 u45 45),Z7624,Z593⟩,⟨Z1341,(R (R Z5624 u63 63) u107 107),Z1341,Z1341⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),Z6350,(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,⟨Z3501,Z6911,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R Z7130 u28 28),(R u65 Z68 65)⟩,⟨Z796,(R (R (R Z4872 u53 53) u107 107) u117 117),Z796,Z796⟩,⟨(R Z1658 u94 94),(R (R (R Z5788 u63 63) u106 106) u124 124),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u116 Z2602 116),(R u61 (R Z6587 u44 44) 61),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4042 u124 124),(R Z7250 u28 28),(R u71 Z326 71)⟩,⟨(R u84 Z1001 84),(R Z5206 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1846,(R u61 (R Z5991 u28 28) 61),Z1846,Z1846⟩,⟨Z2920,Z6755,Z2920,Z2920⟩⟩,⟨⟨Z480,(R Z4434 u107 107),Z7469,Z480⟩,⟨(R u71 Z1175 71),Z5405,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),(R u61 Z6191 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3351,(R Z6839 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4678 u53 53) u117 117),(R (R Z7693 u28 28) u44 44),(R u93 Z644 93)⟩,⟨Z1392,(R (R Z5652 u63 63) u124 124),Z1392,Z1392⟩,⟨Z2334,(R u61 Z6399 61),Z2334,Z2334⟩,⟨Z3548,Z6960,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z163,Z3831,Z7155,Z163⟩,⟨(R u1 Z814 1),Z4934,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,(R (R (R Z5832 u45 45) u53 53) u117 117),Z1717,Z1717⟩,⟨(R u116 Z2695 116),Z6642,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4114 u124 124),Z7275,(R u7 Z342 7)⟩,⟨(R (R Z1048 u29 29) u53 53),(R Z5274 u106 106),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z1902,Z6034,Z1902,Z1902⟩,⟨(R (R u121 Z2964 121) u125 125),Z6779,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z518,(R Z4506 u124 124),(R (R Z7527 u28 28) u44 44),Z518⟩,⟨(R u84 Z1215 84),(R (R Z5450 u53 53) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2049,Z6238,Z2049,Z2049⟩,⟨Z3390,Z6858,Z3390,Z3390⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4718 u53 53) u63 63) u117 117),(R Z7729 u44 44),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5691 u124 124),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2430,(R u61 Z6447 61),Z2430,Z2430⟩,⟨Z3615,Z7016,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,Z7075,(R u65 Z23 65)⟩,⟨(R u71 Z745 71),Z4794,(R (R Z7765 u28 28) u44 44),(R u71 Z745 71)⟩,⟨(R u93 Z1590 93),(R (R Z5734 u53 53) u117 117),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2487,Z6510,Z2487,Z2487⟩⟩,⟨⟨Z270,(R Z3935 u106 106),Z7196,Z270⟩,⟨(R u84 Z892 84),(R (R Z5008 u53 53) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1762 u106 106),(R (R (R (R Z5871 u53 53) u63 63) u117 117) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2849 u53 53) u63 63),Z6719,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4282 u45 45),Z7399,(R u65 Z422 65)⟩,⟨Z1112,(R Z5350 u124 124),Z1112,Z1112⟩,⟨Z1957,(R u61 Z6091 61),Z1957,Z1957⟩,⟨Z3247,(R Z6802 u44 44),Z3247,Z3247⟩⟩,⟨⟨Z577,(R Z4578 u106 106),(R Z7594 u28 28),Z577⟩,⟨Z1288,(R (R Z5594 u53 53) u117 117),Z1288,Z1288⟩,⟨Z2076,(R Z6310 u28 28),Z2076,Z2076⟩,⟨Z3458,Z6890,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,Z7104,(R u1 Z39 1)⟩,⟨Z779,(R Z4847 u124 124),Z7818,Z779⟩,⟨Z1639,(R (R (R Z5770 u53 53) u106 106) u117 117),Z1639,Z1639⟩,⟨(R u121 Z2547 121),(R (R Z6554 u28 28) u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4002,Z7220,(R u7 Z309 7)⟩,⟨Z932,(R (R Z5043 u53 53) u117 117),Z932,Z932⟩,⟨Z1814,(R u61 Z5959 61),Z1814,Z1814⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6741,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z456,(R Z4338 u45 45),(R Z7440 u44 44),Z456⟩,⟨(R u7 Z1145 7),(R Z5377 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z6158,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,Z6823,Z3317,Z3317⟩⟩,⟨⟨Z597,(R (R (R Z4635 u45 45) u53 53) u117 117),Z7640,Z597⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z5628 u45 45) u53 53) u117 117),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),(R u61 (R Z6363 u28 28) 61),(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩,⟨Z3517,Z6925,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3780,(R Z7134 u28 28),Z88⟩,⟨Z800,(R (R Z4885 u53 53) u117 117),Z800,Z800⟩,⟨(R u1 Z1672 1),(R (R (R Z5803 u53 53) u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R u61 Z6603 61),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z330 71),Z4062,(R Z7256 u28 28),(R u71 Z330 71)⟩,⟨(R u84 Z1007 84),(R Z5245 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1855,Z6002,Z1855,Z1855⟩,⟨Z2924,Z6759,Z2924,Z2924⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4455 u53 53) u117 117),Z7480,(R Z489 u106 106)⟩,⟨Z1191,(R (R Z5412 u53 53) u117 117),Z1191,Z1191⟩,⟨Z2024,(R u61 Z6199 61),Z2024,Z2024⟩,⟨Z3357,(R Z6843 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z654,(R Z4686 u124 124),Z7705,Z654⟩,⟨Z1423,(R (R Z5663 u106 106) u107 107),Z1423,Z1423⟩,⟨(R (R Z2344 u110 110) u125 125),(R u61 (R Z6411 u28 28) 61),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3566,(R Z6978 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3860,(R Z7163 u44 44),(R u84 Z184 84)⟩,⟨(R u65 Z849 65),Z4946,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,(R (R (R Z5837 u45 45) u63 63) u124 124),Z1724,Z1724⟩,⟨(R u116 Z2704 116),Z6662,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4210,(R Z7287 u44 44),(R u71 Z362 71)⟩,⟨(R u93 Z1060 93),(R (R Z5283 u107 107) u124 124),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1921 u117 117),Z6046,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z3057 121),(R Z6783 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z541 u107 107),Z4530,Z7541,(R Z541 u107 107)⟩,⟨(R u84 Z1221 84),(R (R (R Z5469 u53 53) u106 106) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2054,(R u61 Z6247 61),Z2054,Z2054⟩,⟨Z3424,Z6863,Z3424,Z3424⟩⟩,⟨⟨Z705,(R (R Z4730 u63 63) u124 124),(R Z7741 u28 28),Z705⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5703 u53 53) u117 117) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2441,Z6458,Z2441,Z2441⟩,⟨Z3619,(R Z7031 u44 44),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36366 ok36366)
