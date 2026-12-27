import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s45349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 57349) (lf 57349)) (node (lf 10625756950164884619280) (lf 7527082324569524437036) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823350956091) (lf 117661166649416) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909905947) (lf 1130531060825522212) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 900803498022609028) (lf 3195211) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416508041) (lf 7822320306140008218676) (lf 12416508041) (lf 12416508041)) (node (lf 125907840311491) (lf 8412697199984778100822) (lf 125907840311491) (lf 125907840311491)) (node (lf 140752589668560) (lf 1130531062570352702) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1204243) (lf 11543863340) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 8043735279319965663286) (lf 11879702699) (lf 11879702699)) (node (lf 113813212455107) (lf 138001058430984) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960491) (lf 1044936278015803404) (lf 7449960491) (lf 7449960491))) (node (node (lf 18143619751945) (lf 8264952076524132401176) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957911) (lf 125356808634426) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229322190992) (lf 1103478675795738646) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2039929) (lf 1044957171689521246) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597573) (lf 3277089) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 109962706092076) (lf 15235113123) (lf 15235113123)) (node (lf 105015911309487) (lf 136352864600136) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224362949183415074970) (lf 1130525563401519142) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 11610988677) (lf 3211615) (lf 11610988677) (lf 11610988677)) (node (lf 1044936279761125512) (lf 119858847760436) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8412670172896167501956) (lf 125358956118106) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7047258181) (lf 1103509466014089296) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801122323) (lf 102261695397895) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215908654132681342992) (lf 119858981978166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082885) (lf 1130485979237498892) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503516619794991923246) (lf 936849887629803542) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 50031738707987) (lf 864774699795087384) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 112163071557696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 1130496975293464602) (lf 1744981) (lf 1744981)) (lf 2105565))) (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 8043744281021662281772) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744817) (lf 125358016593996) (lf 141300197744817) (lf 141300197744817)) (node (lf 69825498701855) (lf 134702523875376) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (node (lf 783720904639398026) (lf 8043618185729653817398) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436416069) (lf 126459138850916) (lf 5436416069) (lf 5436416069)) (node (lf 13208400242012188368994) (lf 855758700152094728) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 12147925125) (lf 13690830855) (lf 12147925125) (lf 12147925125)) (node (lf 12282405043) (lf 100064014712886) (lf 12282405043) (lf 12282405043)) (node (lf 7449747535) (lf 1103496267310956556) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 999903577189629984) (lf 2007219) (lf 2007219))) (node (node (lf 12684796045) (lf 954846691000483864) (lf 12684796045) (lf 12684796045)) (node (lf 136902151184537) (lf 8412724209487914467392) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232641470487) (lf 138000118136864) (lf 52232641470487) (lf 52232641470487)) (lf 3219847))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 94566456573996) (lf 11745419427) (lf 11745419427)) (node (lf 14161633475) (lf 8486511196778003169364) (lf 14161633475) (lf 14161633475)) (node (lf 8265145767599913156766) (lf 134703731900490) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 2214731789) (lf 3359103) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580123812) (lf 864791192469504054) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128107132035269) (lf 1130484879457419272) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 5682263784414951669772) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 118209782161559) (lf 1138794) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740181) (lf 900822188511789114) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 134702523645972) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 936849889374634032) (lf 2023543) (lf 2023543))) (node (node (lf 4228112407) (lf 8412724187497681911832) (lf 4228112407) (lf 4228112407)) (node (lf 9224227824150619963546) (lf 8265060189303468556360) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120885273) (lf 138004682096672) (lf 8120885273) (lf 8120885273)) (lf 3326217)))) (node (node (node (node (lf 548869) (lf 3227927) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 819749697295401004) (lf 2617548835) (lf 2617548835)) (node (lf 69823350956063) (lf 119860189937736) (lf 69823350956063) (lf 69823350956063)) (node (lf 1558295504352788506) (lf 1103478676869480486) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 614411) (lf 3178833) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 9150485879449511854132) (lf 11879620745) (lf 11879620745)) (node (lf 125908377215173) (lf 123159664394326) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 1103496271069052996) (lf 7181475939) (lf 7181475939))) (node (node (lf 5570224147) (lf 837769595577647158) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 116560447045686) (lf 11745452199) (lf 11745452199)) (node (lf 8043708269824413548682) (lf 1103492968507588616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 876621) (lf 101165002129428) (lf 876621) (lf 876621))) (node (node (lf 84122774184073) (lf 7084369463003828371480) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 1035930177333149754) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107603027) (lf 1130507970141470742) (lf 6107603027) (lf 6107603027)) (node (lf 141303956185273) (lf 8560199081786545356862) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 112161729380396) (lf 55528894341157) (lf 55528894341157)) (node (lf 864796144299327646) (lf 8265096220299510841420) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832853197) (lf 1103478677137915946) (lf 14832853197) (lf 14832853197))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 32438747504683) (lf 9150593965840568942644) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503843529) (lf 119855224012890) (lf 15503843529) (lf 15503843529)) (node (lf 13134550210374361710628) (lf 1130534363252768862) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 10268876947) (lf 981890277923356679) (lf 10268876947) (lf 10268876947)) (node (lf 12953460911) (lf 123157516910646) (lf 12953460911) (lf 12953460911)) (node (lf 112713566560397) (lf 1130493675819008012) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040902830) (lf 828753601236353050) (lf 16040902830) (lf 16040902830))) (node (node (lf 85232590957989897410068490) (lf 8412616101106624823320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 116561118134336) (lf 12953526455) (lf 12953526455)) (node (lf 117112149942421) (lf 1130507970409906202) (lf 117112149942421) (lf 117112149942421)) (lf 1810621))) (node (node (node (lf 10000343173) (lf 3260721) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 8265123224305089069100) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151792) (lf 1117004865827848268) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 69825364418639) (lf 1130511270421233712) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1302673) (lf 3506547) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 136354743648356) (lf 4899512329) (lf 4899512329)) (node (lf 16577798375) (lf 882806691161735176) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230218758660702340) (lf 1008926169741606919) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550856883) (lf 7379562422871689527354) (lf 12550856883) (lf 12550856883)) (node (lf 14027448523) (lf 1130534357749841932) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 828755801064947750) (lf 2023603) (lf 2023603))) (node (node (lf 120958896783508) (lf 8043744270026546003992) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638576050203) (lf 125357211287616) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038103) (lf 16845832224) (lf 14967038103) (lf 14967038103)) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 3309887) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 7084369478396991160372) (lf 15503581351) (lf 15503581351)) (node (lf 55530505183301) (lf 1008922873220038740) (lf 55530505183301) (lf 55530505183301)) (node (lf 1004422578034032798) (lf 134705074077790) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 3288473609) (lf 3506559) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580074636) (lf 8412616117599299239990) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1044949476249731208) (lf 1130488177992351752) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835916005) (lf 6272559594774731063308) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 819742003801809042) (lf 16644137080) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9002839869819446395028) (lf 918836587021303866) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396644407632502259728) (lf 1130514567077117972) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 909831590682116158) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819095707) (lf 1008889887871205400) (lf 12819095707) (lf 12819095707)) (node (lf 12685107381) (lf 9150503904843137646664) (lf 12685107381) (lf 12685107381)) (node (lf 8120868937) (lf 1130496975964553252) (lf 8120868937) (lf 8120868937)) (lf 3260685)))) (node (node (node (node (lf 286731) (lf 3162395) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 837764095804915756) (lf 11208532131) (lf 11208532131)) (node (lf 96111964126363120197550110) (lf 123158724870216) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 121510733373595) (lf 1103486373450989606) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1663115) (lf 3293521) (lf 1663115) (lf 1663115)) (node (lf 15637717129) (lf 7896161325630509187124) (lf 15637717129) (lf 15637717129)) (node (lf 117111747289221) (lf 126458199326806) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 1130534361507938372) (lf 15369789635) (lf 15369789635))) (node (node (lf 14161191059) (lf 100064887128118) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 8412679167994082541622) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 1103503963624030216) (lf 1679437) (lf 1679437)) (node (lf 630829) (lf 936849887495585812) (lf 630829) (lf 630829))) (node (node (lf 828746454143238280) (lf 100065759117336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 100617327796375) (lf 1116994970625966138) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698586323) (lf 1130517865746268182) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521933496) (lf 8191291225207982391364) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1089541) (lf 3260711) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 8043735273822407524396) (lf 11611185315) (lf 11611185315)) (node (lf 1581121) (lf 8043744298613848326220) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 1130507971483648042) (lf 1843421) (lf 1843421))) (node (node (lf 385041) (lf 3309929) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 98964503085108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503909059) (lf 125359358771296) (lf 15503909059) (lf 15503909059)) (node (lf 1099005867797004484) (lf 5534689829625983565832) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 14295408787) (lf 12885426183) (lf 14295408787) (lf 14295408787)) (node (lf 12953460881) (lf 125356540198966) (lf 12953460881) (lf 12953460881)) (node (lf 990906280989769924) (lf 1130496974353940492) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 131407076245678) (lf 101166210138144) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12550627475) (lf 900803496814116888) (lf 12550627475) (lf 12550627475)) (node (lf 16711622839) (lf 8412679173491640680512) (lf 16711622839) (lf 16711622839)) (node (lf 1098995421161226388) (lf 1130525562596212762) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1720444884563640382))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1008900881645305900) (lf 1368103) (lf 1368103)) (node (lf 5033730115) (lf 8265105231896812109908) (lf 5033730115) (lf 5033730115)) (node (lf 105785658223678075989245982) (lf 1130525564072607792) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1433739) (lf 3408249) (lf 1433739) (lf 1433739)) (node (lf 24741897609229) (lf 7527136373262611120182) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 136354877866086) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 7674728314962298044424) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517438318590189256710) (lf 119856096591962) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 8043645209526441345082) (lf 12550824083) (lf 12550824083)) (node (lf 1695947) (lf 137998641659924) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 909828290939273254) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 9150548914451132366872) (lf 1302559) (lf 1302559)) (node (lf 1414162721943142426) (lf 12885770304) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5839167561) (lf 138002265882656) (lf 5839167561) (lf 5839167561)) (lf 3449251))) (node (node (node (lf 9731907717) (lf 3440961) (lf 9731907717) (lf 9731907717)) (node (lf 1035927981531652258) (lf 7084387492795500675124) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 126458065109076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 134706147819630) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5436219409) (lf 900803497686532120) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 900819989488533558) (lf 4228259887) (lf 4228259887)) (node (lf 58829979623499) (lf 1130493675550572552) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712016103) (lf 7231790286609372577804) (lf 16712016103) (lf 16712016103))) (node (node (lf 963870386419851410) (lf 7895981166252251250712) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 34638307581975) (lf 963872583295090746) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085573321) (lf 1130531059751780372) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798647) (lf 936856486981271620) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966841503) (lf 126454038577176) (lf 14966841503) (lf 14966841503)) (node (lf 12953559213) (lf 8412670170690432434248) (lf 12953559213) (lf 12953559213)) (node (lf 6510157849) (lf 138001058660388) (lf 6510157849) (lf 6510157849)) (lf 3211535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 105564659515436) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405487) (lf 125357748158536) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410684874907) (lf 1130514568285077542) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 81000834017446539126980612) (lf 3342681) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637880969) (lf 954862085505450036) (lf 15637880969) (lf 15637880969)) (node (lf 7822338331541218279556) (lf 1008926170412744794) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1035953273856082082) (lf 1130531063375659082) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 12013756563) (lf 918836583665713159) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 8265123229802647207990) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336231399437) (lf 1103512759717183496) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 855766396733489174) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 101165338640520) (lf 102264782405656) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076653869361651925158) (lf 8412616123096857378880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134467) (lf 1130534358420930582) (lf 14430134467) (lf 14430134467)) (lf 2105595))) (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 954857686116761644) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421881) (lf 981896877409255500) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826911) (lf 1130525563669954602) (lf 1826911) (lf 1826911))) (node (node (lf 647179) (lf 3260783) (lf 647179) (lf 647179)) (node (lf 102816082665643) (lf 7379535399074901999670) (lf 102816082665643) (lf 102816082665643)) (node (lf 126458200129730) (lf 15033253984) (lf 126458200129730) (lf 126458200129730)) (node (lf 1099005867796758692) (lf 828744803935240200) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 14295441557) (lf 1008916277022687304) (lf 14295441557) (lf 14295441557)) (node (lf 3959857203) (lf 126456051843126) (lf 3959857203) (lf 3959857203)) (node (lf 990906280989720716) (lf 138001058463756) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023669) (lf 114361557975072) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868947) (lf 7896161310237346398232) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 8265123235300205346880) (lf 12416622745) (lf 12416622745)) (node (lf 6376054867) (lf 134701180551200) (lf 6376054867) (lf 6376054867)) (lf 17248821441))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 9150611975841031946284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235326147) (lf 9150548947436481200212) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162911) (lf 1130534360165761072) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1695919) (lf 3539321) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 8265006136212335362102) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490495625) (lf 16644030584) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 8191291192222633558024) (lf 1908841) (lf 1908841))) (node (node (lf 100615582834835) (lf 15435874315) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856932) (lf 105565599039546) (lf 169328347856932) (lf 169328347856932)) (node (lf 1958095) (lf 1130494775867523092) (lf 1958095) (lf 1958095)) (node (lf 2040053) (lf 1071957877524906022) (lf 2040053) (lf 2040053))) (node (node (lf 6375612447) (lf 8486484142194890063896) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 12885934144) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967255) (lf 138003608223776) (lf 8120967255) (lf 8120967255)) (lf 3211529))) (node (node (node (lf 10268844169) (lf 3227973) (lf 10268844169) (lf 10268844169)) (node (lf 15637733541) (lf 7896071253637961613364) (lf 15637733541) (lf 15637733541)) (node (lf 112713432342723) (lf 136353669906516) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564942032) (lf 1103496270666399806) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11879456905) (lf 981879282806915079) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 8486421108292781178934) (lf 7449468971) (lf 7449468971)) (node (lf 99739700883462732043010058) (lf 1130496974085505032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638241481) (lf 8559955859918876213260) (lf 15638241481) (lf 15638241481))) (node (node (lf 1677910037) (lf 94568200896536) (lf 1677910037) (lf 1677910037)) (node (lf 11437512780695877238806) (lf 119859250413626) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709085524113) (lf 1130493676490096662) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130743) (lf 936859785516154954) (lf 16712130743) (lf 16712130743))) (node (node (lf 35736342700049) (lf 83571340296216) (lf 35736342700049) (lf 35736342700049)) (node (lf 1548461) (lf 954873080621727816) (lf 1548461) (lf 1548461)) (node (lf 12691900401952093700120) (lf 1130514568150859812) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3326223))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 90117) (lf 90117)) (node (lf 10625756967207516225552) (lf 810742498040643628) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356211759) (lf 9150548940839411433544) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 1103512761596231716) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 106507) (lf 3260747) (lf 106507) (lf 106507)) (node (lf 15637880999) (lf 8265042163909842763828) (lf 15637880999) (lf 15637880999)) (node (lf 125908377182403) (lf 119861129461846) (lf 125908377182403) (lf 125908377182403)) (node (lf 140752589652176) (lf 1103512763341062206) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1543675923) (lf 94566456066055) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 8265096208204882935862) (lf 11879702695) (lf 11879702695)) (node (lf 120410416455883) (lf 1103486371437723656) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 675621310113693716) (lf 7181262891) (lf 7181262891))) (node (node (lf 2214797333) (lf 810731502924365848) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091751) (lf 9150611983537613340730) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322158224) (lf 1130500273559961622) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161192) (lf 1071978769453793374) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1204363) (lf 3326241) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 9150485875051465343020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911309471) (lf 13422805064) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956382669815962) (lf 1103509463195516966) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 13758472325) (lf 3277151) (lf 13758472325) (lf 13758472325)) (node (lf 1044936280432230536) (lf 8412724202890844700724) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14430052547) (lf 126458467762266) (lf 14430052547) (lf 14430052547)) (node (lf 7047258149) (lf 1103512764549021776) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801155093) (lf 102263910383674) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369129474381430800) (lf 981884782781349942) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510062301387) (lf 1130488178260787212) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503584176538449985582) (lf 999900282413105174) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10404224882845061103626) (lf 7822320290746845429784) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115288719541) (lf 918839885556187200) (lf 106115288719541) (lf 106115288719541)) (node (lf 5704933397) (lf 1130500273828397082) (lf 5704933397) (lf 5704933397)) (lf 2105533))) (node (node (node (lf 4630683653) (lf 3178801) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 8265105209906579554348) (lf 15369412773) (lf 15369412773)) (node (lf 869299194305118384) (lf 9150611993433217990732) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69825364451415) (lf 138001058758704) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 647215) (lf 3359091) (lf 647215) (lf 647215)) (node (lf 837765199746654346) (lf 8264979114614571089974) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 57729796874309) (lf 15301689444) (lf 57729796874309) (lf 57729796874309)) (node (lf 13208400238713586335782) (lf 1044909887320227848) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 14295408773) (lf 13690830859) (lf 14295408773) (lf 14295408773)) (node (lf 12550840499) (lf 136351656640566) (lf 12550840499) (lf 12550840499)) (node (lf 6375989323) (lf 1130517865075179532) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 1044949469739221024) (lf 2056439) (lf 2056439))) (node (node (lf 14832279693) (lf 116558433779736) (lf 14832279693) (lf 14832279693)) (node (lf 16711622809) (lf 123158187999296) (lf 16711622809) (lf 16711622809)) (node (lf 14967038163) (lf 134701985955872) (lf 14967038163) (lf 14967038163)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3440955) (lf 1122313) (lf 1122313)) (node (lf 12282290339) (lf 136350985551916) (lf 12282290339) (lf 12282290339)) (node (lf 15235375299) (lf 1008922871877861460) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708973726) (lf 138002266783818) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 3288473613) (lf 3383707) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 7527172402059630149686) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912455598217) (lf 1103464381204840456) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621353597059760200) (lf 666609712812425228) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118208171532435) (lf 136348770959466) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 8043699252721969889338) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553310987325458780586000) (lf 138001058529300) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 1044936280431722544) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375596055) (lf 1008889886529028120) (lf 6375596055) (lf 6375596055)) (node (lf 9224218816401005428890) (lf 8412634141893413404744) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510256201) (lf 1103473179177041956) (lf 6510256201) (lf 6510256201)) (lf 3178765)))) (node (node (node (node (lf 155655) (lf 3277079) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 100067101294636) (lf 2885984291) (lf 2885984291)) (node (lf 34638576148527) (lf 981894678385999944) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765570287405265141786) (lf 1130500274633703462) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1155211) (lf 3211601) (lf 1155211) (lf 1155211)) (node (lf 15637815461) (lf 900818889976905780) (lf 15637815461) (lf 15637815461)) (node (lf 117111478853765) (lf 9150593984532266614870) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 1103503967650562116) (lf 7181492323) (lf 7181492323))) (node (node (lf 10134659219) (lf 864791188308672523) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 9150539923744552026166) (lf 12819226795) (lf 12819226795)) (node (lf 927853687049044106) (lf 1130514566271811592) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 876589) (lf 1044916484389994516) (lf 876589) (lf 876589))) (node (node (lf 101715094462613) (lf 7527091320773662916632) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669479) (lf 12483117114) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933443) (lf 1103489670912180246) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410315284712) (lf 8191291221909447508030) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 9150503889449974857772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 864796144299262110) (lf 954875278302806092) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1810651) (lf 1130500274902138922) (lf 1810651) (lf 1810651))) (node (node (lf 139275) (lf 3391845) (lf 139275) (lf 139275)) (node (lf 58827026571307) (lf 125356405981236) (lf 58827026571307) (lf 58827026571307)) (node (lf 15503909065) (lf 136354072559706) (lf 15503909065) (lf 15503909065)) (node (lf 128108474425541) (lf 1103512766159634536) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 99516071190675) (lf 1008911876090232839) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460909) (lf 9150593966940080570422) (lf 12953460909) (lf 12953460909)) (node (lf 114912724033677) (lf 1103473177566429196) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 936849887898239002) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10671579283) (lf 900803495471939608) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719513) (lf 9150539929242110165056) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510330671253) (lf 1130511268944838682) (lf 121510330671253) (lf 121510330671253)) (lf 1153058959936684220))) (node (node (node (lf 11074084997) (lf 3309873) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 981879283881033772) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231119024) (lf 136353133035596) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 105784551419033653416149022) (lf 1130514568956166192) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1433745) (lf 3539315) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 9150422830154240180278) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 15301853284) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 936849886690279432) (lf 15638257831) (lf 15638257831))) (node (node (lf 1237015) (lf 119856096428122) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 7527136375461634375738) (lf 12282388643) (lf 12282388643)) (node (lf 1712335) (lf 1130485979774369812) (lf 1712335) (lf 1712335)) (node (lf 2056419) (lf 828759099599880230) (lf 2056419) (lf 2056419))) (node (node (lf 120958896783500) (lf 8265105198911463276568) (lf 120958896783500) (lf 120958896783500)) (node (lf 1414164371814629418) (lf 9150611986836148224064) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577650839) (lf 138001460477984) (lf 16577650839) (lf 16577650839)) (lf 3293443))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 7822239241346715402292) (lf 15503646887) (lf 15503646887)) (node (lf 55531042054213) (lf 1026937270387376212) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 138003608961118) (lf 1843297) (lf 1843297))) (node (node (lf 5435957257) (lf 3539327) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 900819988146356278) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 134699301470216) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 6493920523659648335884) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 963857191877664914) (lf 7084324427007554584600) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9002857884217955877012) (lf 9150539925943575281722) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396644407632368042000) (lf 1130517865612050452) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800679) (lf 936853188446388286) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966579355) (lf 8486529178191163850776) (lf 14966579355) (lf 14966579355)) (node (lf 12685107373) (lf 7896161336625625464904) (lf 12685107373) (lf 12685107373)) (node (lf 5704851481) (lf 1103478676735262756) (lf 5704851481) (lf 5704851481)) (lf 3293453)))) (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 837764097147093036) (lf 11476967587) (lf 11476967587)) (node (lf 96114251527134608856825886) (lf 9150593976835685220424) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245066955) (lf 1130507971215212582) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 8265096207105371308084) (lf 12416589961) (lf 12416589961)) (node (lf 125907840311429) (lf 14362165334) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 1130517869235929162) (lf 15369789603) (lf 15369789603))) (node (node (lf 10403111059) (lf 864793387331960839) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 963870382929657910) (lf 16040583343) (lf 16040583343)) (node (lf 44535388921925) (lf 1130525561388253192) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 999900282278887444) (lf 1957999) (lf 1957999))) (node (node (lf 84122707067016) (lf 819738703521300504) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015642742935) (lf 7822320312737077985344) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916739) (lf 1130525562327777302) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410180968632) (lf 8560226106682844512324) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 8265096202707324796972) (lf 12148056227) (lf 12148056227)) (node (lf 35738356162593) (lf 117661435084876) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832804045) (lf 1130514568553513002) (lf 14832804045) (lf 14832804045))) (node (node (lf 647185) (lf 3342697) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 136351522422836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503909071) (lf 9150612004428334268512) (lf 15503909071) (lf 15503909071)) (node (lf 1099005867797004452) (lf 666607513789169672) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 117110136283283) (lf 105561572507659) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446912544912) (lf 9150611981338590085174) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 936861435992506508) (lf 1103478675124649996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 936839987327189024) (lf 974899) (lf 974899))) (node (node (lf 14698111123) (lf 8043699234030272217112) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297241) (lf 117660629778496) (lf 136901614297241) (lf 136901614297241)) (node (lf 9003002017000365523092) (lf 1103509462390210586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1720444884563509310))) (node (node (node (lf 13221601413) (lf 3424565) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137507) (lf 123156845821996) (lf 56628540137507) (lf 56628540137507)) (node (lf 1614019) (lf 8412679184486756958292) (lf 1614019) (lf 1614019)) (node (lf 123710025195735) (lf 1103509463866605616) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1695883) (lf 3424633) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 7822284278442500816950) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028745) (lf 15436071014) (lf 7047028745) (lf 7047028745)) (node (lf 16040911015) (lf 8191237149027105013768) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546404981246148614) (lf 15033171975) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6863008549520194945170) (lf 8265006138411358617658) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972619) (lf 1103472078591655956) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 936849888703545382) (lf 1859763) (lf 1859763))) (node (node (lf 2214846491) (lf 963853891597418520) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559979) (lf 1116998268758081600) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120885333) (lf 134704133701664) (lf 8120885333) (lf 8120885333)) (lf 3547567))) (node (node (node (lf 10268778629) (lf 3522881) (lf 10268778629) (lf 10268778629)) (node (lf 11879637157) (lf 7379535397975390371892) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115941660810297348) (lf 1035944470984310868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510223393) (lf 138004682702958) (lf 6510223393) (lf 6510223393))) (node (node (lf 9731940489) (lf 981868287690473479) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 8043699250522946633782) (lf 7449485359) (lf 7449485359)) (node (lf 58829174300739) (lf 1103473177297993736) (lf 58829174300739) (lf 58829174300739)) (node (lf 15638257865) (lf 7453151215494289850380) (lf 15638257865) (lf 15638257865))) (node (node (lf 1253401) (lf 8043555118842196099096) (lf 1253401) (lf 1253401)) (node (lf 11437260579116744491030) (lf 8265123232001670463546) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709085556937) (lf 1130534358286712852) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986667575) (lf 999906881764573252) (lf 7986667575) (lf 7986667575))) (node (node (lf 999903581552459926) (lf 1035911485635477528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581245) (lf 954873079279550536) (lf 1581245) (lf 1581245)) (node (lf 8120967193) (lf 1103486373316771876) (lf 8120967193) (lf 8120967193)) (lf 3244303)))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 7527172396562072010796) (lf 12013854883) (lf 12013854883)) (node (lf 106115691405471) (lf 9150611991234194735176) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956933029675210) (lf 1103496269055787046) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 11611021453) (lf 3391835) (lf 11611021453) (lf 11611021453)) (node (lf 828759099600830600) (lf 8265105214304626065460) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412634141899923931268) (lf 123159932829786) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1130534361910591562) (lf 1876069) (lf 1876069))) (node (node (lf 14161240211) (lf 918836587893719098) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 8412697182392592056374) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5167996941) (lf 1130534357481406472) (lf 5167996941) (lf 5167996941)) (node (lf 69826438324271) (lf 1044917583901622294) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 101165338624136) (lf 837753102030815256) (lf 101165338624136) (lf 101165338624136)) (node (lf 9076653869361651925142) (lf 109964048269376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 137999044313114) (lf 14430134419) (lf 14430134419)) (lf 2056413))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 116559775957036) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421873) (lf 8412724216084984234060) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690034775) (lf 1103509463463952426) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 385031) (lf 3285391) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 7527109351664846848054) (lf 102815948431523) (lf 102815948431523)) (node (lf 126458200178888) (lf 136354475212896) (lf 126458200178888) (lf 126458200178888)) (node (lf 1892455) (lf 7010438362724686807048) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 13422911560) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959873587) (lf 1035927978309894198) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 1130507969470382092) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 127555697704992) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539877081226) (lf 8043735262827291246616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 8412697187890150195264) (lf 16711622837) (lf 16711622837)) (node (lf 5839151127) (lf 137999715434528) (lf 5839151127) (lf 5839151127)) (lf 141303889002688))) (node (node (node (lf 7231862348606289805445) (lf 3473719) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 126455380754476) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 119860995244116) (lf 1663171) (lf 1663171)) (node (lf 122610245099727) (lf 134702926594110) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 927837191354318986) (lf 3187075) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 103915460059301) (lf 8412580088802280210486) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638077641) (lf 1103458883646619656) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 8560226073697495678984) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 118207768879251) (lf 15436177510) (lf 118207768879251) (lf 118207768879251)) (node (lf 169328347856916) (lf 9150449853951027707962) (lf 169328347856916) (lf 169328347856916)) (node (lf 16040845519) (lf 1130496974890811412) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 8781587019075087368230) (lf 2007269) (lf 2007269))) (node (node (lf 2080595991) (lf 981868288764755992) (lf 2080595991) (lf 2080595991)) (node (lf 102816351084699) (lf 1116998269160849472) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510272537) (lf 134705744511008) (lf 6510272537) (lf 6510272537)) (lf 3227913))) (node (node (node (lf 110511187435657) (lf 3260741) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416589991) (lf 864790091615698996) (lf 12416589991) (lf 12416589991)) (node (lf 117111478853827) (lf 14228111444) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709958095056) (lf 1130517868430622782) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 14026940553) (lf 981879286095626284) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 918834386655871030) (lf 4228243495) (lf 4228243495)) (node (lf 99740291179273090748661770) (lf 1103478674856214536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016073) (lf 8781316788803793485836) (lf 16712016073) (lf 16712016073))) (node (node (lf 18143619768329) (lf 9150359763266782461976) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503480342) (lf 981886981804605498) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1008921229322191048) (lf 1103473178237517846) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781975) (lf 999913478834339920) (lf 16577781975) (lf 16577781975))) (node (node (lf 53330676293657) (lf 136349643374616) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 8043744296414825070664) (lf 1564735) (lf 1564735)) (node (lf 12691900407449786056728) (lf 1103496268921569316) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3178773))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 98967589650476) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 69823350956087) (lf 963880279876485192) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224275530) (lf 1130534359360454692) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 221195) (lf 3293515) (lf 221195) (lf 221195)) (node (lf 15637733513) (lf 900818888634728500) (lf 15637733513) (lf 15637733513)) (node (lf 117111747322053) (lf 8412724221582542372950) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859683) (lf 1130534361105285182) (lf 1859683) (lf 1859683))) (node (node (lf 1812111379) (lf 963869285632622644) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 8412670160794827784246) (lf 12819243183) (lf 12819243183)) (node (lf 120410282221763) (lf 1130507969201946632) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 828744804740546580) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1677893641) (lf 98966247473176) (lf 1677893641) (lf 1677893641)) (node (lf 105015777091735) (lf 1026922978078392378) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229187940496) (lf 134702523662358) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956299961) (lf 1071984267011932264) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1335435) (lf 3195173) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 7822338316140471222316) (lf 1351717) (lf 1351717)) (node (lf 7084410014100092207262) (lf 1117002667207360584) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305051) (lf 1103512761730449446) (lf 15101305051) (lf 15101305051))) (node (node (lf 112711552835717) (lf 3318163) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936280432214152) (lf 1008905279691817012) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15503794371) (lf 14630600794) (lf 15503794371) (lf 15503794371)) (node (lf 57731139018789) (lf 1130534362313244752) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10182836929063844724740) (lf 102263910547514) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702701) (lf 8412724203990356328502) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082829) (lf 137998104789004) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584176538181550126) (lf 1044936278686892054) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10404368998033136959498) (lf 7896107267041817853976) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416639157) (lf 7896161332227578953792) (lf 12416639157) (lf 12416639157)) (node (lf 5704818709) (lf 134702523695130) (lf 5704818709) (lf 5704818709)) (lf 2007261))) (node (node (node (lf 4630814725) (lf 3211569) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 117659287601196) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595545776) (lf 126457528238156) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69825364451407) (lf 1130507971886301232) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837764100167843978) (lf 8412553067204515938358) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535120437257) (lf 1117018059967381604) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257891) (lf 828753600028393480) (lf 15638257891) (lf 15638257891))) (node (node (lf 14295670933) (lf 13691347020) (lf 14295670933) (lf 14295670933)) (node (lf 12148170915) (lf 12214845494) (lf 12148170915) (lf 12148170915)) (node (lf 7449731147) (lf 1130525561656688652) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1044957166320730144) (lf 2023651) (lf 2023651))) (node (node (lf 103364428988556) (lf 9150539907251877609496) (lf 103364428988556) (lf 103364428988556)) (node (lf 9150449853405433594008) (lf 1008911878103760960) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14430134423) (lf 138000520839200) (lf 14430134423) (lf 14430134423)) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 3244351) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503515811) (lf 11543756844) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 123159530176596) (lf 1613893) (lf 1613893)) (node (lf 1008928926708908190) (lf 134704134553680) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (node (lf 846773498580123788) (lf 7822320307239519846454) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 128106595131529) (lf 1130485978969063432) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004680) (lf 6051198665889813790732) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 118209782145171) (lf 9329164394) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 918836585679126586) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396576851988690042896) (lf 1130507970007253012) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 1071957878195994672) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375858207) (lf 123155503644696) (lf 6375858207) (lf 6375858207)) (node (lf 9224227823600260169882) (lf 918844282260521032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120967253) (lf 1130494776941264932) (lf 8120967253) (lf 8120967253)) (lf 3195149)))) (node (node (node (node (lf 286727) (lf 3293463) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 7084387488397454164012) (lf 2886000675) (lf 2886000675)) (node (lf 69823216705591) (lf 8412724213885960978504) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350219) (lf 134702523793446) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1269899) (lf 3244369) (lf 1269899) (lf 1269899)) (node (lf 12416491657) (lf 918833287144243252) (lf 12416491657) (lf 12416491657)) (node (lf 125907571875973) (lf 125358687682646) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024067) (lf 1103509465208782916) (lf 6913024067) (lf 6913024067))) (node (node (lf 10403094675) (lf 918834388870463542) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 954863185017077814) (lf 16040452267) (lf 16040452267)) (node (lf 981897982156300426) (lf 1103496267042521096) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 827469) (lf 828753600833699860) (lf 827469) (lf 827469))) (node (node (lf 101715094462601) (lf 8412535036313332006936) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669463) (lf 102263037968442) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107619411) (lf 1130514567211335702) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812360888) (lf 8781587032269226901566) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597603) (lf 3211559) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 918828890439909420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 864796144030826654) (lf 116561923440716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 134702523826218) (lf 15101305045) (lf 15101305045))) (node (node (lf 139271) (lf 3457383) (lf 139271) (lf 139271)) (node (lf 58827831877675) (lf 126455917625396) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430101699) (lf 14630764634) (lf 14430101699) (lf 14430101699)) (node (lf 125909316706469) (lf 1130534363923857512) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 117108257235091) (lf 105560230330375) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686289) (lf 1008906380545622070) (lf 11879686289) (lf 11879686289)) (node (lf 121510062301325) (lf 1130494775330652172) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040706222) (lf 8191210137324945391642) (lf 16040706222) (lf 16040706222))) (node (node (lf 12550660251) (lf 109961363914776) (lf 12550660251) (lf 12550660251)) (node (lf 136902151184567) (lf 954868682575216704) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098999269653364932) (lf 1130514567479771162) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 69826438225983))) (node (node (node (lf 13221568645) (lf 3326257) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 119858310889516) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620096901296) (lf 13691240524) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 105785658228184424664121374) (lf 1103496269726875696) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 837769594705231926) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094345) (lf 1117018060370149476) (lf 7047094345) (lf 7047094345)) (node (lf 16040911075) (lf 999900281473581064) (lf 16040911075) (lf 16040911075))) (node (node (lf 47832447000599) (lf 14630469639) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 7822284280641524072506) (lf 12282388627) (lf 12282388627)) (node (lf 14966989007) (lf 1130488178797658132) (lf 14966989007) (lf 14966989007)) (node (lf 2056403) (lf 855785095410728998) (lf 2056403) (lf 2056403))) (node (node (lf 990895282450497676) (lf 8412679151501408124952) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1414164371814629402) (lf 1026926276613275712) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108007568553951382) (lf 134703328296992) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3318163))) (node (node (node (lf 9740205143286557491204) (lf 3375425) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127005875298467) (lf 819754095341912116) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042086981) (lf 125358553464916) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338129) (lf 134705745166440) (lf 6510338129) (lf 6510338129))) (node (node (lf 3288604689) (lf 837753102903230488) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 109963377180726) (lf 3288719403) (lf 3288719403)) (node (lf 50033081294923) (lf 137997836353544) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257893) (lf 828743704692031500) (lf 15638257893) (lf 15638257893))) (node (node (lf 963870386017198226) (lf 7379472332187444281368) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9002857885867424645268) (lf 954865384040333370) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912858317001) (lf 1130525562193559572) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800663) (lf 1044939579503476798) (lf 8523800663) (lf 8523800663))) (node (node (lf 12819095703) (lf 125354526933016) (lf 12819095703) (lf 12819095703)) (node (lf 1548475) (lf 8043735289215570313288) (lf 1548475) (lf 1548475)) (node (lf 8120868889) (lf 1130500274499485732) (lf 8120868889) (lf 8120868889)) (lf 3326221)))) (node (node (node (node (lf 548883) (lf 3244315) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 7822284272944942678060) (lf 12013838499) (lf 12013838499)) (node (lf 96114251522628260181950494) (lf 1008916276150272072) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245066907) (lf 1103489671985922086) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9887652990688889487364) (lf 3490133) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637881009) (lf 116560312827956) (lf 15637881009) (lf 15637881009)) (node (lf 125908377182341) (lf 136353804124246) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 1130525565817438282) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013723795) (lf 864793387331960843) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448843) (lf 1103509461182251016) (lf 5436448843) (lf 5436448843)) (node (lf 69826438324327) (lf 7674755343157132083220) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 101165338640532) (lf 7084387477402337886232) (lf 101165338640532) (lf 101165338640532)) (node (lf 135802505322647) (lf 7896107289032050409536) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916691) (lf 1103509462121775126) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 8781587038866296668234) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 8412670155297269645356) (lf 15369281699) (lf 15369281699)) (node (lf 175926223028272) (lf 8412697194487219961932) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810645) (lf 1103496269324222506) (lf 1810645) (lf 1810645))) (node (node (lf 253963) (lf 3162479) (lf 253963) (lf 253963)) (node (lf 90068884532267570048622602) (lf 12080627764) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 117661570236610) (lf 126458870415456) (lf 117661570236610) (lf 117661570236610)) (node (lf 9003056068993060733092) (lf 8559955857719852957704) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10268876933) (lf 954873077803057159) (lf 10268876933) (lf 10268876933)) (node (lf 1466419) (lf 1026920779055136822) (lf 1466419) (lf 1466419)) (node (lf 990906280989769868) (lf 1130500272888872972) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 679987) (lf 936845484885409824) (lf 679987) (lf 679987))) (node (node (lf 14698373275) (lf 8486421091800106762264) (lf 14698373275) (lf 14698373275)) (node (lf 12953526453) (lf 9150548936441364922432) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653250196) (lf 1130531060154433562) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17249018081))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 9150593961442522431532) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 963886875604074580) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 1130531061630828592) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 7896071254737473241142) (lf 3288703013) (lf 3288703013)) (node (lf 14027399365) (lf 16643981418) (lf 14027399365) (lf 14027399365)) (node (lf 16577781927) (lf 8560172030501967134728) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517546408279848181766) (lf 15301640203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 8412580091001303466042) (lf 1482805) (lf 1482805)) (node (lf 16040714443) (lf 1130493676355878932) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 999900283486847014) (lf 1728691) (lf 1728691))) (node (node (lf 2214846487) (lf 8265123213309972791320) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276715) (lf 105561572851776) (lf 105015911276715) (lf 105015911276715)) (node (lf 5839167513) (lf 138002668584992) (lf 5839167513) (lf 5839167513)) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416508069) (lf 102266661453876) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115943859833552900) (lf 14227947604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123710025212113) (lf 1130511271360757822) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 11879456909) (lf 1008889888743620632) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 8265060179407863906358) (lf 3154468903) (lf 3154468903)) (node (lf 58829979639883) (lf 1130494775062216712) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899593) (lf 7674512144379207122956) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 18143619768341) (lf 8264916047727113371672) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 8412697184591615311930) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 114912724066449) (lf 1130488178931875862) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130791) (lf 1044942878038360132) (lf 16712130791) (lf 16712130791))) (node (node (lf 53328528793625) (lf 10201415704) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685058221) (lf 116561655005256) (lf 12685058221) (lf 12685058221)) (node (lf 8120770585) (lf 1130507971080994852) (lf 8120770585) (lf 8120770585)) (lf 3260687)))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 7822320301741961707564) (lf 15235080355) (lf 15235080355)) (node (lf 106115691372719) (lf 126457259802696) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956933029675162) (lf 1130517866820010022) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 13758505101) (lf 3490139) (lf 13758505101) (lf 13758505101)) (node (lf 1044936280432230564) (lf 117659824472116) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670170696942895236) (lf 1008926171754922074) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139264549) (lf 1103503968455868496) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 7748434236364146507923) (lf 981886979388424199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369129474381430828) (lf 8486484158687564480566) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535388872717) (lf 1103463281961631756) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 828753600967917590) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269787) (lf 8043645190834743672856) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 900825487046672448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569923) (lf 1130493676758532122) (lf 14698569923) (lf 14698569923)) (lf 2056381))) (node (node (node (lf 2483134469) (lf 3260715) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 9150539918246993887276) (lf 11611185285) (lf 11611185285)) (node (lf 106115691389105) (lf 1008918473831350348) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701915) (lf 1130531061228175402) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 647175) (lf 3309935) (lf 647175) (lf 647175)) (node (lf 102816082649251) (lf 7822257256844736544822) (lf 102816082649251) (lf 102816082649251)) (node (lf 126458200178882) (lf 15033417824) (lf 126458200178882) (lf 126458200178882)) (node (lf 61029942616103) (lf 8559964864919107715080) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117108257235077) (lf 981896878281670732) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959840803) (lf 12214681654) (lf 3959840803) (lf 3959840803)) (node (lf 5436465227) (lf 1103489670241091596) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 130854232637472) (lf 2007267) (lf 2007267))) (node (node (lf 10403094669) (lf 8265096191712208519192) (lf 10403094669) (lf 10403094669)) (node (lf 12953526425) (lf 119859653066816) (lf 12953526425) (lf 12953526425)) (node (lf 7986733143) (lf 134701314785312) (lf 7986733143) (lf 7986733143)) (lf 3187075))) (node (node (node (lf 73735) (lf 3522871) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 11543593004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1728707) (lf 9150566961834990714964) (lf 1728707) (lf 1728707)) (node (lf 122610245099679) (lf 138001461477438) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 864791191127326774) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 1130480481410842632) (lf 14027399305) (lf 14027399305)) (node (lf 57731273498697) (lf 8781587002582412951560) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 100615985504407) (lf 868359) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387137825643986964) (lf 864793391492759610) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1712209) (lf 1103478675661520916) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 855785095679164458) (lf 2007253) (lf 2007253))) (node (node (lf 4228112411) (lf 119856968712216) (lf 4228112411) (lf 4228112411)) (node (lf 9224227824150620029098) (lf 7822338331533634011208) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120885321) (lf 138004279394336) (lf 8120885321) (lf 8120885321)) (lf 3260681))) (node (node (node (lf 13490069641) (lf 3342661) (lf 13490069641) (lf 13490069641)) (node (lf 11879637129) (lf 105565196386356) (lf 11879637129) (lf 11879637129)) (node (lf 125907571876035) (lf 1117009264277127252) (lf 125907571876035) (lf 125907571876035)) (node (lf 140752589668572) (lf 1130525565012131902) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 14027202705) (lf 94567328989228) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 112162400469046) (lf 7449468967) (lf 7449468967)) (node (lf 99740291233317385855918090) (lf 1130500272620437512) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1117020816129425608) (lf 828753600296828940) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214797335) (lf 774702707247513624) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091763) (lf 123157785346106) (lf 105015777091763) (lf 105015777091763)) (node (lf 8265082710607389065360) (lf 1130494776001740822) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 1044949475108126800) (lf 16577781943) (lf 16577781943))) (node (node (lf 53330676293649) (lf 10201579544) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356244535) (lf 8265105225299742343240) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900407449651839000) (lf 1130525563267301412) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3195157))))) (node (node (node (node (node (lf 286725) (lf 3211543) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 8043600165833586163756) (lf 1335331) (lf 1335331)) (node (lf 69823350956079) (lf 8265123239698251857992) (lf 69823350956079) (lf 69823350956079)) (node (lf 1558297154224275482) (lf 1130496976098770982) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 352267) (lf 3342667) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 109963242962996) (lf 12416589989) (lf 12416589989)) (node (lf 125907840344261) (lf 1008923971389489238) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 1130514570298343492) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812127763) (lf 837769590141796359) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 954863183674900534) (lf 16040468655) (lf 16040468655)) (node (lf 120410416439491) (lf 1103489669972656136) (lf 120410416439491) (lf 120410416439491)) (node (lf 876645) (lf 8559964871516177481748) (lf 876645) (lf 876645))) (node (node (lf 2214797321) (lf 6863008534118911098904) (lf 2214797321) (lf 2214797321)) (node (lf 135802505339063) (lf 126456320278586) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 138001058545686) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 8781532989073698357310) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597579) (lf 3227941) (lf 1597579) (lf 1597579)) (node (lf 29140078338053) (lf 8265060173910305767468) (lf 29140078338053) (lf 29140078338053)) (node (lf 864796144299327662) (lf 7896161338824648720460) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832853205) (lf 1130534359494672422) (lf 14832853205) (lf 14832853205))) (node (node (lf 13758734477) (lf 3342687) (lf 13758734477) (lf 13758734477)) (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (node (lf 14430101705) (lf 1117012562409242714) (lf 14430101705) (lf 14430101705)) (node (lf 6778560549) (lf 1103509466953613406) (lf 6778560549) (lf 6778560549))) (node (node (lf 10182981044251920580612) (lf 900825483422728199) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106114751783085) (lf 1008906379203444790) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793849541) (lf 1103472078054785036) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040902862) (lf 8781587010278994346006) (lf 16040902862) (lf 16040902862))) (node (node (lf 10404369013426501148682) (lf 8265042148516679974936) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 101717107974297) (lf 8265096213702441074752) (lf 101717107974297) (lf 101717107974297)) (node (lf 1531270608053633044) (lf 138001058578458) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007229))) (node (node (node (lf 9463472261) (lf 3244337) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 9150548925446248644652) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 13691076684) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 69825364451359) (lf 1103489672657010736) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1187979) (lf 3424627) (lf 1187979) (lf 1187979)) (node (lf 837765199679471754) (lf 837769593363054646) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7047028805) (lf 125352782151780) (lf 7047028805) (lf 7047028805)) (node (lf 16040927463) (lf 855785093397463048) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283269) (lf 14227767303) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 1116992771602710582) (lf 12148170899) (lf 12148170899)) (node (lf 7449862223) (lf 1103509461450686476) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 828753601907441700) (lf 2023635) (lf 2023635))) (node (node (lf 120956615032972) (lf 954846692342661144) (lf 120956615032972) (lf 120956615032972)) (node (lf 1531963) (lf 1026926275271098432) (lf 1531963) (lf 1531963)) (node (lf 16577716439) (lf 16443179040) (lf 16577716439) (lf 16577716439)) (lf 3260675))) (node (node (node (lf 9739988966106397196292) (lf 3277119) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 1116987274044571692) (lf 12282355879) (lf 12282355879)) (node (lf 46734412161093) (lf 9150593983432754987092) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926440472734) (lf 138002669437008) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 2214731785) (lf 3441023) (lf 2214731785) (lf 2214731785)) (node (lf 846771849111306380) (lf 8265042165009354391606) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035209) (lf 1103466580228128776) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598311496) (lf 6124985642184786214924) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 118209782210711) (lf 16643981319) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 112162668904506) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396644407632502292496) (lf 1103489670777962516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 882809992917844030) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671579287) (lf 9150593950447406153752) (lf 10671579287) (lf 10671579287)) (node (lf 12953559227) (lf 112163608428616) (lf 12953559227) (lf 12953559227)) (node (lf 6510256153) (lf 1103475378200330276) (lf 6510256153) (lf 6510256153)) (lf 3244301)))) (node (node (node (node (lf 155659) (lf 3326231) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 8043618180232095678508) (lf 3422871587) (lf 3422871587)) (node (lf 69823216705567) (lf 1008916274808094792) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610379350171) (lf 138001058676774) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1400971) (lf 3260753) (lf 1400971) (lf 1400971)) (node (lf 15637880997) (lf 112162266251316) (lf 15637880997) (lf 15637880997)) (node (lf 125908377247941) (lf 9150611998930776129622) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 1103512763743715396) (lf 15504023779) (lf 15504023779))) (node (node (lf 12013707411) (lf 981884783653765174) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 8043744286519220420662) (lf 12819226791) (lf 12819226791)) (node (lf 981897982089117834) (lf 1130517864806744072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 827437) (lf 855785094202769428) (lf 827437) (lf 827437))) (node (node (lf 101715094446217) (lf 819738702179123224) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841239) (lf 12483280954) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430150867) (lf 1103496267982045206) (lf 14430150867) (lf 14430150867)) (node (lf 1153058410315284664) (lf 8781695118660283990078) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 873787397950750852) (lf 3227943) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10773348927598900822020) (lf 7896161321232462676012) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 860289795624386718) (lf 9150539935839179931724) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305037) (lf 138001058709546) (lf 15101305037) (lf 15101305037))) (node (node (lf 253969) (lf 3228009) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 12080463924) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503843523) (lf 1026943867457142880) (lf 15503843523) (lf 15503843523)) (node (lf 128108474179749) (lf 5460866824533992112136) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12147925139) (lf 105560230330379) (lf 12147925139) (lf 12147925139)) (node (lf 106114751766673) (lf 1026920777712959542) (lf 106114751766673) (lf 106114751766673)) (node (lf 121509793800333) (lf 1103475376589717516) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 8781587012478017601562) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14698143899) (lf 9150485864056349065240) (lf 14698143899) (lf 14698143899)) (node (lf 12416639129) (lf 8265105220901695832128) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364884) (lf 1130517866014703642) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1720444884563640414))) (node (node (node (lf 10000375941) (lf 3375413) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 9150566939844758159404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 8043744303011894837332) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424395685918) (lf 1130517867491098672) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1302667) (lf 3375481) (lf 1302667) (lf 1302667)) (node (lf 3288703019) (lf 7379562420672666271798) (lf 3288703019) (lf 3288703019)) (node (lf 5436416009) (lf 15435907174) (lf 5436416009) (lf 5436416009)) (node (lf 15504007335) (lf 1044936277747367944) (lf 15504007335) (lf 15504007335))) (node (node (lf 84022336846697872777953286) (lf 14630469643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 7896071256936496496698) (lf 12550824099) (lf 12550824099)) (node (lf 16040730831) (lf 134700106776596) (lf 16040730831) (lf 16040730831)) (node (lf 2056371) (lf 882806693175001126) (lf 2056371) (lf 2056371))) (node (node (lf 120958896734348) (lf 117657945423896) (lf 120958896734348) (lf 120958896734348)) (node (lf 1414164371814563866) (lf 126456722931776) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510272597) (lf 138001863180320) (lf 6510272597) (lf 6510272597)) (lf 3350935))) (node (node (node (lf 9740205143287027277830) (lf 3408193) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 9150611997831264501844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338081) (lf 138004280049768) (lf 6510338081) (lf 6510338081))) (node (node (lf 5436088337) (lf 864774695634010119) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 9150485880549023481910) (lf 3288719399) (lf 3288719399)) (node (lf 50032947060803) (lf 1103472077786349576) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835915977) (lf 7010429357724455305228) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 963870386419859607) (lf 7822194189957278826520) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1499191) (lf 117660227125306) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 1103509461987557396) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800631) (lf 1071961177267748926) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966579351) (lf 9150611964845915668504) (lf 14966579351) (lf 14966579351)) (node (lf 12953559221) (lf 8265096218100487585864) (lf 12953559221) (lf 12953559221)) (node (lf 8120967241) (lf 134702523777060) (lf 8120967241) (lf 8120967241)) (lf 3162383)))) (node (node (node (node (lf 548899) (lf 3277083) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 864785693569187884) (lf 15235063971) (lf 15235063971)) (node (lf 106115691405495) (lf 8486529204579442917448) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245001371) (lf 1103492970520854566) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 9887797105876965343236) (lf 3277145) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637815433) (lf 9150539922645040398388) (lf 15637815433) (lf 15637815433)) (node (lf 8412670172896167502018) (lf 14362329174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 1103509465611436106) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161207443) (lf 864793392365174842) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 963870384271835190) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 1130531058946473992) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 101165136347158) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 828746454143238280) (lf 8043618169236979400728) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 8265042170506912530496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698602707) (lf 1130531059885998102) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 8560289163674697580624) (lf 2056379) (lf 2056379)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 8486457131592242069548) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926223028256) (lf 981896876067078220) (lf 175926223028256) (lf 175926223028256)) (node (lf 1810637) (lf 1130517867088445482) (lf 1810637) (lf 1810637))) (node (node (lf 385035) (lf 3244399) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 7084387493895012302902) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 126457663258818) (lf 1035951068054077536) (lf 126457663258818) (lf 126457663258818)) (node (lf 1099004218327990436) (lf 675614713043927048) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 12147957909) (lf 1008916274136809479) (lf 12147957909) (lf 12147957909)) (node (lf 3691421747) (lf 1035927976967716918) (lf 3691421747) (lf 3691421747)) (node (lf 990904631520952460) (lf 134702523580428) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1666396739890462770) (lf 104465953177632) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120409073901723) (lf 112160387203096) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184565) (lf 963875881829974080) (lf 136902151184565) (lf 136902151184565)) (node (lf 1761367) (lf 1130534358689366042) (lf 1761367) (lf 1761367)) (lf 17249018049))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 125355869110316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161584323) (lf 117661971955796) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162959) (lf 1103512762401538096) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (node (lf 97318390292645) (lf 8043645207327418089526) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012101) (lf 1032298) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 8781532959386884407304) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 84023517546408279781031942) (lf 15301959780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 29140480991253) (lf 864793390150582330) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 1103473178103300116) (lf 1827023) (lf 1827023)) (node (lf 9224480056518695862450) (lf 1044936279760633894) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228128799) (lf 8412697165899917639704) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 136352327729216) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510272585) (lf 134705073340448) (lf 6510272585) (lf 6510272585)) (lf 3178761))) (node (node (node (lf 13490004101) (lf 3195205) (lf 13490004101) (lf 13490004101)) (node (lf 11208532105) (lf 7822284277342989189172) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115943860034904068) (lf 1117009263874359380) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 141302345490641) (lf 1130514569895690302) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 14026940557) (lf 918828891312324652) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 8412634131997808754742) (lf 4228243499) (lf 4228243499)) (node (lf 58829979607107) (lf 1103475376321282056) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712016101) (lf 8191020978444014092300) (lf 16712016101) (lf 16712016101))) (node (node (lf 13745439023113) (lf 8486276976612030644248) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 981886980462428218) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085556881) (lf 137998775877654) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130775) (lf 1071964475802632260) (lf 16712130775) (lf 16712130775))) (node (node (lf 53330676293663) (lf 1116976278525526040) (lf 53330676293663) (lf 53330676293663)) (node (lf 1548469) (lf 9150539933640156676168) (lf 1548469) (lf 1548469)) (node (lf 12691792315561036808216) (lf 1103489671851704356) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3293455)))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 900814490588217388) (lf 12013887651) (lf 12013887651)) (node (lf 106115691372703) (lf 13422641224) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956933029609626) (lf 1103503965637296166) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 112711552868493) (lf 3162463) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044931881714614408) (lf 981883681927544884) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670172895966150788) (lf 1026940568922259546) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806309) (lf 1130525566220091472) (lf 6778806309) (lf 6778806309))) (node (node (lf 1220629) (lf 981886982677020730) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879504) (lf 981884781439172662) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5436448781) (lf 1130484879725854732) (lf 5436448781) (lf 5436448781)) (node (lf 69826438291503) (lf 855785094336987158) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 50031738740763) (lf 105563317338136) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 8412634137495366893632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569875) (lf 1130494776270176282) (lf 14698569875) (lf 14698569875)) (lf 2105589))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 954857687458938924) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744825) (lf 123158993305676) (lf 141300197744825) (lf 141300197744825)) (node (lf 69825498701911) (lf 1130534359763107882) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (node (lf 6862972516324592599178) (lf 7896044233139708969014) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 1117015861346893920) (lf 1646665) (lf 1646665)) (node (lf 61029808365607) (lf 101164196823048) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 117110136316053) (lf 112159515033676) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840787) (lf 1116992771199942710) (lf 3959840787) (lf 3959840787)) (node (lf 6376005711) (lf 1130514566540247052) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 936853181466918944) (lf 2007251) (lf 2007251))) (node (node (lf 12684845205) (lf 8412670144302153367576) (lf 12684845205) (lf 12684845205)) (node (lf 16711688377) (lf 981890280339488832) (lf 16711688377) (lf 16711688377)) (node (lf 6376054807) (lf 137999849668640) (lf 6376054807) (lf 6376054807)) (lf 3195139))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1116987273641803820) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1859779) (lf 8412724220483030745172) (lf 1859779) (lf 1859779)) (node (lf 1008928926708973774) (lf 134703329247300) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1140957193) (lf 3416479) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 9150449851752004452406) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012041) (lf 1103463281693196296) (lf 15638012041) (lf 15638012041)) (node (lf 66527500755017) (lf 5534689831825006821388) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 118208171548823) (lf 868363) (lf 118208171548823) (lf 118208171548823)) (node (lf 169328347742228) (lf 109963645616186) (lf 169328347742228) (lf 169328347742228)) (node (lf 53331750412361) (lf 1130500273425743892) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007221) (lf 8560145027595900534826) (lf 2007221) (lf 2007221))) (node (node (lf 6375596059) (lf 981868290106933272) (lf 6375596059) (lf 6375596059)) (node (lf 9224227824150620029082) (lf 8043699260418551283784) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5839069209) (lf 134706147213344) (lf 5839069209) (lf 5839069209)) (lf 3293449))) (node (node (node (lf 13490135177) (lf 3162443) (lf 13490135177) (lf 13490135177)) (node (lf 15637815463) (lf 864790092957876276) (lf 15637815463) (lf 15637815463)) (node (lf 117111747289283) (lf 8265123247394833252438) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942032) (lf 1103509464806129726) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 936845489248239752) (lf 11543085067) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7449600047) (lf 918834387998048310) (lf 7449600047) (lf 7449600047)) (node (lf 99740291233317385788735498) (lf 134702523547656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960523) (lf 855785093665898508) (lf 7449960523) (lf 7449960523))) (node (node (lf 1677910025) (lf 7896017195049270280216) (lf 1677910025) (lf 1677910025)) (node (lf 101717107957927) (lf 1008908579568877626) (lf 101717107957927) (lf 101717107957927)) (node (lf 941365585509941392) (lf 1130496975025029142) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577650871) (lf 1071971072872398928) (lf 16577650871) (lf 16577650871))) (node (node (lf 10625612834976808763408) (lf 7379508371979579588652) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356244527) (lf 963880278534307912) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794139) (lf 1103509463061299236) (lf 1794139) (lf 1794139)) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p45349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c0b447c981da41dc0ff88210f9221241915085a0f638fc21483051cb20b2c702830f1c4e0834175836f070a36641468d1b1bc2417e030825710561ef43eb80e920ee417c0bd800500cd417e030817b029e415e12b8a4f901622ec4184a0f829e019c481c80511f7236c3eb48f9903a220e46e87fc88531e5c4818883141e109c21487951206220c507879708560c3c213907920f638fc3a787431b320e7482b83b1075e293c2f0897291071e5447d88f920f241ec71f80c903e207b40f48ea91b3236dc083888320bd283e218907b1c7e1e543cb8903141e292c15788f920f2021c8479090a0cf13740404a678a2213e2481d07920f638fc043879720ce240c5098a61055e42145338431212a423e06c908e94cf1e5c21384290f2e41ec71f9067210a10ac187842720f21d3c3a18d99073a415c1d883af14ce17844be5095a0f638fc8339095213310f47395095886241ec71f879714262984157890320f2021c72c909503e23aa46f0906101da41b284ac797211b1e743cc842f20ff0ea4226507d8a96036a83dc797011e41ea833d07f086241f48429079010e4234754909501b20bac18783051c4e39640309066a12b021c3cb842f06de0e141c98e2700c2083417a8257105e1f143f9909520f20cc46f0909901b614ec2a680c501de3a9284cc79d0f36425e045808d03954236043907f086241f484290790f2e4184846842f06de0e4c7138061041a0bd412b882f0f8a1fcc06280dd1bc203840778d491d4a022c83780db1b6e15243018e9aa12b1e743cc844ca11b41843ca80d101b20bac187830520de389c72c8db700c241b4301906901c6423474d50938a4a143283fd07f20f942362868ea50a4a352283ed08520f21e5c3ca8d9920fa3aa4849842b01b20c2c3348e3f0b6e415e8468101020e415a849cd9900be421483c84312126036417583050616396471f808720cd424e84290918f2e424a7efc0911fbd41f66cc805f210a41e43cb87950c86421c04486031b6e02340dd907d020238fc84684312122424e21783a91ce5424683c80d905d6423e18290671cb1423602f8797084e10ac1b782eb061e055c713908b901a083412b90898f9a20ca843c79520bd42163ca81f103d23aa46db90838c06417a840c833018a1f343fb507f8f2e10a4213506f8f2e1e54837507d8f2e41ee18582c2a0f3378483bc1d10f2e1e540e981d51b6e366483ac08d20dd41ce1068256a0e310a46cc506f822606ea833d0671bc141b618d80c5108641ae46d87eea0d31e54078831b10861ef43f780c50a7a417a833c79501da0c6c42188490f7a1f243f78821018a418475490658cca418e3358202910736dc6f09061010a1e743cd87970f2a180c5258a0f055e06940e581c91026205c02780a90f821f2428887f1110613e4062845101de3a442958ea4a0c31e542a1905fa00a3a6a82ec79720b70324065842ea0b311342155057a0a636da82ac2432005414e3cb879520a302340dd504f9f8219927d1c7631f4541363a68743096e12e42ab85cca0970e0c7394429870a39ca213c42901aa109a824c79706261cc406b842a90bb1d7424286330b591f4e3e9885ca04f409c42f50478eba1e3a822c21b043a1d5a821c7590dde1e2a820c161073940fe04e8538a07b1d8c3d9501fa03e217a81dc35b20732344428c8df10a140de3af834106cd40d63bc87590f6e0eb43c750339fc600ba3eac7d510d940b63ac858f205940c63b787b2a05f07ec21b502d828a16ba815c86d10ab238c42a48538eba163c31a81390b5d1f4642984370fa221c2814c8e1204f238c4275025866e0d6a811c14d06ed231e4638736a043046c08c8756a03f238c467501d8fa221641bb501b8f2e0f7c1f0834f0581406646a8852a02f088418682c0a02b0fcc3d5501386160afa2c2c309058115ee2bd80cd0b0940463ad86b0a01f1dbc2028374a01b0f7c7fb900b811e084c18582c085b7084c16d82bea01317242e1811ca00f116c7e150058122154422d850ea0071d7c1da83ef06c940066208fff98961b6c62247938f6a1e4a7fec31f1ff720ac7fcc8db10850f8e3cb83eb07c53fde3cb83e29fbb3f743c84ff58aae07bc2e486609fe70fc43d54ff1896e1dec25a4fef9176202a7f6c5511fd712dc7f4c6c50d921d5a7f3c3e906860d927f2c0d3005d3f8e10a82170ead3f862a884b49fbf154c2874fdd8eee197a7edc78b0eea1ddc25e4fd98ab6036a7ebc62f0a693f563a287510b993f4e3db87929fa31dd43c8489f91b6227a7e7c62f0a713f363ac87929f9715342c14fc98f2e2e327e3c8db11113f16183872e9f8702442a885089f831e643cd86828cef19dc33a87aa9f7f15342c180c90cc93ef668586031a253eee2e6877b1f713ece04884551f653ee62a584d50cc7114c25b465f8cc6035c32f4faf8a963eba7dbc54b09ba12da7dac0fb09c602027d9c5210a9214227d8c54b09ba12d27d7c4dd0b0508e61268239005d3eb631b83f90f553eae31b87aa9f53086415f48ab91be22aa7d3c7550e8e0ebc135839c8c17191430585450f5d3e963698f988ae315c42bc80da9f471e0c3d888cf1f43238c4704f9f9f3e31942e98c889f3f17642f28c569f3b164c2ca802e9f370cec1fe83ca9f33086418482708c0b18ec2c68604972f3e642ec85dd172d3e665ca85ef175d) (q (ReplayFast.packedGroup 6 0x4014725508da11a43e46d181d31b8943e6046906ea1ef155c87ac795219b1724334508d9b0607546e240bd8f2e0c3c05e81d1211a10aa69cca5b1a722972425c9f113fa1c544fa40bd8852433442580bc9a731c5453240bd861e1e743cc8797017a1134213842b072607c472182f9010e34e416680e31cd6361c2a3805f20ef03143f787bd10860c7a05ec2f9010e42d483d830f0f2e09d41c18281084e10bc21881f103da02f486f90771a4a348469490d319b9437e6e28ded19fa434c6c15077810e0b3407190de817b1e5405e8545200a41da866c84b216a41ec18784290f2e38bc1c190cd085d43ce404814ea1e340146d650ef80ce00140a750ed8fca211646e8844a1a302442a480da94971e5c5648a0b055a2cf2425ca4b04ea292c187808b209610a43ce87990f2e212c0e881f103da07a4226842706de09dc6c390d11c8543ae87380c4a1a3436c86850e3a1c60312874c8cd1011439e40490e5919a1fca868cd0100be0bcc0748dc91b4e43440bd810721c71fd47f7814e90970c3c3ce87990f2e41623e6c7cd109543868708db103c635d2870c1db03be364a86fc2f30f2a0c6c8368843001a017c3de8d7f106e401415990dd8e0a363286dc085010e3682525c30f0f3a1e643cb8a4b085610bc1c1844ca1b3152c73350d79be20b2c71750d591b62012525c30f0116412c21481d103e207b40f490cd010e0be45258ded1af236746dd8dfd01da151c84e817b1be20a046784a4b88520c3c045904b219a0be404381ed03e207445258dc51b0639442a390d321aa33f284ec05f213943561408e42a1a7017c01b80e702f6433e033906b818a41ac3eb4a4b88520c3c045904b219a082c17c808703d207b40f881d101ae1e7417087970f2a0b2c52590cf0706109c218831b108640143de883705661c146c6805f20ed433e8678a4b81161e5405680ed01e2292c6ea90931ba1433e17c8087219e210c3de87ef21a3361c735805f0a8e0312867c2f9063d43360f481ed03e207447158da11afe38e46e082f3010a017c2a380ed018a1fbc3de88431c5e0bcc3cb83832197109c864c4310645431e45d881694970be404387950a8a1c1452582b310721f043f880c501da366c3018dd8a0f31e743cc87970192416283bc2f9010e392c6fc8dd11d2a0b2c076854720d9412e3cb90c888531e743cb842920ee022c8259079061e431c17090c984320b1a863d079218639ca862c4d50935430e3cb843d21330e0c2135079a0f24262857c36f086243027fdcffb063542668258e051c4e08240309077011642bc21487972186396418282d91c7e021c17a90c5213210bc1b78257105e23343f980db0a76031284cc42920ee0b6471f82f5010e01843cb81f11d52418406287f30f8a20bc839836f2131431621490c31cb237843cb80e71a3643140f690c72133426421350c78e9e1d0c149839ca18b0c143cb832b0855430e8258e051c4e082483b808b08520b243ce8797062e0b8418582c7005242546db80852186417c0768de0a1870c2c83b808b215e14ec83080db03e23aa282fc2ef00c21e5c062906d0fe610c43e28427105e0dbc12b504ba0ee10a4164879705ba0b7c71f8e59010e0bb482f81d103e207b47548d991bc2418402f80ed018a1fcc3e2882f2096389c83690bda0e64246218836f084d412e82f81d120ee10a416e8e3f010e0b7c72c82ed03e23aa483081ed1b32017c6f080ed018a1fbc3de884305920c6c3cb84312096109a47dc8fb105541c60ed814ea0bf378482f90c31a35417e83b842905ba38fc85e830f1c4e0b7c72c82ed0f2e417c21384312121417e83b842905be396416e8e3f041a0bb41b7905f20e1430e1468e72a1830c6c7fd8256a17f236c41550bda0ee10a416f90bb8f3a1e643cb90b7885e41fc2155077a0ee033c85d50779a9210a485a8de101c2020c3ce90b71c7e0b9c85d81f103da07a47548d991b6e41dc0bd90bca0ef017c83090772136031417a82731c4d42ee21490b5060a1e5c85d50bd8512346a85dd099085542e646e8812a16f352421490b51bc2038483b830501060b243cb879505ae0b1c7028029005a00f484a8db7012a1f8c3de8811216e10ac06b81f103da143c7548d991d36041c30181a4a16f10a484c90b58f3a1e5c17282e9011e0c2c85850af88521e743cb80c70192032c215832f215e0b94859c2e92163084c16350af88521e5c06480cb08560cbc72c843120ba033406382c90f3a1e643ca809f01ee03cc2868ea51bc2113468d8e9b20ee0e0c02e80891c4e0bbc83450ad834a42ae06290a9902623743f84429885239ca853c7bd214b206c100509b820e017c84d50a38f2e10ac06d84310a7607fc06290a1a0d6206a84fc79d0f321e5c2139085885e0c142264429a0f638fc3cb8de10852396421e842706de0e141c18d991c4e017c10682f5050e0a4c12b8e051a3620ac01b80e702f61f263de87d700cd10a683d8e3f08520b2c70290851bc20a3468d805d01da41dc17680870f9207c40f681e91d5236646db906102f6427608380c521371fbc3f887f30f7a1f043e2881b1026202410081a50c7605423e4c2ed0f2e10bc2158385086236640bd87c8a12b07a48295085885241ec71f879701aa0bac1828e5905963814842842708623784848828d1a3542463e48173030205ec6b98d99211f) (ReplayFast.packedGroup 6 0x20bc8948cf905320a3471e8de90d7a082412c512980c2075406287f30f8a20bc3f787bd0fae434c0bd8de900ce0a3c0038e3d0d7a096288ed07b2239449e88f91011bca01842148545011202ac179879d0592449c170828d19f203a483b81d51b81449e85a808b0592447c8808de50852151404480ab017a1e5c3ca874b0e860c2c1638029040e4254892905f01da03a467682990dae377435e8ca3199e13c40538c44a24b07540ed8d9aa23f44046f284290a8a022418e80ab017a1e5c88f8d7f011e0c2c16182c7059200a41038d77212a03b46ba81d320bd447e04482f30e0a083488f8299051e33946bc80e905960acc891c839108a0c7a88fc74b0e861b5c6cb91118d7a333a880c0bd063a4402694c2cb1a51379605e8de51c1d423601a80669bcb02f46f28dbea07740ec3c14de5885202f4055831d211a381c3828d7d00be151404482f30f2e03b40ea80c50fde1ef4421907706460b2c2188de5084e0a341d78cf5220f05ec4fa508d9afa017c2a2808905e61e5c047830b05860b1c1648029212a367c0ed8dbf20b303b483b431d817a416405e8795063a423487ad0051c3143c646e87e4a11b10a405e908d063a43d405587950d7a40148888e99059637e41478e629b6b0dbc83947cf8f2a43c218ed0f503da43e486d908d0d7602ac05e84290f361e643ca85450e0a441c6cf80610d7a36d487b8db1063a0b2416582cd1b3a348c148805119d203a43e78ca519ae18f433c8cb88f9f022c26d80f70a963ee425b80a91b56113c288803909f61324443806b0f9e1f8218ec20d00c20c72883c42921ea1c140f680bd223e441c87b8e20a20f1e54883511f885243d40f690f921b602ac167911ea24343dc74f511f841a0184382831d85e61e5c159883710721ef43e08843105a41cc1b7842708620c7287ac1ed21f2436c846842901560bcc05e87970f2a381c6d08061200a43dc88e8e331c7215140ef8603018a1fbc3f887f30f7a1f043e28843110220bc87a825721970dbc86550f58f2a40147198545002e13fc38a8caca11b07b487c842901560bcc05e8795200a43dc87a90591c0e38e46d08e330a8e423288ec0ed1b8142360f690f71c72180c0ef808900c243e484680c501ba03c40748e3719f2446e26e910aa11b022403087f10fe61f043e28813105e096400981a4a0b307b43cb808f06160b0c163908d085e08c41c2829d03da1e743cc879705220a64170830b20b144660438061041a41bc88bc2b3105a444e46e8838a1eb10a405e80ab03da43d2888c08703da43dc3ca900521f236b470c8e9503be08342a3911120bd4396872882ea1eb43dc87c82f321ea15143828721116e1f1441791131c424456030906ea2271e544ae8ca520de180c6cf50f5810e43dc3ca900521f20bcc6d68e191d2a0184837854703be20bc3e287f3018a03c47498795200a43e46d682f30a9643d474a854703be0314888c0ed1ba1437e3cb90df199d443e3f788db0fc542363cb808f06160b0c84690b4a21b038c169831ea2171e743cd9105010206240e451058f3a1e6c02380490399424e2a49092a16f03143e787f8a13f1fcc062508d811607b43cb830b058610bc16e8385053541e610382c6a0df083412c40ab817a10a4705908d20de02ac06e907903da42dc715910b220a427c72790ff81de371284fc047041a07b487c8da301160bf484f882d0f824434728854d21e9427e0f682fd21fe0dbc84f510d811643f441c88810a96424c72587050c060acc27e82c90a2202a2849c08b0f2a424a83cd06f20f2442e67e910981ce371283cc0bd085241e485b8e43220b382c715820d21fa0bf4030879d0f2e1d2c3a18299051a1b5c72a82e10d7a096441787c5116e296c39090df855a2e1a83ccd8320de037405780ab211a10a487e80bd1c160bf43a5874301aa07a46d18dc5020e03bc0738e4f19fa440486f828d0dae395435e9078a2031e743cc87970e9e1d0c1ce844d084d41e6023808b00c21e743cb8ded0412096441687c10f7e3edc016844f058e00641708045015214ac724506fa11a022c21490fd017a382c17e80610f2e41bc06a81d103da07a46d18085018a1fcc3e2882f1c86437c72a86bd04b2081c10682c71c5541be846808b017a382c2149105216e38ac83c80d9221241bc88051098f2a43e46d190051c961c1487a8e51220f180c6525079817a382c214908d216e38ac106808b220a43f417e80610f2e1d3c3a1842b085e0ea41b79079073a095c06d90f9105e368c3e287f3018a077c2ab8e50a16f1e743cc8797061642da882c797010a021c6d18e2b20a60c2c881c029058d440687e82fd00c21e5c06287f30f8a20bc87f836f085e390c1858e2b041a096435e8e5521bf0a3c14c90dea1ff01843cb825720e6081c715830b058d41be045906ea11b10a487e80bd1c160bf40308797216a34d483d80831c56423487f91032202031421780d120df37140e981d51b4641bc6c15103841a020c17e80610f2a1fc43f987c10f8a20e441782590d7a39548028e4b0e0a0acc1688ded051e390a87fd0ff1a69423605e8e0b216a41ec715820d1a6a10a487e82fd00c20dbc12b882f0f8a1fcc846910181060744880508d9c1642d483d8e2b041a0bf4030836f04ae20bc3e287f31a6a020c87e908d2203031487fc0e11b8943f63ca854521f7))) (q (ReplayFast.packedGroup 6 0x2f1e2a18b3fa19639da558c0f521f2362404687950f2e06ec0158dcb03aa434c29d80db0a1e0c1c53dce770a8a3a12207c08d0f2e103a536ce5d011a0b243cb8df506b20a341438d051c8a29b469d82cd1c62084c1624a6d81d245b487c8d89037a35940818177211a45748b74a4b8f2e459c4b2c1e9085d221619d836f079e0cfc42f88e3109e0b243cb8da920f6459c213842f1b4207b46ba8d9b1b4e44ac1da843d22e2368c67482cb02f60d644c143cfa2d60f3a207c2c5058600a406a9052879f292c1fd833f10be238c467884f05921e743a787430f321e5c44283cf080229b4207808d21f20e6c56e844506520b0c717440f85921e5c6d0840f011e29ea1e7ca4b07f60b243cb8965079e43e46d0840f14f7081c1624a6d8e761d2c53683a907620e945ea8bd314f61d8c3c183590db208943598bc694db1cec3a58b4115ba45a41df8359167e089411487630f062cbc36c86b2910b292c1fd874f0e860cf4442433f8e9e1d0c19f83fb14960f4419e833b110b0ce420790f9079e10044428a6d04ea45a41d08adc94db43e43ce874f0e861e641cd844715b922163a78743110a45a4801839b14d922163ce873b0e9e29ec56e83a506c9103e16487950f2e368404782c50586007c01682130432032c06c82eb06020c342878d9d1b3e368c6db8dad05a6018412b80890a8a348c41980a9114a14443fb888509f611446d5852b1b5e03c4062840f19ad292e1548a4b1562335c20091731b4e45c413a828719d2367c6d1805d01d241cc415917591b6210c19151739b3a0b2c6d18da7198f1cec3a582950d662f1c56e8b2f045245a25e3c3a9074a29ec1148bc69563292c1fd879d0f3210341fe8bd51562369c143844895631cec3a7874b1b3a400c1658ab11b4608a466386b3052a369a525ca4b22d7103466b4a4ba1f20fec3ce874f0e861e641e7840122d6292c13a82870742112456e4a4ba1f20b243a78743149545ae87c82c90e9e1d0c8b58a4b8736292a8b5c74f22d60e948018adca2d743e43ce873b0e961e648b58a6d15ba0efc1de8b3f131e45cc1148b2f0d660a5422451738f361cec3a68d790bda05fc2fa8b0719e22bac26c85aca2d71cec3a7874b0e860e841d482830d661c3c5e343cf8e761d3c3a5874316820e6c1d0827505061acc3878cc6867f0f341e7833f06760ce415487fd8ffa45ac0558ce91b4e45c6149828d1b460b2c6ce41f581de03140fa8562a2d736a468290f91b1245ac69d81bd1aca372c0ba90f91b12372c0ea81bd1aca017c0a788051016236c45d87fb106245bc83980411c2609dc6fa516b85a20b346fa82891c891ff68b58da91b9643e46c480e702f61ff287cc1e721f11ff68b6805d00ce1f5c3ec88db11ba20ac3fe90731c2645bc69d82d1059a37d41398e44a2df06f40928d64a2db00cc01a8d3b037a35928b5c05d010e1e5c8b380ab22d610ac0e881ed03e235d46d88d9b01ce05ec0a7880b11761fd406287cf8a861f3a8b5cda722d30ea41da8a6c8157459c3cb81e9229602ac215516786260c1418e40aba28a1e7439d874f015610f41b38aae815707a43ce879901560c4c85a844ca29707a487c874f0e861e5c18b831d062642d4217914b0739459619d840d0799458e0bd81771aa14586189915f8a9e1cb2470c8e311c240f28aec7fd11ba1f628adcda10e0a36b27decfbd19d145662ad872ca2af0c5c18e91558626454e2ac872ca2a3153c06d514f85da0bbc703514d8d761ca28a5c26b0e5141263cb842704d641228a4c54321e9451e3cb81ed070a10ba8a2c10d212935566aa81751af1450e06b872ca16b1e5c85a513d83da44f28a0c317063944fe6e881d51b1944f61c281689a730ce469c5125a24a35d40e98d76a27707446e081d303aa368487c8d7ea263236c41b4d29a26234a469851398f2a4014719505f811e0c2c3cb82c3058e0b24103905ea26f233441751359afe356c67c913382ee053a898c2d3059a37a2897c81f225b23343ed508d80c2423288fc7051c31437e0bd81fea04f1e542a290f49c03017c06290e702ad1ef60808107223d0c7605e87950f7a43d43ca900506391f1607880c4863b0c743de8e62863b1ef418e8429017a1d2c3a1912b0f8a0a3c14686d7219636346858e990d7a44bc4f84d3986b2409c1e647c58f7a02ac05e84290f3a1d2c3a187c50dae34e46fc8e01225a1af41708de921be296a69cc74b0e761acc14f912b1a7144b604887970f2a0c2c163802d0a1e035c85ac42b075210ba69cc795200a3a6489686bd1a72330485a86a501e6011c74384d901011f163de831d085202ac1798795053240146c68df91a1603a401b912d063e018442387c50fb6019c897c17b1ba144b616482cb20f638ca894d0051b19447e84a8d9ea23b035c21751019cc6432e3ca9004a17b40146fc4de581da03a467647bd815602f42148de52202447438287bd01da03a4894829919d91f0616782b28f7b10a488e8705223e44046f28545011202ac17980bd219607543de82cb22520a3c6dd47bd841a01843cb82b3106e20e43de87c1108620b485e831aa2571e5c1de83af084d44a63a587430dae44446ee50cb80c20bcc3cb80c50fde1fcc3de87c5108620bc8659072a24f40e43c1511da23e44046f280610852151404480ab05e6449c83d911d1b82075406287f30f8a) (q (ReplayFast.packedGroup 6 0x3543cb906d0592103c6bf82ad220e2d726a5d0f903d6364c89481e91b120bec6bb80e7033a02ac0e880d701aa033c02e8795237603143f788db0fc6352c6908033012e025428882c90a1a103c6c68d7f0e0a46f63968d988f931f243f74d4ba1f207ac6c9912903d2362417d8d7701ce074402e80d5237603143f788db0fae06f46a580350302019a8ddc087010635fc8dcd1a11a4144a63ca8543225146de0f480d500ba0dc48b68dcb01ce05ec03387d70fb2236c46e87ef0fca46dc05b82ef05ea3914718840f23420b2404a8d3aa36f07a46e580e703d639f40e8805d0f2a401473b8089236b150c06251b39c8a0dc46c151b18f2e0c144b251af820e076c04383c906e2068c8c391ada1d220528d5ca6116ad20fe452883ea3531e5c6f68e2b011e42c28d3d1a71b6d463e109918ea34f0f2471f4879919a21e28d2c21305c9468e085913ca343022c3cb82d90585467e183872ca33b443c062519b91ba46663f880c4a1530f2406290a903453f1e06285691f8e1fba8cbc0e71b7d465608281031b3e43e46be51939c560f2472250998f2e42628c8c08f2255463e3cb808f05ae0b128b4c17722d1463689781fea317017406f809500d2462689687e6a30f041c0a751858f2e460e0f483050855460604382b0a2ff414c08681cea2fb100421a517b86020b1a895c797225545e687c874f0e8606448a2839aa2ef1fdc0628543219637428b9c8df10c145c602e80e703aa07fc0a7916fa1d2207a8b5c8bb1079458e829810d21f2458c6a59169830235da8a5c89310d61fb2469c8d310e142de85b8892a257086418482c6a23320fc00c9117914a1f2a883d0f901ae07ac3968d930f5a366282cc047039d412e45d87f4a09341246bb818719c941260bf817d19d93fe63cb843d084d331e3b1878297ab239444dc8df11352f4e874883a91a72354469492f8fee031242fcda921f236223ead0f91b4d0aa619c835a81571e543cb80ab0faa0aa4663892f21f2217c7228d8900be372c07681d517a6035406b81eb1cfa2f5471882c7209600b4709850f05de39dc044854320ed2f565ea8fc98e5a3a125eac5471f912f4e87c885f1b12372c0ea805f1c8a331c3ce879b0f2a1e5c0dd8029005604340e78bd51c622f4c8a98e851f9214ec2a2850f1ced3f26176808720b12f4e7228e3105da331c3ca80d90a1e39dc5e983111c260f3c88c4bd39c8a38c4176808701da2f4c7424bd5a1f236240ea80ed00be1e543cb840f058e029c06c82eb061a14347428e7701122f4e2a29076942f0b1c718485fa1f21e743cc885f142e331c3ce874f0e860e841cd8267209609d41d482e11421217e663879d0e9e1d0c2188a1114c20e841cd82672096217a530c4310f2e2f4a497c2a90f2e36a44978a6108622f4e56e8bd31f9120de41b8ff9063529863cc879d0faa0aa46d4892f142f1124504c797209124be49780d50faa368c1548da905e202ac3a7874306de099c6cf839907420ea4504830d1b6e366c2198bd50f5a43dc6d84a118f2e28445308401142d28260308da121b6083488b9072925f0aa43ea80ab141224bc6cf4a099b52331c3ce87990f2e412c5049107142229842008a1707521112883c79d220d28266d4879d1412441e17082751b4d412656e8b5694131e5c5048a10925f1f54154879d0f320944224892e998f1e74047808b05ca23f2497cd9b0552367c03087d51b4636a417880ab0f2e075c21980ed16ae24bc5ea831b20da1034423853b119a20bc12e872d0e3a36da154c7d50552455c6d1485f84ea0b823eac0ab0f2e1f548b3885f03d2452c215485f81561f543cb885f084e2d0621e8da690bf02ac8a580ab0faa366c8b3874f0e861e5c21581ed1aea217c1ce912b0526441c674485f8f2e459c21581f11b6207b46ba81d1019e366c139827d2092412c6ce8ce90852368486d854705f2434a3eac9f90faa36a442f840119ad1f564fc874f0e8643e4663827b07421f5456e832b141329842068a0895bb2b741fe840d17a92b765a0840115b91f563a5873b198e0a1c14a86b321f21d3c3a1827b074237d4740885f0faa1a8c59747d593f20c5c19d87d50799217e8a58bd08fab10d43ea885ea2970cac52e4cc7a1f227e43a787430736331c1958a6122962822663c74f0e860e6c4fc8cc715ba2f548a5c40d1cb9331e3a78743073627e472e840107fa2d025e9c405158d02ae05589f98f2e2e2a4c1c2b7107623344178885a0de0f3e35d8726867f07b41ce42a9a2ce07a48a590b51c8502ae3a78743067e217c471884f079e459c154888521f2292c1ce826b01561ca418e40ab8e761d2c139827f0d6602ac5368229198522161548da68ffb1db431f87b285530f3c8b382c920f6221419f885f11c6213c3ca90b52256451c0e881e903e2366c6ba8da121b636c4154917119d205ec4fc898f13b60e94322898321a629b21e7c885079e0cfc42f88e310da1ff47228bd3050e37d421a8cc697a70f3c72e47fd910a0f3c6d490f91b120b242078e3105520cfc42f88e3109e0b2c1668d3b037a359408187fd14db0ce41ac4885879e0cfc42f88e3109e0b241b7833b110a292c2078e31055229b47098ab19cba09d413d8df505963912536c36f14960b242078e31010e43e46c48e5d14da0b2c1688e451a760a4c6828ab103a207ac73e8dcb21a6) (ReplayFast.packedGroup 6 0x46540d147c3855605ec07381d101ae01743ce879906e236a472e8a17010a041c8e981ff0892207c46687c30fb620240a885b721ea01a400c84bf089e12d287ac037050e37d21ffc43107fe474c87a4a1781aa033c3cb8207041a285a8e9c2ab0f2e0dbc21383711b52041c0bd80e703a2035c02e91d30402207c46687db1012471c0a884bf0b6e132473a91d788a612d28e9c79d0f360aac0e5879706de109c1b88da9020e052c0f9817b03a201743ca866b0cbe16dc0a8880511b61f5c8e384bf0cd6035c06486731cf613242be852b1ce9471e0bd91c181ce465e02e806ea32b1e5440a8813119a2374404881d02a245a610085b70cd6197a87ac4310f2e0ffc1b7842702f6039c15581d100ba1e743cd8d9f1c26021408383fd080a266c0e481a3027220544098b6d119a2374404881d02a2173c10050f3806e019a850c0330129242e0bd80e705de283a3f2ce3f231e38121ffc3ff08071e743cd82ab039601740bd81d10806461c40288db0fae202c45d883102f6039c0e880d701aa0174507806705de0bd417e8007006e46a412d91a10d761cc471f440382f6039c15581d101aa283c17782f51b4646846d043ff855605ec073814b03a201743ca8d9f010a041c8c3880b101222ec46687f5102a068c0d290f5010a07443a787430c0638840f883a11c2629841ff84f501890aae0e880d701aa033c3ca874f0e861e5c87c81e903d6242c8e3840305560e848cb8e131c4236fc8ed91dd1c0e103c16382c9005a143c70c80890fca10cc8e28e0b2382468445d8d2d0fd202523f2c17b23b6465c0ff91711042465445d8d590fd206f404a8d2c8557035c06a919121421f948eb82aa8fcb021c04491388557464420191c703d2074402e82ab1c623704073817b22d203143f987e5119a00148795169a322035c06a82ff0e5a38fa3f2d1c7232237040bd80e70f910aae8e381e921f2074402e87e5055645a40bd8dc91b96434c17b8033018a1fbc46d87e3012a0b348e942ab8fca100c8e381e903a20174155800522da053c17b90ea8fcb037c3f251cb80ba433a7e4c2f705da3912155c1e903a2035c06a805d05561f943e480c505ee0be47e447c980ba1f22869cd25037a35423f2c19d0156035c06a80e701d63754692909323963742155c19d0156074402e80df0fca0aac86747e581be100c8e381e903a2035c02e809523161f9c3f284bf119a237440487f102aa03142db82f705f23a1436984baa14346448e381eb03d2074402e8e7d1bb238e4073808705ee434c06287ef11b6206c85084331cd609ec72850d383d61e548ef4403a38e242c0f581e903a21e542018e211cfa37648c88e391cd6021c17b82751bfa434c8efd1df23c3401474a51df81ae03542a291771d5139ce3828e948807471c48581e903a2035c06a80cf00ba1e543cb8e73232e384c6df817b2292476c8ee8e07081e0b1c164802d0a1e3864044840311ba1f9404a8d2d2342382c21982f120d9100e3f8881d018a100c0ff51dd9216476c8a491c71b7e05ec0f48e13232e074402e808705ee433a8edc033006a34b40de8d58a3b3017401c84cb00d145263ca91489ce7035c06a8e7323af151c3969060a3ab0bfc71f51d384f637128e5c705239142f621983229ce71e5473991cb217a09d48028e62a17b1e5485e51cb83d239cc59f9191239644e28e8d0051ced472e0438e73238e07443ca82f721a6470a739d191238e067405581e903a2022473987051c62370417f8e2f04ea434c6f44e7386de472c8e886d31c0a09d473951d181ae03541388731042238128e5c0892322471c0f481d101ae03548bb8e851bc238fc17b90d2a38f242c0ce80ab21f235f48c88d7f219636343828d992377035c06a91778da61cc248ac6710ad1242e0f581e921f2074406a805d122a45dc6bb8d891b26039c17d9129121646ec06287f3119a20bc83cc0d5019e1e5c839825720f235fa485d0f903d245dc6c482fb1aee039c48a874f0e8609441d0819d015601743ce87990892360c219890b220d45de03191cb22ee039c6f28dc4a2ef24540f590f903a201748e382fb141e45a40bd8d511bb206f46928083239e20cc4529176a39f0354067879720e6095c83c8dc0941f017487788a51066095c0098007141d472e48a81eb03a20354067805d0f2e471c17d91cf239637640bd90ef114a20cc839825720f238e2877c05d0fbe203487751cfa38e0bec48a81d101aa017407380df1a4a06f48d08d511b8205dc0819073149e053a8e5d1c705f624540e880d701aa01748e588bb0fea20c412b825d00221aec0628731239b151c83051cba38e245487c81e90e9e1d0c12883a1239647048e68b44a1cb439412e51cd81ae03543d691c8a39720848e3891521f207a43a7874304a20e8406b80d50f2a2c8c8e287ad214247263968de0a38f245487c81e90e9e1d0c12883a103d6074402e879522da372c73e80e702f6019c3eb87db0fba236c46688bb100a207c8e08155164618fc10051c58f2a1e5c59184011581470e8028dd0a383208440581d100ba05ec0aa863b040146fe45d8866a36f37048c78dbaa143074486f4915a36e24526a5c0c52142081248ac19d015607a487c805d0f3a1e643cb8d771b12039c17d8d4b089246cc2199107122a10344995107a1f235dc0f48d89086607ac6c9912903a2)))) (q (q (ReplayFast.packedGroup 6 0x10cc8ba4a178d8e395238bc3c916e50ffe1ff81ed0e2e24ce49982fd05fe384a499ce2705f63a1238bd07907fe07b438b82ab03a20354067805d0f2e24cc6db8de11d0a3aa48308085018a1fbc46d87d7142e38fc16382131c0a061c8794a17855636dc04281d100ba418406287f111ba204c3ca83c92106069a499d07907fe07b438b82ab0f2a24cc7108e7d1b62285c71c83c9236e46e62a291e0a36f285c71c820d055636c404281d100ba1e5406287f111ba20e415b90a18e0a478250bc2ab1b6202140e880d701aa033c02e87950f2e0b1c01682070426143c6fe8e95006e15148db4933a0f20ffc0f6879d0f2a1e648508449237224cc8de8a171b7e384c70c8e0b0f5a47aa8d4c433177d285e8f387990f3a07b422480d5019e1e543cb82070412285c16391a90f5a370471991eb8866180c5df51e78a8e074402e8085018a1fcc466882f0fde236c42187990f3a07b4224825706de47bc3d691eb23ce3744301840aa3df035406787971c62391416191ed85920c7a8f5c7ad23ce10cc8f5840aa3cf02142a38795177e479c8f5c6031c9524ce3cc879d07fe07b42248547055607446cf8da91b36368c3d684331266479a8dcc3ff03da42842a382ab03a2021c8dc8d9f1b52366c6d1843323cd42862a3907905561e5485080ab1b3e47ac802915aa3d70aac0e880d701aa033c02e8797058e468401682071a46020c01991b7818a44066f887ef0d76236c3eb9100a143151c83c83ff03da074406a80cf00ba1e5c04280c50fde1fcc3fa88db119a22ec3eb882f114646e48de90a11b7e372c6e88dc1236e1eb430182c721e6194401491cf02e616dc1b7816ca143151c83c81d100ba021406291b9237a1fd445d88a30fde236c3f183ff03da0354067879723da1eb48f586031c660b0c8d082c9214234fa8f6c08501aa033c3cb8e310586468416490a11a7547ae0e891c38cde19328dec0d701aa033c3ca879709d6143c01682c7227146e62a3907903a2017404280c50fe22374440883907fe07b43ca9005010a151c8948e13142e39dc3018ad78e0a2b5a894c7970f5a0f243808b8c9b2f1e543cb8d971b9542063828b76a0f30ffc0f68717055603543ca879701ce03a406f80eb1b36372c6ec8de11b8a34946ea91a1212637046cbcdd107921c143018b7687ff1c5c1ff82ab03a20354067805d0f2e35d46be8d93010a41e48948d971afe0b1c01691c91b320bf48408df101d2037c8dc8d82a103035c3a1874d0d76173425e4df1a10209626cbc3ff01ae03548de83ff1afa0bd438b8d93225241e41558d75010a074402e90cb1b1a180c3828d7701ce03143f888dd1072220456bc2b30e2213f238bc3ff03de35f40f88d891aee1d3c3a183a101ae035438b8a61081646f46c384331b0641e41558d75010a0bec07381d100ba2b5c41988a50fee031427a90cb1b192b5e17d82590d7a0a546cb471787fe07bc6be9079055635d404281f11b120bec6bb80e70e9e1d0c1d081d101ae035402e879515ae096435d87170e62360c6cc90051b1a151406287ef0fe2236c46e87e3107237c46bf83c90e0a0ada38bc2ab1aea02146c481d10f3a1e6418b8449141247246cc871723cd41e606a80cf0f2e081c10682c71afd2b5e02e83ff03de07c46c482ab1aea35f46bb80e715ae0bec41588db108641e419191b2a0f307bc1ff8d7701ce0aac6ba80851afa07c46c482fb03a2017441988a50fee031441788cd10ca20ec3f580d701aa37c46bf820d0792104c15b8719237937c615581ef1aea02146bb80e701aa033c3cb82c323420b248508d2095af021417d81d101ae035406787950f2e41e4419882f114a23343fb8865018a10441e48d7f058e00b42878d8d0a8a46f23dec7950a8a470a1ffc3ff0f7a37c456b83ff1b9547a63828e30a3cf0bf402e80e923cb03148bad1750fdd472606b80d50e592b5e1ff82ab1b362b5c06b80d51b9210f48e291c8a3c70b1c6e051c58e260c728b8c1f11b95440625b84bf00d53fe62e684ba918b237c462873695af1ef41ff80d701aa1e5c213836f15ae0bf48e44df18556366c1b882fb15af052c0e8805d00c641248c3880b117620c48e747bd87fe36fa205c7950f2e47141fe840516f5100e3ca879715ae2efc2068b5087ff0ffc20584031be21ef41b78ff91c1d1ef61ff840b08061ef484dc17b22e137c620580d701aa1cb418e440382f6039c02e84031be2426c40f8821119a22ec3ed8809105e2124033817b03a2017400281510b6e05ec07380d701aa017403784bf220246a417a906f23bb1aec25d510181ce0bbc191509b82f6039c0e881fe9be305ec07381d1231a43ca201c40306de07c40bd80e70556074402e8ff91b4e39ac083909b1be243cc3eb88db100a16fc0a8509b8556369c042817b01ce074402e918f1c5e426c17a80c50a864402879c05d21e5102e1ff817b0556102c8f191dd1b51478e0e8840b23c605ec07382fb141d478e20582ab07fe05ec6cf91dd820e45c23e1c3c90821102e0a582ab03e60ffc3e1840b1c2534b689688468817477469682ab1b3e0ffc0bd80e703a20354067805d0f2e07fc87a882108160f2445d8e0710920b0c8d082c90636382a8eec2ab1b3e02141ff817b01ce074406a80cf00ba1e5c0ff90f510420f2445d8e070fd2474e16191958592428287ac107010a) (q (ReplayFast.packedGroup 6 0x1e548028b8ea41703a406f8d34971f0c34188830705d6036402e8e331c963864074820d0f2e1c9c35d8df10c8a2e3a904c8890ac9481e1e78df0a3871c2c15b51bb9c9638cc1fd879d0f321e5c07b8dd10892451e69f82e5059a283288cc79d0f2e023c16182c701b6084c8dd50a1833e06848a390a123860c4c88c8e7ca387364c0f98797223239f4217842b06de10c484d8dd8a14342848e183132409470e8fb90a10c06451c0d081f30f2e437473b8313085e10ac1b78431213637428a3c19f2386446473e8313228e39aa88cc0850f2e0f2471c808f22560c3488c82c71c423a5410382fb240e457c74f520780ba03ac29e914d1be147f62ac8730a387428490283130c06470c8fbc5550e59470e73b83132385477e189872ca387451c73150a18c06067c04287970792480c047912b061a0b1c103911922be42828ddc0f705d144663cb808f061a0b1c01687950aaa143a850c05d1d2638642ac80eb0a7e0bec3988d318d7637c25b2c54f07ff0c3439642ab818a00dc8fe41f381aa035c15581f301be03ac1ff8d231b5e424c39691f689df38e46988e370c06424c71943ff83e603a407383ff1b8a13bc8618dc889df07cc07380df1a4a03ac6ea90931ba20ffc8c88dc12392378438287950f2e372c85083c908a22ddc6e784ef0a562d92850c1f301ce037c69280eb1baa424c6e883ff232237048e48de10e0a03a46e280b10556436c6e58d97079237640f78d77020e42841398dbaa143017401b820b22320ada0f9c3ff01ae03543ca81f3200a45dc8fb47c19b323a1408383c9035107ce0f982ab07fe464486d81d101ae035402e87950f2e1f040f881ef21ea472480290a12386204c46e87f1018a46f453d83c916f62ddc8dd87191bc1470e0d281a7020e0f246c450a181aa035c1ff81f121ea0aac8c890db03a2017484890a101892ac655891f28f830ffc8c891c32392035406b90f508520be43e090c31c5d470e8e483ff0f82477c0f982ab2322436c0e8805d018a470c86181ed08520aac1ff919121b6074402e80c50fe2237444081f30f2a481c8029209002a041c8f98d8ca413481c6e48795200a0aac1ff919121b6074402e80c50fe6233440487f111ba22043f788db0fae07cc6c391fb02f616dc90491f31cc5482606b805d089e002425a84bf00d1481e1ff91911c5d470e3f888dd1102204c86d81d10f2a069c0d2801523860f24742900523e639da8e1c7f51176228c7188dc11c7238fc3d691c29ce71eb473947f98ff203128f7c3c9167f1c145588b3ea1bb364c3018d8ca13b3aa4301908683e70ffc0e880d701aa1e540f981f103de43d486e9169200a45dc53d83c9237a46ec84e51bd9b3215146c651bb80ba47ba8b4d19122ee424287ad0f505ee0be48bb8e84a1eb4644718917723a943760f981ef05560ffc8c890db03a2035c06a805d0f2a03143f888dd102620e48029177214243d40d18013020e0adc86e8d98a1eb07cc85087f3119a20243f788db103607c431c81d10f2a06841e491691b9542863f988cd10121fbc46d881b03e20ffc8c88e3121ea370284ec7bd1bc1424689c85451c7d104e8ea91bc83e70aac1ff919121b6074402e87972406477c20981f3214210a417c80c50fde1fcc46d88cd1036202484e8d932122376284ec3ff2322480c155841303e6428421482f923be436c0e887950c0640146e88d8d02f64272850d1bb07fd104e1ff91df2322480c15590db03a201743ca81ed240a0f2417b80c50fe2237440988392392068c00982b1056e0b2420990a11d51104e15583ff2322436c0e8805d018a1fd445d88670f82032406a8603210e1eb420984310665477e06b80d50f2a1cb48e691dea40b1e5473e90050c0639da901d1390c0638e28dece3105f23a128b4d1bd02f645a48fd509182f607fc8489186a4031eb420a51ff818a47f63f788db0fae01aa8fdc05d02f605428fcc27b04fe39ba8fbc3ff23220aac8fac0ab22b636da8f9c70509fd43d615583ff232236840e8805d03de35fc0bd918721ea0ff40ff51d585ee47528f8c79d0f36072a8f7c17b21e947ae3388fc6a3cf44b444647c187fe035c06a87c123ce39148bb80bca3cf1f0406b80d523ce43f43968e58a3cf0ffc8c887c11c560bdc1558da30792436c0e880d701aa01743ca80c50fe223744098839110240147258ab122ee39643828b3f856a1c4427d4ab185ee0f2400a8017035213dc15b47c181ae03543968ab11bc2017415583ff156202f48c891750f822cfc3808bd8a2e31e548f04bd98dfe44e259fd0db015637040e883c9167e20e446e87f10f7a031259fc2cf05691f068c890db03a245c46d48e851c6239f45e380c50fe2237441c8881167e1c1430184ff002e1f02558c7990f3a0ffc06b80d50e5a02f4224919105561e543cb91e715622f645de8b5917a20ab471f8da11c621eb40d0840d1c7207bc84d8d7e956346442198ab11c61479e1ff919101ae035439680bd22ea1e643ce84490556074402e91e721b61e5c8368bd916b22f4438c91a71d09479e2198e8523ce151459f51e785560ffc8c890db03a2017483b51e382f6461a8dece7d03de36228dbc7ef0189283621983c9141945d67e482f11c61420e06290770fde236c42190bd1c620b2c6fa43ff81ae035439683fea0f303540678797040e08348f15061818a) (ReplayFast.packedGroup 6 0x49964999264a09f1e548275265924a1e540f9925b0cd216dc8f6808500ba43dc6c4810703b605fc931c0c521ce0542930c19d0f2e074c8928dcb072610ba92fc79524bb0244287525b8aae24928f6c92503e61d3c3a1879707f647b406e80e701d2037c6e2925307923494045855724aa432c6e88dbf21ee467c1d08d771bc249661b892578e0a2b1a92ac30301b5494e6e091951a4949466a191951c6d352671f91951a912cfe409883911022cfa8f6c795200a47b2927c541249b489c843524b8e160ac2923c4c50ac548ce04887950a1e115428683032432036c07a8fcea3db47b41e481dd124a02140f9805d0f2a48cc29d86690b6e491c87b8d8d020e05fc0a892499012233440a81a2a48f47b491983c90f2e13d45c5524588662d5a037c06f247f44bc1025233a3da0bdc0ee8925010a07cc02e8795018a1fc43f988dd119a204c41c8881101248fc59f90f70aae48cc6c6523fa3da0bdc04281dd00ba03143f988cd101224942ab9243244e48fa921c79503e6155c33485b700ba48e490ec10724394906181872ca47f1e5449281f30aae19a42db91ed05ee02140ee805d018a1fcc4668809246e08344c19213247148f68908d90a47701746985239a1ee36624c1c1dd010a260a918c05d001201aa59fc3c905ee07740428b3ea45f156c913522b8a9a156c75251ed8f2a40140ee892503e6489491591ed0a8a424487b808f225646f481383711ba2242c9178e4aa3db48ac17f81dd124a02140f9805d0f2a03143f988cd101247b48c890f70aae48cc6bf51eda45624949149231124a077417f808500ba03143f988cd101247b491bc1f300ba1e5487b85571afa48ce33481070b6e48760bf8150a3db023c17f805d018a1fcc46688090fde236c42183fb03e61e543cb923301b219a42db90f7246a48748f682c4a43b1fcc466882f0fde236c3eb805d005a081c109825904ae1aec1b8904d1af212fc90e523580ba46cc6c1817f02a948ce0f9879b0f2a1e642ab866522321a0a918c08f124a07cc917c301245b1e6c3ca87990aae199406d80fd0d0548a617f808503ba07cc3ca8e0721ee155c9148d7ea457249491283fb03e61d3c3a18e3f1d36023c8958e27245613d487b83a11b322984083837121363782915ce3f011e44ac71383fb1266077404281f30f2a43dc2ab8d99245319a408383710b6e38023f2c7f3119a20bc3f788db0fae38fc047912b1c4e0fec49981f300ba1e5c3f28301041243cc163825702e600a41b7837102d23662912c55b244a489e188872ca44b07cc2ad81dd2342488487b83ff1c0e35fc0bf922386e2283a910c2f105f6382a906c7950ab619a42db81dd010a43dc1ff8e07130635fa8d0c55b233d260e08383711c0124963ca9005124a260c0738dd8a32b0c048d04983924a3a548ca8e7d1306249418e91ef83e61e5c182920d085546564c189251d521514042805d03ba0bfc06287f111ba204c41c8881232a46448f78e38a32b260c4928ea90a8a02140ee805d05fe03143f888dd107238848ca8e390e0a0f2410682b6a32b24944c18ea90a8a02140ee805d05fe03148ca8e51243f023c17f879720ee0b24162821305aa37f28cac08f0fde236c3f18925010a1e5c18091a1058646546a2521d806e01aa90cc0912431486e22a80f50a7148662a480fd01b5485e6bf8dc1020e426a742c4291d09483e0538538924b1e548028924a38700cc04c49258c06249490e8603238638cc4c1920ea42319ac32751c39306473404281df124a0bac02e86030602392c07480c50fde236c3eb8e9b061639dc3d692111a7e1aec7dc8e87214300e4264806a9a7f03143fb88a5117a1c92492d2111306180c74d91cd03be02140f9805d0f2e34fc71982f92142249473b842f06de46ec06287f10fe623744668839101220bc90c91c2a377039c6e849259c661e5c1e487ad124a036c07e91baa143152c9084d3f9306180c74d91cd03be021469f90a1220134fe07480df1c96468469f52119306180c90b921b1c66484490ed1671ced486e8e6808503be3a4c075805d05d603143fb88a5117a3a6c18583011cee392c3d687230e1641da90bc6031d2603ac4c18e9b239a077c04281f300ba1e5c90b91011c660be406287f10fe623744668839101220bc8e192151cee10bc1b79219872643748f18dd0a42b3a6c1e487ad1d261e6c3cc87970cfe37443388b7ea3870be40f987971c32470c73b842f06de48528e1ce19041a0be404283c923860ac2880c05d0f2e023c89582c71c3200b4103821305fa37e406280372201485e3018e9301d6260c74d91cd03be02140f9805d0f2e428471982f9018a1fcc466882f24224814217836f242a38641c18e62a42b017483952118c06483e8948e9aa143034c4c186031d3647340ef808503e601743cb912b058e3864014820704260bf46fc80c5006e1fbc3f988db119a1f5c417806704ae05cc1b78169085e43741b88e7693071e548028982971f44b441d4983971e4284042805d1d2a483c2a7921105d60c1c1888313061a39447108e7d1c7203a410681dd242a13d44c152158a9e484e02e9206a423457c907cb8f1d2a021402e8e9f01d614f48a980d905d60c44189830d1c4239f471c820d03ba481a906c43d1cd50aae02e879722560b1c710821305f60aac6fe4b8fa2a6180c0ef90a1010a))) (q (q (ReplayFast.packedGroup 6 0xc0c8c88925010a07cc02e92410e5a43d406287f3119a20248de91ef230e490a8dece7b1d0a03f490c91bd01b5461e3ca8797230d490e3ca8e3f1c6238dc3d680fd12a2036a920c5570ab247a490e8e730e2e48c63ca879707921eb45bd521d8ab2152c75251e98a9638da8c3c3c916f6247c3d680db01fa3a92866c55b0a9e3a7a28ac009060607cc28a90c383ba4982654cb1f219a362228ac515001207cc1818797085e0e4c1b790c307f632a48c8918723d1145665480090606249404281f300ba1e5487a80c50fe623344048515244e47bc7428e7d200a48b48ded1bd1ced47be1819191124a07cc3ca87970e2e19a484091b98792247c91650818b6e01742e4921d1afd1c5e3ca87971c723aa480283c921023a5228ac08500ba32a4004830321ea03143f888dd110246444928795237214543fa88bb114618e40049191124a1e543cb87170f5a2dec32683c90ce237028dccca92482002249ec517127932a60048303232207cc3cb8ca907f610bc861926106de0e4c2ac8429230f021402e8e2f05f203143f988cd1012361c8c3817b1b9143668b78204995332a42ab8b1e995300248c8855908262494042805d0f2a03143f888dd110232a428ace311d0a401473b87050a2a13f2654c00923221564209808500ba031449287950f2e49a45ec8ca9209f0f245bc4ca98aae38e25ecd1910f2a1e5c3d68b7b19520f245ec4b1f83ba077c73e400983e61d3c3a1879700120c14215842f087a0e7458f853b209e467c1828429239a1514890921921ee3a52827c53b0aba413c6a24b1f8012249486c8b1f233e10a43cb830503e610ac21e87951cce401407e8e6301b6023c4a587051c5d2c7e86c800903e624943cd87950f321574827867f163e36fc710867119352c7e58f830507f646e48f4c72d1d0943668f480090f2e0c140f9842b087a43628f4c0d300120c140f991e9245a2c7a8f4c0090ab210a40698797060a07cc215843d1c1e0c140f9922d2373474c2ae81f3060a1e5c217836f0f361e6433f91b923dd474e0f983050f2e10ac21e8dc8a373021402e82fd124a1e543388c9d19321c54872d0e501892c7e0ef81d31bb12b5e17a907280131e5458f80090a76467c53d400980122c7c73d808503e601743ca8ad71cfa372c2a681d3233e19a449985b7018a1fcc87b88cd1b1220249394ad780122c7c73d80fd1c26249404281f300ba1e540ef91b9233e24cc74280c50fe2237441c8881200a39dc8de80db060238c41068ad6a37b1e5404791e9129546e60048b1f1ce7152c73d4b1f924a07cc3ca874f0e860774739853b237219948cf866b200a43dc1d091bd0816474c813837116461c6458f51d380c6490c40290491bc2236c93a51b98f2a474c8e691b91d51474e29d919e9ce70774042805d1ce6155c8cf8933018a1fcc4668809246e39cc2ab81dd010a01740f98925233e24cc06287ef11b6206c3ca86650cd619a42db80630e9e1d0c4c190f7074235dc824840b040944060c382009ce70774042805d0012474c8cf8933018a1fd445d88a30fe2237444087ef11b61f5c49287950f2e4014932910107922ddc7398b7aa2031e5480281dd010a07cc938923122720c0488052719d3e38e4936c0fd1a6148c60ee892503e61e543d689510c9a19ac93680db060238dc91884bf0b0548c63358925010a48c427c85110b0149b60ce879d0f3603d40e5526583ba021402e80c50fe22374409892524c9474e0ee8009124a021402e87950f2e034c06c8559126603143f788db0fc6152c74f8ea50f5a2dec1e48e3723a649428f6c70316ed1f9646e8880801300242ae81f30f361e543cc87e523c31a0c3324d31811e0c0406d47e58aae0026492808500ba1e540048d450fca39f470981df200a39dc8cf89331d0a03143f787f111b623743eb888124da113c00b9231097e34c26a2c7950a7e14f48f047e58012467c499808503ba017406284cf0fc934c669884b68fcb1fc446e881303ba249404291ed24b61e5480287f51176228c3f888dd1102077449280850fca35143d6866d0c990aae02e80c50fde236c3eb806b000e37c2004c925010a01743ca80d301b214ec1558e7d03be40142ac8e7712663a1406287ef0fe2236c46e87e3107222049368009002e49c456b8e30a4e31e5c8ca82c31a760b2428b8098a4db47cc27c8e310a2e465469d4d459d2a38e427c91950a2e3512155c05d0ab214ec04281dd126603142678795200a1fc446e8881124a47b493482ab24d71eb465642ab83ba14ec06c80d3124a021415552698fe2237440981dd124a0214932c7e524b70f240d342ab85563a548f98e388ca31eb432851ed8fde236c3eb92308e2f15743cc879b0cfe24943ca87971d5237843f286710e2d3f0600a81a4924b07cc49291ed1f82037407380e901be03ac6e58dc51a4a0c140458dd5238b153406d4fc1924a47147e09269061e456405e4fc1a38a1e5449281f324b619940ce879d0f363f0407e926d24a94716935926524e2471293ac81b040949ce08391faa4e3499449281f324b606743ce879b209e0c14937c0fd01b649b604581caa4cb49ac38991ed0f2a499453dd00514f549ae92d91ed1d0a477c93450bb9d0a0c4c0f990baa4d324948f6925b0f2a07cc33486650cd616dc0318dcb21ee41240e98d89020e47ec933d0a71009) (ReplayFast.packedGroup 6 0x364c1de899702d2042c0c28d6c9f830f244928fc11c41420644083c9124a005c8a480090f3a1e6484090918892100a840c9251f8303040618e1d810a01741b790731066229440c81a68827220400b853b082624940f987950e9e1d0c3cb8e7b244e0f2470e90051d26150c91e912106e20e84560440ba1ee11241d084038816100a440c017001224940f9879d0f2a1d3c3a18799110247344a88e750a8a4244047912b22e211243de900521ee0e8473b8e918866100a73ac79d0f2a1d3c3a187991d0a38fc047912b08923784219818708062674739c3af073135168028e9292a343f472c4881802e1f0471891390a86489471c47c18a760ffa38bce4f1c560c3488c40178012005c18e80170626104c38b915f229e387238bc9510e2e0bb40f980170f2e0c4c217836f0826021402e9073106622943fb80c503be4334396471792a2104c00b831322c207cc3cb842f06de10ac218805d1c6e023c895907b058e3874164820705de430200bc95100122494042805d0f2a351400b919122ea03143f888dd102622043e087171ce63a148028e771f8247ca739cd451ce51c5e3e084131a8a021402e89510012005c8c89175018a1fd445d88a30fe62334404892503e61e5471f8e31248239d4334926b0e2d39d671f89250b6e420432887168f83104c6a2808500ba25440048017232245d406287f111ba204c3e08e75079e39ea73ac9251ce7021492d47c1a32238dc1e7c54f244d005e2098d4512a22494042805d0f2a0f3c49980c50fde1fc43f988db11ba23343eb88431026220441780170f8239ec7098e85200a39dc83791f30d7611445eccfb91ce91f0649289330f2a1e5c1e48b7721961f0488f8e268f8335140428925079206a400281010f2e1e545bd81f300ba41cc837806706de3a440b981690f81005e2098d45010a01741e78933018a1fbc46d87d7001224940f9879517b239ec7398e131c62401488c8e770196005c7dc90a11ce9005e06287f111ba22043a587430d761b5c6f884db002d2f666a2808500ba0f3c49980c50fe62334404892517b2389c91b91ee97b3104c6a2808500ba0f3c49980c50fde236c4218951124a1e5487d916921ea1aec5ec8cad1d231e543cb8715242e2dda5ecc08500ba03143f788db0fae2f647dc806b09923a428b4c3cf12a20024492879d0f2a1e6471f92290e2e1eb422491a91b8143ee71b8ea521ea1aec4a550f5811e03143f788db10861e5c8728df106de081c20582c505920c6a827c085034d2ac61628a67859241da1e7cd45001202142ac83cf1f92299c87a8e1294cf021402e80c50fe22374409892524b50f3e2ac83cf07fe38c21e7cab11a8a15644a882f107fe44e470383cf097e021402e80c50fe223744408559124a1cb439380cb2476005e2bf801714cd35160ee81d31b9532a6288857e9563254420987971c3a38dc73d82fb011e0c3416382c303ba081c16491e292a300244a8831d12a2104c00491611c9d254620980091c9e2494042805d1c8a07746548e5905fe03143f887f311ba23344098839110220244a88d4523222ac47154d458a96391472c81dd124a382c8de91691ca132a620980091c9e153c49287950f2e25441ff8e2b232647b2209c4130a76150429e9087249e477c2a0853d210e351429d892503e61e543a787430f2e1cb41869139200a43dc73b8e19074236345bcc3c906e22b024a8c79521f5104e004904f063a413c492808503e601743ca879712a232a48c88413234e077406287f3119a20248c3916916f21c5c1e490810cd1461e8278ca9232224948d3819d0f2a1e5c8c34ca992a207cc3ca8ca92425485e2008322a427413c499808500ba03143f788db0fae2f64267806a97b3021402e80c50fe223744098925000a06924a8d04f124a25448c88bd9234f1e547428e31200a430a5ecd191209e24940ce87950f2e155c38b8bd9230d25462ab8b1f0f2a24948278951200a24cc06c80d3010a01743cb91a71d0a39dc65290770e0a0b241618e30a34f2494827855701b2034c3cb91a7058e0b0c10382c923c6389c8f7d1691c41478e042805d018a1fcc466882f124a41b412b836f0815469e8278925033a1e543cb871722d2461e8d38b78a2d31e5493549518012413c492808500ba1e547228e5912a2077417f808f2256031470587f3119a20248c39169237b07cc3ca86690b9216dc91a51b98f5a1c928c3c009124a1e542ab9169a4d63942827d155209e453e2ac9226a09f07cc3ca8559209e32a60ee81db1951413e8a78559010a413c70983ff05de43d4718504fa29e0bc449287950f2e413c2ac87270e5a0c341e786c709a238f28a7c009010a39140ee855907fe489c7158e0b244243d61069212879f021470383cf0555430e73b8705194925463ca879723262de24a5c795195a329438a8ca28a2b453c17a8e0a801324940f987950012464418185150a76430c8b4872d239a461c742854521ea03f406d89510e32252a8c3d1cd124a07cc3ca879723721c5a87ac7951d3e3a4c9198664a18714ec2a0853d24991456004830303e6430c28a800906064644042819d03e601743ce879b0f2e43d4215842f08620dbc1c991bd0e5a10a490b82f9018a1fcc466880924de461a8dec08500ba47a490e82f9018a1fcc46688090a96461e02e8dd523c6364287ac5150012)) (q (ReplayFast.packedGroup 6 0x2243ca8797011a07cc0dd810d02021c5c87c805d018a1fcc46688091aea022402e8a669aeb01746c18d5f2126382a6a6c7950f2e02340f981bb021a040487c910321152ac600481f31b6e3a4c6d18dad1b3e02242a28ab103c2102c87b8d74956303a4047800900ba1e5c06287ef0fe61fd446d88cd11761f5c41788a31a9a35d41b88257040e2ac26a6c0e9001207cc87b8db10f5a41bc0858d4d030a4232837c08f0012017483790f300ce36740188039042600bc2298daaa0df00240f990f71b6201740b9816902d60dbc2db82570c9e001c2f8806aa09310cc0ff4e87a18236626b6ce4b1c561c1472c49258ab2489c2ac904921f224946acc1e103ae35da492c50d0ab2412404690f903e61c5c3ca879703760434396830d0202488402e8d6d0cd216dc4928e071afa356470c808702ee054440588bb0fea3a1c06249258ab21c9c2ac879503e635b433485b70a1a412404690f90e2e1e5c0dd810d0e5a0c34080922100ba1aec492906f010e0834419923b114a20347438d8d21230dc40ab4e878e9e1d0c1d0850d001202ac3ce879909ea42426b6c50d0ab2412404690f903e61c5c3ca879703760434396830d244201746b68e0723b635f46ac8e21010e05dc8a490ce9adb14342ac9049011a43e40f987170f2a1e5c0dd810d0e5a0c3491089250e4e3a1c106808700ba1aec91d906f0a8620cc6c98d6d114a0dc40bb90ee924b356c4928d7ea09300246d6800907fe3f266d0870301553ab670c8e879b1a35a4492c37102ee283a38bc0e701d23712287cfc922ea38aa286c00901561e546a2850d1d0a143c38291d08a1f143438b83011c6114366a281f30f361e544928e8723220c0c53d90491d261574048850d0a1e486c92a4e878f2a40146a28933124a002405581f300ba1e543a787430f2e43f404690f9037629ec1d0802b020204341808ead0cd216dc84590f50e0a38646c68d69041a0dc401a817702a6201440588db11761fec418812704be169435d86bd1d0e12dc26b8e98a1eb43e47198d7f03c2440a845c05d1b3238fc71381e106e2422c87a4ead860243e4004840b1d5a440c8b88e191b1a1eb41b88b44a2071e543cb808d03e606ec086810121f20024055805d011215143828e071ab635fc0bb8371029e202c45d87f5018a039c6e04ead8012102c3ca8797011a07cc0dd810d020243e402e8e3f1d5243d404391cd101622ec3fa8ead018943f60f987971d26023c18082c321f70cb406d4ead81ce378253dc79d0f361e543cb8a7a9d2700248fa4925801202ac3ca8ead124a464490e91e90e0a40142a58e92a19b35fc84d8dc0a093002405581f31b5e36dc90c915a924b00247569049081603640698d4503e61e543cb8933219a43e40dd8029020204341639005124a152c6a150cd8a9636ba824c0d901a6002405581f30f2a1e5c2a6922b0aa636bc74981bb0e0a00a41638e369d5b03640698d45001207cc3ca87970aae102c87d919123aa433487c81bb0052043482486bb23224754004840b01d614ec055805d0d9612a487e8087018a1fbc3fb88db114a1f5c45e8ead0e0a46e48b84ead81d601746cc8d731d5a00d40bb84d100d143f671f8e391c7a1eb42688c22a1f700242ab840b1a8a24cc07580d901a607cc3ca8797219a43e40dd8029020204341639005124b14ec00480ab00ba249404380c50fe6233440490f50e0a38646c690931ad143d602e8d991ae6424c71349258a760364069805d00c624947038d7f01120dc406290e722694336075853b01b2034c00480ab00ba1e543cb8db7200a456c6d6918f232a0b0c0448d9d1a460b2406280370a2e443c04c50c383c236646c690c18e0a35fa849c371226541263a7874304e23f0613d839a9c3b0bec7034a7b811a06ec0868a7b01b5351618391529a87039c0758dd496f700d40bb806694f703d40e749978a9e467a38bc00903e61e543cb8da91c62023438b4925801207cc3ca87971b5a38cc38bd1030375102e0f081e51b2643e46d8400983e6002406e80e901d6102c38b920b1c9e022c18e88818626454238bc40b0012039c8e9440b9102249400480e901be03ac20587170f2a265c69d8e852126430a4cbc881124a002407387950f2e0f245bb9005132e1c146e849978f2a40143cb892511020f242058b770e063a6a440c00901d2442400480df01ce494a38bc7950f2e393c73d8ea524a20f245bb87051a89102e00480eb01d2037449281f30f3a1e543cc87970816153c8cf87172416391404583c901b60c44705888108062b0422291b3077a265c0b4810b030a357a440c1f30816153c8cf800901d603a438b8e450792249406e920b0116036c1888e0b015e02c470e440b801203ac06f80e901ba07cc7278d43060e022c00bc55901b50026004840b063a102c00b853b23bd102e00b8009124a1e743ca87990f2e2204205895114f60f245bb8b7b0e3211246f08bd988662d4253dc01708161e5453d440b802e102c209c3110a761cb2205c4131102005c06080c30a7607cc02e80630f2a102c5e38e131cfa19a46e585c90b6e3624824810723f6201440588db11761f5c418806720de00e435d8bd88817002449281f30f3a1d3c3a1879908163f02850c403210343dc1d04fc1a1021e5c3ca892511020f2400b800903e61e743cc8e211f822b042018371088a) (ReplayFast.packedGroup 6 0x3644690851716c630e42068af28e2f002467a8d0f19e2337417d803d0a2e039428ad19d0131102e28a840b23ea07740ed8b1f21ee3622205c7171b5246842054717a3422c7a28ad0db0012145438b91f5100a24343a78743074214343ca87970792241c70c8d8d1d360184106810706e22b3456387ad0e2a3a5412f85570cd220cc2db88a5101a055a483c3c90e9e1d0c1d087950f2e241c488891b16ee3a1c38283711c4d246e1e4880b120e1e5448786690b6e246c7138d7d204e2cfc02f810711ba201c0a8817d1b7d246e1b882931b0d24462ab899c921f180c86e83711c41241e1e487950f2e241c5608ac70c063a1c38281071d52155c33485b72492055a486c90d1a09202e004879719ea339492c8d1a900b1c5c8fa874f0e8614541d0850d00121e5467c8e311c0e35fc71f8061020e0dc440285570cd216dc0ab880b117620c41448de90412095a484c2970dad20163ca8e3924061eb459147178e2e3f246d64717932e14543cd87950f321c5c2ac91e1132e0c1c3a7874307421e6c3ca880501f2036c0458535121239dc9028e7b127a34ea484c7950f2e0f24484891f1246246c86e84f106e23862486c2931cb920163a78743074200243ca879719ea33946828fbd16f11c5e4cb83070e9e1d0c1d080090f361e5467c8e311c66381c6bf80f906e2156406d808b1222243c29a84f11219145638b8d4523ea43dc40280f90a1a145473b92051d0a1c1488d8ab19cfa372c3cd87950f3219fc73d86711931145687b91f521b62ac428a912922e114561e490f702961e543cb85450e0a24845bb8603167e376446e87f1018a03bc91e84dd0a292ac687b80f9213a446c492cea90f361e644924a7b8652036a492c67f124a3a92533c705171526762a5899d1cee485474a499d8f321e6c33f853b0a1a267473e8e211d52376474f806101de466c59f499d8f2a180c92089251b963a143388705193124963ca8797079248c45b986711bc1201600487950f2e34146858d1b07921c145bb90f71f791f5614983988f93002467680ef1a1d1c5e0048cf9052638ba28ac0f92215143628682f705ea384a286ce1d1c6110a667482931b4d104e3018e6a83e70ac4009820d035238643018e2080131e5c0f984130a2a1434187842b085e10c41b78393001210a489287c90aa629ea214c7d50013143420989250e2e104c28681f30f2e0c3c217839306de10ac218919114f600243e4855b08511c5e209850d03e61e5c187842f0726464428a90e1245e3a4a286c50d0e2e1f56209831d08260c4c8fb47178e2e143420987d50639200645d88008013145400480ab22761c1489f47d5882607cc3cb8313085610bc218836f22b21f263ca8797011a07cc0dd810121f214543e4909b03c637623e4cd7703b2364a38bc50d0a2a02bc05f8413001207cc02e87971b3e368c38b808f20f60c2c16382c9085610bc10390ae8e2f104c8aa8e928a2b432c2098009015607cc3ca87970a2a4644187842b085e10c41b783930f92350c8dd87d5011a06ec38b8101132e433438284288f93104c28a81f30f2e0c3c21783930706464440287c8924b02f48aa8412900b1e543cb8805011a07cc0dd8101082610bc1b7842b08620024055806322c645e486682af133120168a98e928f93104c28a81f30f2e0c3c217838308561e743cc8805089a1e543cb808d03e606ec0808413228a0c3c217839306de10ac218919100ba29ec8b190cd019a14ec04390a3018a354401a87c8900b104c28a81f30f2e0c3c21783830012369a28ac4130e9e1d0c28a87d521f21c5c8c291b1087a0e723eac0e70012366a28ac41303e61e543a787430f2e1f54175842b085e10c41b78805011a43e40dd839d0052040421e82c70a2a4332402c797082607cc175842b0012367c1778b411b451f562868413063a1f5429d91df08251f5620987d522ce1e543cb808d03e606ec080802921f2104c02e842b085e0b1c218836f22c6433404380c50fde1fcc46d88cd103620240ff814f1aed1f56286841307f600246d18dad1b3e1f542a290ba8fab00246d68089082607cc02e8797018a417c3f98e931b422334189882f1b6a10ba286c413001207cc3a787430f2e0c14215842f087a1f541ce44138f2a24948e88009124a217c6d487950f2e02340f981bb021a35940bb850d0e2e45b40558089100a384c8c88e310a1e1c1474284132396078c9178e7c900b0024492885f100a07546e548058a1a2494722800910be36a43ca8797011a07cc0dd810d1aca05dc38b908d0fae236c40287ef05de0224080805d018a054429d85430b6e19a473e49258f2a401400480ab124a299c8c88e9321f2430c4928a6723223a4c3ca8797011a07cc0dd810d0a1a1c5c87c8009015635b48ea805d00c61e743cc899d210e36346b48e33006a05dc04387c9018a1c6422487bd0866064c4d0499d924a299c8c88e930f2a1e5c04681f303760434286871721f200240558d6d23aa0174031879d0f3202247438ab1018a151427a8d7302ee11246f0819308662672558c00901564644743805d0fde236c3eb8ab10e0a2dec6ad4ab18fde236c3eb805d16f635ca533c9250a1a24cc55890f91ab21434492893315621e543cb808d03e606ec086871721f23ab449289330a1a2ac400480ab1a9a0a9c53389510a8a13d473a4a67881e))))) (q (q (q (ReplayFast.packedGroup 6 0x7e432680c52096228a0d1c7990f3a102c22481a7062a1f040d181f323e2022c079855701b507ce00487971a3633e46768705079249120d1c40b034e1e643ce84490f820ac421491f10792068c0f98812834747c421492210346249471047c18e9e1d0c3cb8d6d232639645c68b570f5a29848408e50834f069c3cb830d011e0b0c164840b2442077404289131c32392c6e88061086603b43e0906c9227102c0d3830d22861e74047830d0f2e0b0c163821305d20b2491081dd010a00243e089130ab6036c079891f19f9244e3cc879d089248840ee80851226247c0798016923f002467a8ced1bca0184219906c922700243cd87950f321e5c67e8dc51ca203cc30180db0a9e19fc727867117722dcc2008c9c834f47240d348139c42180c49942b18f321e7420584491c0e07cc48f41a78816069c15847f181e214fc06242b19c660f2470c820d0012342c725922103ba02143ce879b0f2a1e643cb84491ba210cc0768b57056203cc02387f10ab61994335868309ba02040b98205104222ec41e924a8fe31e543cb8b5116ba1e6c3cc8e950c7a19f45a942b19c66392c3ce8797228d069e0d3854f081648840ee80850f3a1e543cc879708920ac47038e0b1b7e0f2421980ed12262d5c5a884f50c06031471087ef0cca236c335881b04050ac63cc879d081611240d3854f2442077404287950f2e01840f986650cd216dc8f887f10792083450b8ac710262b345608add15e60c646e482b1107623344178257080a284c14682e095e7153c3cb8b5709e22d2c29585731b9e1c9c5a484c70d8e377256ec98321ee35da566c0610a9e1e5c21980ed16ae13d49034ac780121e543cb8ced1bca10cc5ab8b5109ea260c87b8ce4942f102c0d3806103e648843cc879d0892153c3ca86690cca47c43f883c901ee022c2db800919fa371402388131582267450b81f91c8646bc6c1818d01020a342b982e10151285e2a7879716ae13c45a5852b0ae639243938b49098e285a560c74f0e861e5c27a8b5721ee0e84530499d930643dc6c147f18f2a153c332866b0f321e7422492210f2e38ac6e0843301da204c3f88b5709ea4832409c74f0e8642823f8c1dd010a1d3c3a18203104222ec3fa80c509ea420456e44ef8fea03120f9c0610f321e742058449244207740428797085247c427783c9133a24cc3018dd9086603b45ab84f5018a1fc446e8813107207cc1658dfd051a39aa499c0470f321e74224873b0f2a1d3c3a587430f2e1f542018b51074210cc0c68fb5051a0a6435b8dcf1b7624cc6ee499d808e1cec3ca874f0e961d0c3cb8e510c061f5420183a1031a3ed414682991c921adc6f68e5512671a945ba44ef808e024c07d87990f3a11242ae874f0e8638ac6e084ef1d221f541d0818d20cd10a600487950f2e33e467e8ced1f7a0f245ec41a7834e381c1e4840b1c161e743cd87950f321e5c2248dbf08662d4430184291c411f1629e87c48fab1e743a787430f320e642228402834f102c3ea92210f3a1e6c3ca8799089247c421481a380c20774042891f079208344ce87f111ba204c41c82b1059224cc0d381a3020e43724cec93d1c9e375474f80ed236924f629e80c501e243fa499c04701e6022c3cd80a922161364298491f8f321e6c33f87951c56370471c8e370866180c3388bb88fab00243ea8cf8900b04140d147d587921e6c3ca8799121210a62ad91e088171e5c20580cf01aa032406b81d1085236a46d68d9f0112018417d87d523ea36dc8c79195058615146ce8d23059200f4402851501c2366a402c00919d2144428c85171b5636bc271857e8fab035c8cf4429901610a40048d0b0526398a214c79d0f362014205874f0e861f541d0893d126603243ce87990f2e10a448f84dd23e2011c04081730526111c71783c9133a299e38291aa933b389c6cc8061235d247e2148797052e247c1e48a670f2e389c6cc83711591247e71f8e07123e1af471e47d5927a102c06481ef0faa446c487494b8e0a4272487c0090f3a1e6c68d8fbd1a2648c44028cf88fab102c0f7893d126607443ce879b12961f5440280850f2e243c1e489251d52376474f85450e0a2cfc07788dd0fe2248406249258c0648c449247d58e9e1d0c3ea494b8f321e6c33f80090f2a346c7de8d131a1e33b43d68671193924f68e4840a923f02140e88e371b82381c6bf853d01de246e030837121c9243e3cc879b0cfe1e543cb8e371b82480c71c8671163232742068b7292131e643cd867f00121e543cb8fbd1a26343c676867116e5241e3ca8797158e2b042788aba901700244864805a32a072a209c41308051c5e1e492568853002467c83c91015102e20580090851102e483840b011e0c0400487171a0a3a149168909240a252a38bc085120e1e5c205808f06020b0c1649195231e0a9c3a7874303ba48b4491871712360e844848297100a3a6470c8e9b22e21af43d68cd2900b1e6c29a8805127a247c487894a923f247c59e8715168924f67138371127924263a58743121124f63ca8ea51a92427428b8af28e2f002438b8d0a924703f483e491b8816023c3cb8301058e00a48ca879d0f361d3c3a1891a8e2f002468d854519ea018438b491f8f2a2c7459b84f115f1246e149839902d206240e6491181fa4712483c40b0ab20c0439648058f3614d43ca879721ba) (q (ReplayFast.packedGroup 6 0x7d46a880411b7507d60fa8e668c9b1fdc40680c5029e040c6a880ef1ad510a62018e63082713c46c381f908170dc470741f983f22b42158c05f00c235f20d3c19d015643e404680090f2a1e5c67a8d0b19da339403082fb0112075c1b881a71a3615143828cf9081e463c8ca8301058e0b246788cdd0052038401e851520a613c40f58b230f5a344a0d3c08900c200243cb8307132e343c3e4853d018a1fcc466882f034e097c103820d058e33e20d3c3072299068e00481a3034e33a41408da683e70e240b441a7834e068c0048d05050239720d3c7990f3a102c22481a323221e5c0d38e4b1ba238cc219864c834f1e643ce840b0892068c8c8874f0e861e5c0f98413085203ec37f84dd050209dc170910b07360ac40d38de11c0a0b2c50646ff83ba1e643ce84492322143c86d8e2b1c7e37042a280ed086609dc49890828853104c0d1840b0f321e7422481f323221cec3a59105050a09dc17086b30f9e10a407986fe8f9f14f42a28ea48dff1e743cd808b015214c40e484d908a6020409c849c8853068c8c8840b0f321e7422484130dfe0f243cd87950f2e14d4214891d124213c448c44298f3a068c8c8840b0f3211240f9827708261bfc0ee850f21b610a237fce2b1c7e370421986ff17a110a621487c31b8a038c69247c381da038469a4429818a1fbc46d87e3085237b469a803d05a20252214cd2920ed104e0d1831108161e643ce844903e6489c2ad872904d60a0420941f3a322002467e8429245e07ca205c1a300121f3c0d180090f86102c0d1827d0012346c004919119f20f2438289f88817068c18191590346002420587cf84fa34123e1c27d1a15102e0d1840b04fa243a205c1a32322265c13e800919f20f2448441a38346367c0308dad0112102c6d492211b461e743cc84491b36075c07687c30f9e36dc2a290608fab07bc87b47cf9b52367c055874f0e861f3c27a8e910742472487b47cf811203b40eb806120c11f0e20581a31b52367c9108da31b3603b46d6808903ae01846d887cf20c11c5e10480f10a7a0bbc0309206867b01347da41a38346102c73b833d0e2e397400482991a091c5e7428e130e961d0c36b8e810dfe444219ece5d1c8a372c70982ef0012341419e828d1bea082438b47bd861a1cc238bc55b03a601843ca872d0e4e035435d866921ee09642db8d891066041c0be88a5101a054219ecdcb03a6021473e8543067a2d942a78e4501da018417780c50fe623344178e3105de0184442433d9b96074c0428e4501da01841778e7d0a8603143fa88bb11461fcc466882f0c061c4c3cc879d08921e6c3ca87971cf619fc558867117722dcc64e864b0eda1ec447288df10c21c0c1e58f9b067a095a0fcc90708022bfa0d3c7970792299a0d1c1a7081648840ee80850f3a1d3c3a187990f2e11240d180cf01aa07e470c8e4b1d363744030843301da204c74a81ef074236345048371156e2b841e48719122638ca0fcc1a301aa033c3cc879d081611240d3874f0e861e5c0fc81ef0742100c38b82c3062a1f0c6df8de11aee0dc44928a6109e21ef23e1c2c90e9e1d0c1d084032442077404287c3086603b450484f50dfe389c030906c8f871d3c3a183a10f2e382c72c91b3124a298438487bd959210040538afe8e2f1d3c3a183a10f321e7422492210f2e0ac43de8dbf1b8237846bb83710e2d1ef620181dd010a10cc0768a0909ea3a1c02f80c50fea22ec43386ff03ba389c71f83710f850ac63cb8d6d232646aa0fcc7990f3a102c22481a700120ac43ea8cfd1c1637144a88e591ca201840fc42b18f321e742058449034e0ac421483c910921ef46f08d971bb11ef621987bc90931e543cb8b5112962d5a3dec7971ada254472c8e51124207e20d1c40b034e48840ee80850f2a068c70c8e4b1ba2018421980ed0f7a204c74a891f0cca418c41088bb109242f248fc53b123d204e6e881dd010a473406287ef11b6206c33782028f7b392c6e884330f321e7422487971c6619361e48b5883471e643ce840b034e48840ee808500121e6c3ca81a30c9a1f548f888131b7e33b46f0804701e637243de86650d061374040818f03911ef603087bd011e1e5c06c854d0586375416480f120ed249637f8a08902748840ee80850f2a10cc07688131c4e409c2ab866520c6208445d87f5018a017c87b8d7c902703b421981dd010a1e5403088130a8a03143f788db1036419448fc061011e1e5c06c891385860b24836481380c203b421981dd010a1e5440986650cd216dc831881f119a202491c81072121204e030808f0f2e036491582c3059241a23eac7990f3a102c22481a70f2a204c48984330faa389c8138e210c0624a40fc49138f2a37846ec860324d51f563cc879d08921f5407680610a8a1e643ce844903f2151403081dd010a487a3eac0ed00c248840ee80851d52473430180c50faa3a443f9836f119a20bc146825704123812409c0090f2a346c6768fbd1a2610cc3d68bbe8c9b1e643ce844924420774004879519fa382c6e289511cb201840fc8e510c9a155c33485b7102643dc6c191b3020e415c0ab4813811e1e5c1038209058a0b746f647c180c20962326c7951a6a038418a80d90cd216dc4ce4315811e1e743cb90b3058507e691081dd010a1e543a787430c061eb43ea8403177e0e840c689df03f6) (ReplayFast.packedGroup 6 0x236c43f487390ea21ca44ac8a91139224e4548894910f230445647cb91c61f2a435c86b117d221643588b290fb21ac453487790d62262434c86b1125219e435887c90c3229445e485f914a22c2414c8a51051212645d88a2908b22ec44b4821917620823dfc8dd0f7d20e646e8876904b2374412473791961cda41bc8c90e6d1f2e461873680331f2c00c47c78f8e00623dfc7bf00311ac6073805d0d6120ce0308ad6905f041c02f90708c9b074c326482ba2ce42d240bc7752085204e31a902c90231ddc8234809811e405a2c2c08f0b09201604790128f271d643c947f78eb23f4216dc08f05b51fd63ac8fd28fe703ec7d7450981221422054c08b01511ace3ad86b286d31d7c1b4436b8ebe0daa285c0910a150b1e04782c6857f023c15f42c1811e0b02161c08f05851fc60478fa8858b023c16243df8f2e0f7a3c5c7590f1516be3ae85ae8c3b1e5430e461f8f2a187a310c7950c41186e3ca861a8d731d6c35c46b58eb61ad235bc75b0d6d16d63ae85b48b631d742d845ad8eba16b22d9c75d0b650d9e3af836686db1d7c1b643658ebe0d923c6c7590f191e463ac87908f1f1d643c743e58f2e0f921f0c79707c10f763cb83dc8c471e54311450d811e14323f7c18b23451f6e3af8fe68f87116c7f040098012346a38bc00919f91c0e0048d168dff20dc15946b1a31a019a326c085100901be33984cf00dd143e3dd87aa89ef1f6c46688470645071e1678412838b071c3d481c488970fd417044438eee1e2a209c2f101da10cc18d440b908a20e2201c7f10a7e19c43f788db1112159a158c08503520ac415b43158cca199c2cb8620856345ac40b4259914a21a20fcc2fb03ba0f248398415105e233443241bb88961e8c22141a790d6221a0d1c8db102102ae12c80ab1cc5031683982ad1ff502ae12c8e5d0346069c12c81f5011206743a7874321f20e6c05587990f3a111420184f5018a464413b850f0376143c7218dc903c2017c076843321ae41b20ddc08921f235dc6c1886108661fd2062c1a3033a1d3c3a190f904b20e6c0558799034e1e74222840309ea07d4044808d0f2e0ac4205922108260c5414881bb01aa035c0e881f91c8613dc6e490b10f2e03b4219906d018a2adc3f982ad119a356c404881289ef068c3cd81bd0a6a14dc19e81370e5a1bfa0fcd0f91aee360c0769106837743e40ce80ab0826488420582b1080613d40fc808d0f3a1e6c39d87950e9e1d2c3cb81bb0052040408681cf06ce03cc053824f0d6214ac243808102e6361c0f0814f21ce2122279c08301c60b4c01e809484b3068c0d382590012342c1408e19051a37e41048e77244243e46c6805f06e2095c41588db10861d3c3a183a11c960674055879d0f321e5c2248dd101da10cc55b831b055a0b242078e3284b31c0c1408299051a43e415887030112067418a885f1c26372c7228e811bea075417780ed0412096482980d501ae07ac73e8bc71be21aec35e87311d09096610482ef01120674055802b020204346b2804109ee37c412c84f311bd13de04486bb0d7a3a142ac8fb70e2e39ea18ac7990f3a112487c82b10e9e1d0c1d08089033a02ac910840309ea13dc278886103c2221406a83151b8a36fc6dd837120f2473c41988a50fee1f2c06280e321a6040c326431583c2488487c82b1062a06f443343158f860c5448384331a5241b2483cd351bda38ac168803d0a29221687c82b12442218404687950f2e06ec080810d110a36fc6dd8d5106e20824020825711bf006488b8832910b1e543cb808d037604340f0922121f20ac4433c86701da10cc062906d0fde0b2446d840f103607fc0ba8d550596356a433c2b11c16357c6f691b30412415c4094861a1f235dc6c18d7903ae03b4219906d05920b2c2078d7e8e0702240ce80ab21f20234004879d0e9e1d0c3cc8d0519fa3394178805f03c211246f28ced0e0610cc207912b05920e8483684f51d211fd68c8892d229e3a1a381c08921f2002467e8de519ca33b402f81e108661c0c670810302ea1fd40f58d130a8603143f787f311b6233440d8809040a053c0a8836f0c76100a3fac00921f2339402f80890f2a07fc40f8821119a22ec40487f502a203142db853b0a8619a46894703801233e467e879d037a337417282cd0e0628423e2c0ed01121f1433990a70fdd2126044893d018a393c0768dd49027040c0ba814e834f00240d3827b04fa34023e7c02b093d1f2604681eb1221193602080188a1b1e5c8bd4429860e005a205c40b1b0d07d60048d00834f002448681a3033a43e43a78743074202ac046879d0f361cec3cc8797034e03e40fc82930512111c1b281f5232a0c04163802920a6035c0f581cf0852193403f867d0b0510a63cd85350851104e209840283eb1e640d190f90e9e1d0c1d081a705261e74144844701f214340fa46ff8e861d2c36b81f921f21d34086905301ae07ac326807f1ff119363cd873b0e9a0cf42d681488a1b069c144829301f243e4286819503f2419a286c79d037a0434173905301aa0cca0fcc0490f3a1e6c82c41f58f3a1e6422381a321f21d3c3a183a10a1a398c3a5874f0446100c87c82b1033a02ac046879b011213d427b84f11c5e361c0f0840b03f214d429881bd008e383c1069073106622943fb87cb112219340b98081097e11e401781010032))) (q (ReplayFast.packedGroup 6 0x2242a188969ff30bec0f2909e9fdb19b43274fe781ea0b640544fe18ed61ec27eec55909753f6e2a5857e9fb30c0416b8213057d3f4e02580809fa31b8460e4fc98e1e332a7dec6df0db630627dac70f14c5238647088ce9f5f16642e3845f0ead3ea6251802e9b57165c6d54ead8a2e144c7784ea982fe3b7a399cbd50c0d0dee2fd88770fc10dce1b9873306f53a9638289189d3f00cc28b80969d3701540a44e998da609c274ac7b50f553a4e38284fa941b010c5064e918e0a1c8a743c08f0616036a742c0e900cd17de2d285f69cef13242d28e7700d13a061eb84269cfb040c0838ee09cf70c142164e77a2ba049a73ac11920a1233603388cd0fb139ae02f92629ccf01640174e638d2a1df43ab440b85da0c6c20591809cb30bb410582cb056539560f3811302e139462ab84ba9bdb15446f64e4f83aa43ac0aa4e4b86820fdc1b34e4983d20f6418584249c8b0f644024e4381ea02a271fd01910e1191632287190f5d38f631b8e39814e073a71bc305085d38ce2268e31978e1a0a717c6310cf938ae195844c9c4f0efc3fa4e21826e0d9a70ec23b06c938663db87aa9c2718b42d64e0b8b2e1872703c487202138162d68dfd8ea240426fcc59110b937d6185842c9be316442d64ded88b612da250c0a705d1125e24b8021094137a607b80a89bcb115424c4de18ea61ada6eec6270b2216ba6ecc3431fed3756124836a9ba31dfc1cd4dcf8912372e2c785b09b9312242da4dc587de090c1b64dc1866e10141bb44578ea21acc808805908ae12626dfc58f0b5d36ee24785b49b6f123c35b4db590c640641544db187f60f7a6d7c691202136b63bf81610b9936ae0da861c9b5312248084da78d2600ba6d1c6350b59368603f84e89b3f0c2c2154d9d8d261a440174d9b8b22186a6ccc75b0f55365e1f587aa9b27234c21b4d91828a0daa6c6c1390b5d362619c83d09b0f084c16046098b1218224b2c30b07b225926c1c0890a8a225a208c2f1086610426bfc03901d2132c0354d7d81c6146401f80989af318c40e7472b860e153c395465b8cb6165c30d4681819a032c396467b8d021e8433d4b73812a2dcc1004d778866075c3584d7582d60ebc0b84d7383c20dc40a74d6d8b2e1894329861a9ad7114c2e48b3e92330b2c10589189ad300dc0354d658d9a1b443ab4d5f8d321d5a6adc6350f55356618283329aab117c22e87569aa3021c17b90a89a9b0fdc1b24d498c5e14c26a2c8fb0f81350e2a584b69a77052431a81ca9a6b163c2d64bd397a60ada694c20921e623ec12b4d258e8a1e32691c34106c934862ab84bc9a37135c25b4d178a7e225a689c1ed01b5343e01984c50a3a342e0348d05a312025a680c8690ad133f60f781688e6f1cdc3e9837699f30c1c1994cf5887a109264cc42b085a0fb464c498385ea08340438061213e24bc89b883f130533c6335866099db037c019806699d30be484f4ce58bfe06a2670c6330f55337607a82df066532661a48ff698730fe41734bd98836036a5e3c30503e224425dfc1f116b1236e10582b311b608b25c7c58f10b92e360858170910307b44404b7b8d7612da5bcc201012e2dce878881c96cb116424e4b638ab624925aec2ef0d7a1c825acc3131fb12d5e2ab85c909752d463ff87e69683293c12e4b3f8aae12d2485d12d0ffe43a44858068966f0ce41e54b238a3a025a58fc54b09692c761ac885110de10d257cc67304012bce0a88fef0f8d2b862a5857c95bb032c064842a95af10fc3d54acd805a126a564c4cf0ce6465c563c7dd158320841004ab789a6465a558c4cf232d049669c812494cf19bc2df820122de0542530c2ef0d7a3ff43e04a17912e4822509c029049d28460978233005d28362d2812694130ef421649f9912e429246fc1f111bd267633989e4932f114c25e48c981d20b34464498384ae0adc1b783c7084925462ff81a4929716dc49ec6bb097924ce7f1824e926344b4035492d8ab2198a471c0e9099e238a494c75f0eb20f12492c3130e5d24862a584bc923f07b484740178626005a48ec03b0129246617691230565245622984d70939244e1e384310849243e07b852b01512436229849c8dff021c165820b0dfd242e09385d102a124265c7806a920f21cc21b445988b2115c3ab48e38a82159246fc3130859237642a884e91b7209c41d48d581c60bbc01e820905a6095c41688cda1e20252465c17b105d0e7e3bf8398872f0e5c3a4839e919300cc04a440381e2100a062c061018901be02e806e8dff0bb437f451581061452463c0611be1230e03090e49183116c7f641f980c207e245fc0eb248d22f629f891491770bc485e48b5811247ca328c5470ca122ce17d89829163020c8c548af8eb23f6a456c7591fb922a63cb900c914f07548fd48a583aa242a451c083238501ae02e806a80cf0174033406d80ba01b2034c05d00d1095e03082568133020c04c42b3810e0aca0d2c085034906a604281a8812b020c04a44fb811213ea12dc06104b5097e030825e84bb018412e415780be055a0a8c05f02a1054e02f815282ab017c0aa414f80be053a27cc08909f113f604484fc812f020c04b42b7810e0ada27fc08909fd0ad604382b488871d64221489d91aa231a42cc8d510b1226646688ae904f233441347ff919a1ffa44bc8db236d21fe46d88b490eb) (q (ReplayFast.packedGroup 6 0x49463838c8ca49f178c2e78bfea49b124c925c24b0d6d393e02f8e4ea49308fc35b4d39880234e2923c23f0d7149162f185e51835490e11f86b2a48308fc17449f793de1c1c4fb523d8bae315291dc07f032548e637c86b8a46f086418482c6a46b178c2f285cf180548ce2f185cf134948c62ec89b897931c1c5e4522f865a0ba26ebc66d0ce6375a916c70718d948ae5568715156948a62f185e5151148965558707155d44860759120a1cf18c48734b7381c22dca508c2411421299e0ec8a669aa307746a84ac981d62b22037c0eb00dd48862aa900ca43f03c41914ff980c23fe2880c0e72201409e2a690269fdb14fc7f64b5981162d628c7c03d231d443e0ef910ea1af1d7486b4fd18db63f42591c0e51645343e0728d0ea43b03bc45e48bb81da22ea45ac545116919460f28650916300cc45848ad8f2622b2904c6272411473e29e91cea38707ac8e14e2187ee38828d0c03b2341483e31b920e9d330c4474c521b880a40c26d5c62b1b5537161da8dc49147037c451461583d6185216dc30b05b542be1fa90aea42b1ed483050cb826e432a3f8c3090fe1408e3cb9022a41b483490a80a8a42f01441275215803e008416080d90a15484e0da861d0eaa3fda906c0cb019a0b04016850aa417156c18680daa41306d48ed52078dd21e2a902c3490731389e37d8e26a40705ec8b0520191f6019a8fdc90300d147de1a183e907bd47d60b78b8d033547ce16584128f7b15543de51f18ab647be0f88664a20708348814c47a3d2330c3868c46a3d31c243838c409e0b18b42d74eb99e0a47a475c51ed93da26dc23689c2a3d33c140be8ebe9f7b1dfc2e4839c982f306c7de8c16919b00cc4664615823618525acc0f316b1478e5278154a3c3082417d8256a3b7164430e451581ca150428a51d58eae11648e9c697005d47462298b1ea39f114428984f8a39b1b1c88b458584321612466c0df119911c602284c30d4a11c28e1c5530c2e19928dec113227944ce1fa91329d0b00d47424729842209c2393c72701b21ca28ddc7110ac946b68d681a8a37317542ed85e118cd45a634386db22d21e0a8dbc637039d46d63f3882704590f4e31985b285b70f4c16d51b383aa03b473551b186de39228d7c75b1fe546ae2db88a6a35314847d991a79bba12628d1c1e122c146860708096a33f18d46df519d8ffe20525a8c03b01c22d428cdc7510b65464e1b888a4a3231f5c033518f85a6026285bd0b70acd46361048256a31703a417788971cd61f5c0028066a30f450438b5185841a231a8bdc6bd2245445617a911491c323846635179a26e1f028bac17d03aa08128b8c76922df449c812516d836a0d241ef4ac7958e43ca8b5c6ed093945a63e588cea2c71a3c359516185f6488a8afc85106bd45763198dbea2b73b8c0ea8edea2b31d8c3d7515586e20bec7275153841244aa8a6c4012079404e0ed901296a3025c5a88126a2730fb489c51498ef20eb48584b1d866e2c728a3cd2d063d3c8e37d87909e1305f475c4f059e1205ec0c08f049e133c240bb8f169e27097c52781569d9b3b3479181771e25450e2029031227f10d489dc87311d538f61fc8e3ca27318ac0da81c8a26b21441ad5133849237841b2441183ae1042895c2ef118d44a63a88755044544961f583dea247082417e87c0a243158c498c9311119447e02380f30101446e0108027005a3e742d851199fca12da88bc559096d1cc606680cb0e61444622a85088c2b18548284fab87da3eaa887c6030351442e0f282ff240144260ed810702ad441e02f81e3125d118e2318756a20b185c803510385ea097a87fc219058143f608b85c502e143e60f081568cb718a4281865aa1ef125402a86b6a1c343843ab4afd8e122bf233cc5710cf143d6623871114b931163848c44a1d71c2461650e787f2072c6bc810d20a1439638489b6a1c31554231850aa1bb1c2461950db8f2e0f9c3d550d78b1e1dfc3ab4ff38f723fca490c92109d1434e3bc83b10f1d43363bf85cc8cff18c433f50cb874e392a375c68f0dd53796359901100b23792099c34702660daa861c3f9014e0b92860c47d091a00ba85ec3b900fe065a3e7c01d0f9d42ee2028436a16b3d247a887051eb142ce3ba90b18f6e1e32854d0a9120142be045808f04920b9a854c08b011e0cac11d82e2a14f08ec1b64d459a8a01aa852c7470f1d1bae3759010a1470fbc1b2507981a6031c048808b20f142863db86fb0f19224e2b98682906f01fc0cc4605912620da278c4f10c0924fe31b853491fb1c4449f48f791ee1c2447e509d847e0b8a849c3f320c942463168dbe9a7f151469f502381a2033c048842f015524fe385893e8ee71dcc8114d3b8116008c00d808d1a760712846c08b011e0b92845c08b011e0b9a841c3f5210524064b0870b1201421e19582e492af255c3838960a10708ec1735081a03a239a83dc3770fa6236283cc5830a6941ce31e8606a0e3165c310506f806601a48c488a2a0d31da419d835b11ba0dda833c3f3088d4196045808d0c62072a831c08b011a0712830c7770f1d417e44e88e69c570fc471550598f52113282bc903029d412e02980a8a08f1e7c3cc821f843e08843ab5043810e0bb4497502d87f237a2813c6670192160280bc0fd0b01346e2298d1aa027041c735500d8a1649743148e0a9ff7) (ReplayFast.packedGroup 6 0x124e31b83ed2582121c24990791f7d4cc618083dca647154c285525b9fee0f7c185925a989306d43158c490c3d37962cb930088af379422b8620869f41cc960834f06a24302615c3af208128e61099322944b0ef40cd4a0394061c443848a38940730ac3858a2494032804501525ba4b60b0498ec01f005a1262839ca9711521aca280c50121e929462c49072944f289c52852ed848a1ae2943c481250d4b4624086b6a50f1bb499c86b2a4532a6c63b4c6998d249ca909c5e50bd217b44d34c7798ea1c2c51d450187da140454b8c77090e4c7263bca9b18ed3efe1f68a9720221acc240932d1151140604681b51512318428086b32022120499c4a898c6e008405184932545140699e8a9b18c21404544848718ef297c63b85e525f24a1a63bcc770bde2fd263bd2f918c531a62f385eb18252cae63485ef17f12a2635b828f051606ea280cc610db24cf454d85010902121c35786ed1502105c1eb83d907f62a249428a5e95272cac2f18aee95132a4c0468b3b15121e0c99885ef119e088c572885504a20cdc3b483748a034cf420c8c61035a06d404686b70df208d499885011f7e484c28086370a6e027483e45018c6e40fc298850101b531860468aa98d261a449984a978ea61a4c9724a89951231a4630871518c52a4e9688c76951331a46308bef0dbe3e8a540ca8115122aa42f18a9695032a4c91485ef15012a4e54185e915252c0e58185e915cd49ce4f389af0bc6271280dc0cf203549a604683e0a46b49a491a927325d94d061109330a67f4cb41ee42bd84460af406d5269a6824cfc9345343839239540ca534198a2319c2ee8beea67f174c2f48bfca67b1eec97e533b811a00949725339846a4cc298ac3bd03314bb662c85d717ed2cee3b187690eca2cea6f8c693046a1ada54dd31515352a9697e90f4953718d46f892ec93034be4552497f92fe26042f08a9a92ff17cc2ec897ea66f18d42da43e187be0f84047932ca66b023404783e0a66717cc2ec85ef13494cc61f6932d005e06c4972532fa65e17842fa8bfca65f269c2ee89ca8cc303343304f3f9e7e3e2c3398f409e7f19bc3368f3ea65b0d3c1a8802ea657023404581cca6531a4c11152ed8c6a16b487a85930eaa1d441f686351b6e22a497692a3a54614da993c537264b03dc2c1532386020b02990c2450d694c7e09388f904014c7637c9010a637115428553198eb61e5c1a786930ead4c5e66b870b14c94c5624790f5a1ea1c243858a28a62732943858a4c94bf33543858a62945728ac52f53118dd21e42505c70b14154bae31a92eaa61f04e40e7530d8efa09ac985c68f0dda1b5a95dc77d25754c2697c8cb8a60f1d1c3c5513fa27e1ec2960d01125821ae2982c64322b1289e3858709144d4c0e36c8e04a6031b5c97fc5590969406e06a81f120354bf63ad8faaa5f74a34202913ea5f31c2c52952f78de21e32859c6f121654bd637887f6a5870b5495c5213a00a3126315921325863122979c6271be14bc622a8fc2a5df330c3878a5ca5db06f42da52eb827216d261ec711143d294661e871114a14ba62ec85ef17fd4b8e3cb92e2a5cf1df434b8756a5cb3fdc1ef830b05814b8e1a490d6990b177464252e180ae126a96fc11f20494b7634982350d654b6e3bd8756a5b30d2421083dca5af03b48a952d58e122bda8eac77d23a94b4e02c80550b6536c681e819d1b61496e92d82c0a5a31c2c51e52cf86920f9258ec405163940fe31b903ea4b71a4c92d4fab8f2e3eaa966c05909391ebe47487150ed61eba546c26b151930d63848c34964b179459252cb8ef20eb41cc52c9866e1dc43e54a158e1628526d3c6b90d66124c6d352c7a58e4b243878c6aa5931c2c963ca350e0e28e2962d2b905aa10d2961c3ed0c5206d430e87510eaa22a435b852903954b063a988a8a57f040c8d952bd87621e3295dc26b1ce54ae619b8358a42718ac1f6921288c711842314a2b8e121c2c515520d8ba617946424a018e161c245004c49a41a0fb40da81ca951b1df49024a5f94be1c446244a0394061c4454652b5866e4ad295bc31705c132be95b8caf0e1a30f295bc7090e0e30ea95ac22506b14ace2a4850aa563116c957c5510a154ab63838c84a5571b644704907920e23aa954c23f05c1255638389549b2f1e5c6cb52a78a92160a944c0cb019a4a2292cc3f124b14a96098802ea54749742a48538935326a460685f513c126a62f785f313514a8606b842c9c330fc470c529f983e1c1c60c529d8bde17746435253a4a6335294dc0d501ae4a2294cc1e9085536260ce8d88a52f00ac0108148a52b1c1c650529387f60dd21aec33706b94a46243920e8aeb15d406d4e958eb23a52947c599005d4a363b784050f61407e08f819d03992cde2008cc7203e2cda945c2a92072331a110c22104261aca944c2c7005a4972943c5e50bd2303a942c5e50bd23042941d0290f611bae24386eaa50323443c152418656490293fc423073549f615182d7054149ee38a8c1ca4f31c5465a52778e2a31c2919c5e7246549d638a8aaca4e717642f78beaa4e3457c468526f805e0d44935c59b0ead49a660985d11915285e0788a16a4cb1c1c5e04aa38e0e2a8a8fad1f50331498e19782e89c331d6470c526188022dba5c1c4011705496e10986b6a4b30cac17452578dda1aca929c7071991)))) (q (q (ReplayFast.packedGroup 6 0x7a482853c38396073c0469095021a451402b80ab2783115401753bf9f861a4422a86b6a77b05440078896a777040c0a853b986160b1a159c7050565425601680290f2a414484a80d7276f497c05553b5873a0e64581c1ed02d52b9658185ef15c91f463e88358a6b703249ad4601a2e6231430083cc825f0fdc09753b3837a066a9d8c557096d37060d581c897231dbc6e04b4797220ff45a353af880210da573c62b15cd4eb62cd811c95cf167c0d98ae715df4c8c3104ae78c564e2c30e850b03663f9246ed2b911ba3702572cae515ce1794577412f84724e6c0974adf8efa4e5c3ab4acb95962b7a9d5c3030dad04be09783669573100455c53a98206075473553a788a64462999c45327354cbe999932ea74b0e749d1c1170ead4e869cb8398a4d71dfc935539f8d661d4c348869306d64e76097802ea7370d141a3802ea72f0d2c9cb490f80a6243a511ca2314aa178c51e539981ae12da9cbc34d005d49ce2a6857ca4b7496c4d185f317dd496e2f685e5134d462e030918a96b7061c5644adf96b6103456f4c699ed619cc79b4c6798d249cc92d8c66a72b04cc1b58345005d48ce3bf859b069a1d5a612c6351f3a00bc09885ae965730949198b2aa7271dfc8204cbf814e24fa1cbc161072d2c2e09b836c957f10042028abe95272a4c5854c25984a31f42f18cbea46717a42f28c1493370ff44cd49c99392275432189ca8a0348cc28049df93be274e31d89d295a72d342068ad2959710142008acaa72321644734e958c623a529c7c10f02221d5a9c6c6370a6d4e2e315861aa7130ce419b8ac2a70f04340e553858136072a9c1c59f0c392f661fc80a7047e0b9a20cc41917b14dfe0b083af106d4df62f089c2a6cb4dfc9be85eb0baa300a50ecc7913f6175464a496d943a17a42f6896c943b28742fa896e938327042f485ed135527065f985f5138126e62f485f51371313e011936492e3313c2e985ed12e1313e51785e112dd2e4e5c985dd17492fb65f685e90ba62fea5f6cc4f0bba2fb29bbcdf926ed4e063bd86d6a6ff31644e285df17ed4df64d785d113a1291e51e8a470baa25ea9bdc7630ece325a5a2c7630ed22d129bcce5503912ab636d8aaca6ef18c4242857310ba164c2988fdf0cf54dd60da8620a6e70b4c46653718e8e16b29b7c7b521a54db606580c908594dae22984b88dbb1b746685369a6a20d929b3c40508692fa6073806a88db11b45f45365803605249954dab8ca636aa9b1ca6304522aca9b0d13b0f61241e202890725194d7e3f2888aa6bb1ed4449535b819a19a25f4c46b17d14d662bb856f01b54d5e31a85aea6ab176462953538ea2164c98051d38ef61d5c34ac69523a536c646888cf11363e846d886069beb0fb40da8dab0cba37d29a8c233048200ba9a7c3370ede2272615c77f1855331652c870b19894d368a5856294bb1c3c3838a5ca69703c41799076a69317b42e989caa68f11b42358be697c311b42358be0a68b13bc424864a8e671db42c686430e661eca64ecb19080a3272051c0a3236d41ce31581b507da1414839932ca4f349e465e435b866e048c1ad5341833a0722509c05514254cf61df90b2a67718d469a434f869e4b0299cc3c31e454bbe1e18790a5834bbc385870714ad4a1e31e863f190548a690d90292571272631e863f139147de1d9878ea0e704d405181cc9f7f40bc71fce3f06b531260c581c8987b121497545758ada15d254dc6fb08852a166aa84bc93ff17342ab8664930307240e5850f809e05221a7c34f2451140661e8beb0bb6268a1a7c5010a1e0d3c4c0450f93fe06d41f6834311521f6c28792fd150a1e248fb843f0f75143e28789fe940731245fe85d5134d143e1f68a9b068606d445487db23ee18ac3ad8797250e280c2874a01819a199a280c9ff036a4b042808fbf25822802501c3ed0686280c37a9072a58343d44ff81b507da0d0c45487db0bca4bf4542878914bd4a1e315843f21b5496e2f88bf694030d3c500501b822e05b2630c0d70b0127fe4ff90f5090e2a2463085010df22a12630c3ed0dea4b0463090109553090c35a49ff93fe14041a1905515512f562cc8756955327fc99e90f4950b0fb41a1907303621ebc99d8aa920221acc240823893ff1bdc4ff4a0386860fb492d49ff869e280c31b8a8920f24a1c2408bd513022a6c63b8a03151218dc83c928709022f542f1834f13fe1c2c5424bd5a6820fb41a18ff7036208e46d34a03944e2a6c5018bd50bc6286c3858be497ab2f542888a26989317442f589ca97ab144454d8bd5140530f62eb85f113712f562f1870918791ebe0a0824d06d50d3e1aa85010f5e0d3a552c3c10fe91ebe3db8aa4892715845fa445780a607321a7ca9b07da4ce43d7862b036a312480d849308ae37d43aa862101220d3a22bc1b507da115a3d7d33917aa1ebc87a4a5187621e423d7ca5126724c2454d8493033a1eba943ca892691294699c930914a214025ead0f50d1e18dc54486eb202241e49434a51a68e43d454d8493033a31dc98b93130c7a29445ea9344a68f43d41f6834926762a249a3848726932aa480853478ef22a6c63b85e30bce1e441d989aa9beb3fdc6fa83de8f5f31dc98b93130e16294431e8a5b112a1eba9a2cb3d24362f4254bc7470c41115e1a49072869f2a5c1a78456a6731bdc2804fbf8dee) (q (ReplayFast.packedGroup 6 0x538e19b8771118a215c1bb814b0325503e1d7940ea9c31d6c3ac8cc8a9bf1b6ca6d811f00fe1d6c2f28cb10f4a1e7c0c994dd8b9219f2a6dc75b0eba536663686db18e1535e2029080a9ab01fca68811f0326129c251815f0db2047c3d287a729ae036ca6a80f7039d5356a6b807f29aa13a2a6bc7a50f4e4caaa6ac0db29aa1e943d381cea9ab1d6c3ae8053013a127aa68c759192a53442f48c01023e53442f687a50f4e273c03f819b03260ebc9bc54d3a96a066c0c983af1ca953463ae8c56a99f17b44e652b7824627ea4efc7a50f3e15e434149c99392277c4f451e581e247921e8c77d07410ab619c82ad07a1356e1fe8f9b086a0a9c95b46138eba0fe46ad446188c2184c92e54cd85760f8a566c01f1599532e07490f2a993047c6df54c78c66123c2d6526ba4d600ba95ec7792579531614e829f00fe0f129e9c1eb27a5530e0ed81d31d6d530633882029e6b03ac0738f349a5b34b4879531f8206075498f54618c6a51829fbc04727ed52fe848862d297b015c2d643cb881a0cec1e554bb8ab6477a7fec2d301c63ff2a5cc847063d52de08681110c39348e1d28d22a96b1e9c3d281c8a9670bec12e54b181be01aaa57c54b097552b631985b4a17744ec85d52619766498464b51b5807a0b4c8da918ea9570fbc1b1844c9e13061c78454a9820e0542a53c107034952961f981caa947087c15f51118aa6185c88854a18aa64442696cd2d0635527e2a4857ea93b13548e8549b806601a2a4cc0c901ae15faa4bc11702e14c6e2a4931aa91f0074a4743cd86760f32a4ac1ef02dd524e3e688baa92342e440e51e585e64792205c20b0596102a37fceeb1dca1bfc774548f8056126aa46c02d00560d4c22c50d983aa43640a7548b8a9a15faa44c5210afd521e19e8682a90b219c3f64f238ef20ec479154838df6447aa40c7b50d052be60778af8a8ff1a3c37486b2a79b044c9e6547d80920522a3dc55108b612f2a3cc6bd224620d444286e2a8ef115499152578d1e495a1bcc05f00c20de2a3ad11f053551ce0c59471821605b289ac123226910661f3861d0c42154c22a841907c151be0b08198a8db03a48a3806aa8d714f42b254698f6a110aa33c7770f2134961dd824328ce0d943d18d250d65519e3a986b2a8cb09a406d505fa73600bc095836694ab05147254a4786ea0de40f081509467417c3d949758aa614224b7ca3312ea17944b7497b947a29542f3897a946717cc2f68a3292e325c452354638c96069485c88a0a8c33e742d6545f883e06eaa2ec3ef28b940de1d581ba87470e8c81b545d8746348aa2dc059278151663da878a9f2b150c29f85471f29515e3b788dca8ab180c79450818ede4204818545381e215923e3c451008a1f1a8ffc05d23fd51463658d1aa89f03c418f856510d22132a26c035020a039c0d293f500d111c62898470a897078c2df93baa89303ec8e2c1f12389511e047830901b5511626a8d6aa88704140e981a49a17132428c8d0aa88319bc0ec91009cef00d473b543f83b60542a1ec5a508dd476e31391daa8770fcca1cc75d1ab550de074806aa86b1f7403454338eda42043fe5431a0520aa2a17d13b275d50b61f683dea8570ce41e6542981ce07fc8978068a84f18cc2d6542582ee05d476154238ea61d141ce5421a3361ada920c3f12481487e179921ea83f05d4a0f538d814e4e32585c3f716154d76317935ca6eb18ac9ba4d8d8c6a36323d7c3f70f5d19fe3dc867e96b307c45ac518f81c6463a9e4c7b51c5d2476070891c9c17189470553838c564e0a8fbc3e9279142563cb9094a2ab1de43da91f6921705e4485440383b2100a871c06122a934fe0448d3e855f017c87140c5855e0312563c0e7158d481e3ba9206a83f07549dd541d898a00e4034541b90621f7403380070f81404e0429012865f012c8194327865e0c9c06d54198c5a1a0aa0bc23f22c5505602480809c3b0fd470e5413a0224b74860541180ae12626c9cd930f0538fe71f93aea81f01fc0b08196a6430d341a5868f094a43049909396a81b33543848c4aa81718f481852638136498aa04c08b012214daa03c08d01221882a02cded1a8614c2a01c16527621732a00c165073949ae9cb926aa7ff05641ce4dd182c236b43aa8dd0a7fb1d244ff53fb891e4042934c3ed011a023c06780d1193249a29fcc77d04d64c029fbc0f3015124e63488483202123d635c86b30d221262478c8f50bde17cc47848f591ea17d449c422384c6088a9fad0b90fb14fce1f98d788b4f16242d353f18c7219f24c3c401130d2b960f8842a95272b9454953ef8b22165482853ed8c6a4cac09c8d3aa7d71a4c11b86b28443088416353e9839e072c0868e9aa7cf015c0a44bdb869a41425a3cb4717b54f9601781b107c14f8e1a493928a2b00fc28a4bd58efe2f526d8c63d1b61093609c867d038a18542d7412f849a04ba941c401250629b25cac6530cf92e4e5c985d30bd22e52705c6531c154f8647c8126a7bf04e46ee53dd859610d29edc48327b3164c2d953d7811a023c7fb53d58f46073a7b3cf671ee61eb47bb53c181224f029e9c1f107bd455e38b9157015537963a38de4a70706cc9c153d186020b0a9e7d381096945fe3d5917f0395187e18a861ea79b079c0b54b23807e2c8a9e5c21305894f261a18366a78f079c0898168a78b) (ReplayFast.packedGroup 6 0x18cc247919b1b6d49de09c8e3ca497140c32a861aa403125492551bd8d2608dc6db518988024d849d751698f4a1e7c3415127a312228a745c7590eba1d7c55992b718f13a163d3808f01160b9448049c18db627c246acaad155517e607580e91c99168e92a86d6841f0824107835884b7082412d43578ed2449c95c401991aa17e400c89c102463a144e785e90246168c2d2835713e212ac4d6435786ae1d6c4f64e858eb21d6c4fb4da58a4a03dca4f4c2781e20c6a4e0c7590ebe2acc2f68c2691ab23543ac875d138217cc63c49c180321d744e148d5a9ae00646d288d50eb21d744e2875b137e1c1c4e048d5803217e408f81790306061446a911f19d523563d287a70eb21d7c9f981cd11aa0dbc74248d58f4a1e9c0e68e8b11aa34546718cdb05060a3c14a91bd19e633bc67d8d0305f63ff48f048d585260a3414c82811ca637fc6a388d51c453a2e7368cff1a6e0a5c14882851c8237bc46a8e0c9d0b0f149e38d849b4b1d7462b875d18f61d743ac8c790eb61d7463685f90eba12ac6388cc711ae221c3b1875d0d0e1b04455d27718e91aa639c873f0cba059c2e643578d0e1d943c1916911a20d5c45586a88cf31e943cf867901b5309e3af8984958f01fc5124a358b92155c33342bd852e113200cca35158e01cc8ac8a3502e617e400c8299031a3a346ed8d950206507c4038883141900662fc8e6d0eb22b1c51a807900e63a143ad86fd05220a1414b8def0032397c3ad87a70eba1d7c2d28c53152211a41148c27094228ba00cc0410d761e9439e87411cbe13047328e0d1c8212cc25887f30afe018410482ef29a21444a0487c1105a4224878918f1a6e14947308d6d0112114400c8101020604140178d851b4a0af483a4e85946a17e47428e8d0532397a742cac70eba53a2523c4c9099e3a2251acac7146a291c90081730bf21d6c3ac8e8b09923a3437e86cb0d8e0a3c14a86bb1c2a3a3c6fb8e47224623ec7424e8b958e48042fc875d1d1653a47464e8b82e628d45638e8b00da1f5c85f8a4724021d6c3ac875d0dfa1b2c363828f052a1aeca7394e91c29539e3ae94e70f8208246fb94e98b4a2fd2a73c2fd05de395aa72c20929bb0bbc3e054dba1e24682900c11f0f4a1e9c8ac8053039d291e51a8ac71d1605cc2fc8a470eb61d647368e5f0dfa1aec8ac86c70d96014c02c8e711c1a34dc6f7912301be4802523ca35158e1d742d284c917e928d656394db29ca33fc68385a519de1d6c3ac85f91a2a1bf435d8e8b0f4e1d741d78283052a33cc67d806105de08243e0882d21e2291c2608d0d29ba336c17482d3231e11a451a54dd8a961e943cf80f70b0615fc2928d09011211443df8103020a338c67394dd1ca95396a6d8cef158e1d6c3ac85f91a2a1bf435d875d092e144467f8283052a33cc67d82ef04121f0441690f1231e336ca71c0531229536e2fc8d1529a70a3c67f4e8b8bf21d6c3ae8031006a010c68a89151a0d2b1e03f8173023e064c0cd83af29a60a3c26d85f90de653943d2879f0d06135ca7194db1b9a37dc7458dd703b22b1aa72c7a50f3e1a0c08f81930eba1694a718e9d98ca375e6eb8e9d1ba5538e3d2873f0b923fd472a947b0c413a7633786731d395386294849ea9a705cc25f85f900fe345401a806d0fba208408f819329c2172408f94d2a9c33a9ca208ddaa9bf135426d8e8ca9b7345426b8d06a9af1d7463254d581d65072a68c7a50f3e196433e53818f4a1e7c0f8867c9b271da46c94a8183260a640ca4a238ebe1d643ae8a810eb6288c114924598de49146594c0d8bd24e0244acc0d248a2fc22fcd4d10bf22252a62c6a32451503e1498194a70317bc62f52b5809a24328acc75b0eba243244ac89522b21d646105159912a4ad43ad87590bc6332408f87a50f4e1e7c3ac8cbb0cfa1a0c6bc865701ee15fc292852b271a3ed244ac75b0eba225452388e98dc231b244ac75b0b4617a42f28c190db2047c3d2873d0f4e1e7c7e88c11127619f43418d79296a308c31c86570cb2194c07b819d01b630243038269112a4e04474871322b1291e3ae8bf48bf353443ac875f0bf212ac5b58a47256b1d643ae8c788cf3195c33c4ddf8f4a1e7c33e86830cb215c25b5c75b29b617b45b589ec948f291c5594b6ba9b61b6c46e4b398bca17b44f24a478eb24ada46ec5ed13e117e6a6884ab29a21d642fc8cd1023e503c59c807f0eb6536c2f28cc1023e1e943cf875f155a32d419b8a25179e064c33e814b19a618e4a6b45f9823e5344a07875929be2d0c3ac875f1566047c03f8a250ee25354a68940f29c21a1c36c87410f4e1d643ae833711ba377c2fc8cf30d7a34641868313256a0f74681884f0f96168c5d583fd16d517e608f807f144a05cc25f803500da1f7442285f90b4604845234ddf8eb61e9c181830904ea2b2617092c091bb1dc436c875911b9291e3b8807f29aa047c36c8759148e23760cb814b1592383418182a519b22f5c11288dc95931b6412886bd05460c1c7384a4780fe047ca70868729c60cdc3b884bf00fe535408f94d1281e538434381730f4e1d643e588c5109e215c5648a471fde1f740368cf306060c2413a8cfb19ee0b8467782cb14c52b2603f81730db2094435e8ddf03ae4ad468c8ac901ce3a8c73b84d51d1d4ad63ac875f2569377e3ac875f1bbe4ad618392b52989))) (q (q (ReplayFast.packedGroup 6 0x3bacab4c2951dd92d065a08154aacf12fc26584b708a63bc200bc95b0d7a005c77d532386123ba404383031dd60c4477d805f05d6036406a80f10a821fe48cc886b21721c8439287050f5a3bcc77b86690bfe185c7708e7d079206a245ccefb0a8203c435d82eb01b216dc25588b91dbe017c0f095651dce0c24774904310c21c8439287050f5a3bcc77b9323200955960f0805f06e23c4c84f8e01226e004c12f4f13801e004478948b9896222e2ab1c087041a44aa991c4b12ac216dc2e486531dbe4c8c35d86171dc2558c775808705d6032c28895651f963bd2ab1c2eb06060c147738eef041a0dc4ab1556583b6017c0788a17216e17c4809556384be293c88455619df6032c2a085470a8a3bd477b8ef3095640143298fcaaabf5554102555d83aa075c1c9cedf07263bba9d1c1152745556e10582f50f8155662db8a84aaaf10f446f555582e605ec0b48ede8c9f16dc77181930ce6172477b853f03b2193a489c2ed059634b44899180aaa7134c07495518fae465caa7c1871dc555362e48ef6a3d714fc8f5554b897e037477a80fb2a933b8c1ea8eaeaa8f150477a54d7a9ae19a267ac3d9246d1f161ec81f10aae3a1c06e830b0f8a3bac07c8fd91d5e3b940bd95471dce34a41b78cf51dd9551e19687f0a5133bb413a8ee48f8b0f642ab81f11d0e1f14779861725111f1602f817d0f8955162db82fd01f6152c63395450d7a54da633c82d1062444c4128fef02aa05441b88005020e39f47768eef011a0a340f48e871dca036c774830518ce3baaaa2d1232a87547c772554180261f029dec88d111243a49de553d81f2036a9d0c0752a8149b617782f51dd649b4774407582c2347c68e80751dea550c777838f072a35547d84075831a058429e85411de63bec048845b28f61f0ca9e877d0da601d49d0554183360e247738eaf02c205cc1b780b30a76347c68e819b071a0e041c28eef2a863bd42679197150a1f5c35d9540aa8705840b9836f016614ec68f8d1d1d7e3abc0cd8389071a0e047738a851aaa1aec58f84d509b63bc477c91d90fae550685f94b291f7095c47d9196aa7f116c7d8553d8a76024429f85411dee3bec22d84b500f62efa733c4591ccd54ee68f8d1d21e6019c7728031042200e401784591de154e677683891dbd54de78b8ef8aa6b00dca9755338026095aa98c2971dd554be075806aaa5b3baca95c2931dd954a60788568aa4f0b2c18f552587123bb2a91c3831dd95466066830b05ae0cca8c2c08723095126774931b9c923b828c8c25d118642fc0019190a5cb148498d50c98a9a477a402c617200902be05786bd222a20d443588050e0a546477948058d7a256c1778b5d0a82151c77a8ef703e24b94003820d1dd20c2ca248ee31d5e2014035825d0fbe0dbc3e690c908594b9635e82ef14c21f0441a88852a15201685f87d707ab061c8cb42c38d7a0b6c043808500223ba47708a6107b20c2c16482c285b70bbc03088c722a641dc103820d1dca0b2477482db1c8a20141ea92e4aa031af46a29500aa43154435e8e871dd2083488a8a61217e0b2c3eb8ee5256214847788d7f1d5e547e1468eecaa335464802551d83ca077477b86171dc15466a8c951b9dc2074c77155198c2e545e77b951583b23b8a6a2c00300223512a89c0890a7a0aaaa88c5112561488e76f8ea92445543e1f691b6aa1b19b42b4550b8e1e1b8a92dc2751dd9484e1418eeca4233b8c0e981d91dc23bdc86fc5c91ca93c5e14c8eec91730bfc2a084b5096e16dc2e486bb1dee1eb40f287251fda212445c4ebf831a3bb26dac5b70b923bdc2c185470f5a07949084c6784160b2c1159181179b36d4a154b8589ae47325c1c3f90136073a5aacc6724b6484c2fa85ef13792cd62f685f318bd2b6e5c18bca958b2cd45e683fd170926864d08adb081a2d524d0c40508022b124cdc5c30b8e41124c9c98713362682394c7290549261e4c3899296a73afc0bf8f16968f2b2c5a34ad995b210345a94f0382fe06140c38f0292f7039c86f496f92de25eaa84c16721993c56a848f150a323bd2a84c51d0a263bca498c0eb126251aaa83c17b02a9541602c849ea0df037c83754e180a61d6c3ae94e0aa07144ca35870511161f9427d54e188aa5382a35c51328d5540617e82aaa3cf03ac267856923ce01a28acc52525613a46029915893130be47484987930e2622296c0f70a5a49caa7fc1fb120d2b0e20084051585187e332861f01b553f607d9414976f1a945f84ab9880a2ae25b6cb0d16da0ff45d64b7196e22c5c1fe8bb6a9434d441b4460d8a4e1834a5054fb8b1e4b6aa78c14529f5256e4ab895b1201505e13582a292b71b644ad823f0d72121c4a2495b927653c436c86df282e256aa7dc3f70c6a4caa4b0c24324ad25164a2870912c1420e045808f210553e62448dfd1c2553de319848f281153d62448d34a9e718b46e450bba176486aa78d4f112d1187e3ca80d3019e0244046861ea9e31b640698027115e53be3d087a3212d3c3e045808f0f460b9a0bbc1771e1d38fe19c8e3e94a31de452854eda0f2121ca0454eb86924f5a1f1c08f011a0d241f154e981a2031c199509d8116023c84e54e79dca1a9477854d78cce189431053af8f42110a843c08b011e24041f890869bb3023c04683e91bb14d866f68d430a694ade11d8b0aa337) (ReplayFast.packedGroup 6 0x6dc77a82f504aa14fc77b88bd2b0a3aba45ec2731dce06dc77a82550a7e3bdc0f88eef03de3b7c1b88ee303d639f417a867302fa11c639590d884ab06dc77a82f503a23b8c12a8eef03da07a40f88edf1cfa3bdc0be85bf02a2203c43488bc84ab06dc77a82f504aa11c475780b71dc609cc773806103a20bec27788210dca3b7c0f78ef70ce21cac836820491970084040472b886654b2372c2731dce06dc77a82f5016e074417d891a816f06dc77a82f504e63b9c04280b71dc2079c0f481eb1dbe3bbc77b85bf2ac911c677181b71dea0bd41398ee708e20214001800f1dc2079c0f48edf1dde05ec8fd8d7288e33b8c0db8ef505ea09541398ee703a256141558ef705f63bbc5ae91970fc221a490e42f581de3b8a12ac6bb036e3bd41398ee704aa3abc77186e509be136477c8ef10d7a19cc77d952b036e3bd41398ee700c2074417a947b0b6e11c42778897109222242b18511200e17fc32e864b1ded11c622d82731dce0bec77781e903e2488217ac1b71dea09cc773806103a203547798f1508a2158c446888910f2225c23882f505de3b947748eeb04260b5c16046e59dc606dc77a82731dce035c06484b7097637b4010845308ba16dc779853301020224756817302be3b7c8718eef03d207c477086231dee180c5ef42558dca09cc77382fb04aa3bbc5ae900d11951b9635d80d72a9e55ac7788d1b1df21cac00186e4aad700e4372552b810e0224774943f8f7a3bca0dbd43f1dd606dca958eaea87f06dc75784dd287e03241398ee705de55ac77c81b71d5e035419e80811fa6539c00f802100623b94104957f0f8220b4412822d05920b2c1608ee8aaff1aec7db543f84e63b9c0db8eaf2ad6547c7728209062e0a7477180ed05de01840e880d7019205cc0c68edf287e211c45d8eef03d207c47708ef7010a16fc84f8c670a861f0477986bb1bd950fe1398ee705de035c874913704ae1f041b886bb1dde07a425d8ee11cfa16dca1f556b836e3c5c75741b784e63b9c03081d1036e3be4ab58eef03da07a40f88b5d1dc63b7c7708e7d1dee039c04284db2b1255fc7f788a71dda16dc14a91d11dd63bc41778039219d55fe0db8ef92ad63bbc0f88ef716ba07a477180e709b65624770808504e63b9c03081d10fba43cc772957f09dd56262a385431df6562c779557f84e63b9c1779588aad706dc77c957f2ad5562e22d91ccaaff553cac58edf1dc6039c0f78ef703a210ccabf866f040955feaa7958b1dbe3b8c07381e71dc202140f78ef704e63b9c17d806103a2206c410889728361aecabf558baa9e09cc773837105f606dc77c8ee301ce464c6948ee52b130a2c77541b7836e56060738ee2a01b240c8cb41b7aa9e06da5aec1ed1d5106de0db8ef301122d74395c2731dce561477b84d3232e1f5c89690d51ff23bbc0f681e91dbe3b842df8e7d287d06de1398ee72b0a2d740e8900d097e1354aa78ef1232e00e43eb87d90fbe068c41c885f0a463bec37282f505de3ba477581b70e551b96aa782731dce01840e890cf010a3b840f381e92b01148e17e9500836f12ac35d84d51de212fc95890050a2215cc29186eb036e084ca7386e5241a11da0dbc5ff03a2035416382c1078e06dc770861d03521d54083912503da3b7a806c45b04e63b9cac280d701aa347c68e8ded0f863fc435d92e51de200e4265806b0fae42fc88a8ee9200a40342cb81b72aa3087c1634b5d81ae032405995851dee150c7798b5d097e132ca448ef096bb02cc5ae9550ab0b09cc77381d103de07c476f92031ddd56069118eee96bb42fc0d190d5018609cc77395810d7644543e0825d1dd2081c00995851dbe0dc477781f11dc62d7477b558583a2035c06a81e703de3b8477b85431de6116c672c2c724ba0f1c6725581a1aa02cc1398ee703a25604777957f1dee07bc76f9203a4063b8aac0c1ed03d207c47718edf1cfa3bdc45385430b6e51ec779557f8166030c1398ee703a2035c31c85431de6116ca3d922303ce4032abbc4d12afd09ceabe954f04e543fe0768ee284e73bb414090ff2b0a4354ac081d103da07a476f8e7d04e6054477d95771d3156163eb95852af9561e1798322ab0b561477c827f04f23baca658ee4ab0b55c40748ab6ab03496cac055839f723bc2ac0cee52ae255b4757803706de03a403387d721aa43fc465c1ed03d23b8c4658edeaaff14fc8ff5531aa623be2836d54f1d5e0744771817d1dbe3bb40f3828105260a347708ee71dd63b94042806105f610cc07682d520d955ee1418ee684e755ec771827302f655f6ab68eaeaaf755b475790ff02f63b8a87fd0ff1dc555c6a908eea84e755b40f88ef70a8e07a47708eaf01ce09cc05750ffaa4243fa465c8cb1dc143fe06a8eeb1a5b3abc777843305e2039c92d8ee51a5a0b2416590ff1dd1548613d8eeca25755c48e542739d5e02c417f82f31dde3bac0f681e903e23b8c76f8e7d1dee05ec1398ee5006e019c3eb90d516bb16fc45340af8b7e404a00bc95b01b63a1c175830f060a3ba47738eeb010e083400b87c101d244ac41a80af10d613445ae8ef50e0a5484779557985fa14ec2ab854b0aa21c9477b8ef51de6134407595130c8215a2abbc6d30b6e00b4abac559097955ce0f68170aae300dc94444fb88a213eaab7c4df1df155b61408eeca8f33b94a739478aad7)) (q (ReplayFast.packedGroup 6 0xac477788bb1dc50ac687f80d901960b0c77c8f17056113fe089951a85633abc0578d1f1a3a005c2e48ef91fd212f20eecee303ba3bcc3978efb21b2044c77081d309fe07747798023015e0ac406d80dd20da3b9c030808518ce0404015802909de431c8c28ce51dd113fe0ee8ef30e5e3bec158906d1dce044c7708085022a319c01586bb0d7a51ec25b8ef9201212fc68d84db09be3bdc7788ef50d8a3aba0eec72f1df6151401180af0562036c06e81dd1dde41b4773806102263b84042811518ce040427f8165201210bc77b83c703be42ac88744ff8e5e3bec2a284eb004602bc15880db01ba0774777906d1dce044c770811718ce040401584bd0d7613fca6b8ef68e5f0ac439644ff80c202140ef88c309de0dbc863842f078e443a158d06d1dce20f43978ee9041a14ec0ee8eef00c2044c7708085022e052c6338101015e155c2a885591dee188c7798efb03be180c6c18705125e1fe446387d70562260c84481a70d7a20cc27f8ef91b8a1bdc54f9069194d20f617a91248e5f0774777872f1dda0e14908472f8aa2044c770808518ce14ec8368ee700c213bc863810100523bcc16383c7221e155c77b44ff8a7600ac00e84ff09fa11442888ef1093612fc26c954883bb044c7708115020200a41fd883d03ba431c397855b0aaa3bdc779910f0792438a397c83d022e045468f8d1d1aca1cba90cc5ff24ba3bca397c72f107947ee9109574a2f71724aba41dd822a20f40898ee103ba0214633906d1dce01848bd84ef0a7620c41fd80290e5e1aec88a90e2a2f7008c05780dd05ea036c2a78ef4907b008c057883d22a3037417a80db224b152c77a50e3a0fa3ba241ecefb02263b840ee906d1dce01840428c6721c643f42778849107a16dc0898ee103ba00ac01180af0b923bdc3d686511fda17fc3018ef51de6350c2ba9006907b044c770808518ce07748368ee700c243f43fc81a70056449477b883d0d7a3be4a3d84b917323bcc26b8ef50c06473c77851258056348287ec1150226151c2a28ef71de64024a3d50e38d763bec41ec1131dc207741fd906d1dce018408a8c67005241f4774820d079220f415b87051de6461486cc115022600ac01180af0a76151c2a0850b1dee3bd42ba9009163d20f60428c67020220f488990c7233206a42a285ff21934014779507d858e4494160506daa4a045c08a80291a3e347413890138d9e1b543ab4f1587b23b82727c02301f641f2633cc671c9e3bec17995709d7f3bdc8878ef29c9f156463382eb22ed319e1758ee705fa3bec3968ee705fa156477d4bf185fa3bec057854f24d91b1602e866d0a7e0bd40578d1f1a3a427c44b912d1112507445f847102e63aa4288809108b6154480385ff268a16dc25e8bf102de1b1400e859f15bd2fc602e866d05ea02bc84f9345225a16fca0e8edf02e605aa5efc1d923d520d635e82fd0f8220d4434886b2af12e6626d8b1e96bb1a5c35d8713005a00a40578d1f1a3a0bd45ae8edf02e205a487e84b30ef612ac0b9821f1fc641149e78ee91dca3b9c14b8eaf1732556a5aec6bb16ba09947734b5d92360bd41038025015e0bf45ae808701123ba4779830104261544772953d1d5e3b8c3e0817b173342fc3eb90f296bb0bf42a082f5040e231a48dc1d51dc522f62a085451dea486477947c582f6075400286b08e57150417f909e8abf487477b4533897e19cc17a95110ad511c617a855d1de63c5429e856288bf156405783072a7a256c14b8ef885670c1c8a84273830e01a20dbc2f9056501c6a9b807108b6114c77881b70a663c5477a84c317cd06de038802101f602040db8ebf1dbd06de03884531de202bc263911b0aae009c07d80db05d6008404086d908be3b8c0a58195051a0a4c1de83c329ce1ad47758b9918362fc42198eef0ba6432477d8ee303aa0a041468ee71dca319c8bd40718aae3b8c05793b1096a16dc2e48edf00e23b9c36986cb1df63be44ad8273036e3bd407d9464836f15040db4273815e0bac1798470836f075402f82f50ce613349de856880e34ec477181b71dea01c42af8ef90d8e3bec17e82728abf01c40db8ef50aae3b8c057895b04e60bac1778471aa7a3baa139d3b10d76155c25a85b70b923b7c0ea82551dde0bd48c290131dd21f147704071836e3bd47718557096a172476f81d50b8616dc9d886bb015e347c68e80c30a8214f477d8ef31aca024412a8eef177e0c4c5a0836f085e01c4996425586e2478ca5941b79dc6155c25a85c91dbe07542db93b10d7602bc07d81b71df647348648ef91dde256c1b880db02aa0c344068ee92112440a0dbcee31dbe0754aa240af83a209cc77381b71dea0bd412a88bd1d5e3b8c0578ef703de07c40f58edf1dde3b8473e82fb06e2021439582af0abe11c2395c0af1dee07bc372cedf016f05f477140af917a3abc12a84bf036e3bd417a82731dce074406b80c90a7e02bc0b98fd301023b94010804d096e3bc435d84c3016e454ca9840af836e3bd445e8eaf1dc619c429f82f504e63b9c03081d1015e3b7c0f681e71dde3b8417d808509de20843958204815f06dc77a853f1dc6095425f82f504e63b9c06b80af03d23bbc17d83710dca1aec25d8ded0b6e3bcc0448e4e815f22f475782731dce02bc177952c815f3b840db8ef50a7e0bd405748bd84aa06dc2678ef484ab) (ReplayFast.packedGroup 6 0x2de08b8edf123600ac0ab84bd022e02dc7578ea905ea12dc25f85b71dbe0404158d00d02a102de0158157097a12dc25f85b7022e3b7c08084d9016e3b8c77881d50ce60544407886908e1097e0158157096e12fc25e85b7022e3b7c633810104be05447358fef000650d212fc1171d51055e08b8edf18ce040429d85570aa2152c77b8ef31dea078c04482f502ae1b947354157822e3b7c2ab85bf1ded054e08b8edf18ce04040a9853b0aae15442a58ef71de63bd40f1808905ea16fc7004153822e3b7c633802b003a02bc15884b5096e16dc35d825f1dea054c7578e4f01f63b8c04081d504d205cc5a08ee682a7055c77590ff00560ac425b86bb096a045c6338ea902a63fbc3ee941b1dce1b2c55b8ef882af097c77a802b056212dc25a8023015e055c07e89230566558212fc02b056212dc35d84b5022e3b7c63382f508be3bdc4a58eaf0c92054c75484cf1dd620347f7841121121f747738069000e097a4a5c0b700e1192601582b1096a045c0a98fef1d52133c3ee886488bf0bd401582b1096e1aec25a859b0b6e045c76f8c670202347c68e81e30a7e38040428f131dc23b9c08c90128563045c25f82b11fde1f743248eaf08be3b9c2088eeb1d52219687f9196907b514477c483b89b613547548ef923b23bc2230c1170052150429f8efb1dee3a641a6880508c20472208c0af02ae0c0c45e841088bf192475782b11fde1f744069089097e319c27a845f1dd602cc0ab46498562203c43484bf09ba13647718ef51de219cc238c53308e1117e25f8c6708be01aa27ad43708bf001c12b42b1822e3b7c48d82b082a7045c76f81010b6e3aa40a942b1822e3b7c08080b7029d0abe6a288c282af045c76f805f18ce040401582af060e0c0c18283011df63b9c7778ee903c2021c0ab909f05ea3bd415884db1df21af4881908909ba20347578ea91ae50ac625a84b70b6e1aec87c8a4f22050abe08b8edf18ce04040158023015e347c68e80db124654f406e8ef51d5e3b8c0bd81d5029e0abc7f7808500061f7477080690232046c25f84d11fd63be212cc2591dd60ac420ad5211dcd10468bb8efa8563045c76f81e1010e017c6338371056214ec2ab855909de3bdc77d91bf22150ac608b8edf06e2083412c8eeb03c2021c02f8c67020200ac0ab883b10ca427c15b84150e323bec22f8eaf1dc605ec5074259822e3b7c0f0805f020200ac1588ee706e209640ab88650821096629d85570ab2410c77b82591df50ac61588ee10236046408b8edf03c2017c0148d1f1a3a404c27a80d90a76155c2ac827120863bdc77d836f04b3096488544f59a3a347c1588ee10232046c80984f51de6021c0158029097a2e242db85450c923bec1b78e9889eb0ac4770811b0232021c01580291a3e34742a884f51dce404c25e8b890b6e19241b78e991df6151c4028ef68c93045c76f810121f2203412c841089eb15441588ee1022e3b7c0f0808700be319c080802b06e2055c432909f082a20144198ef7106219247f790f882af43a489b81571296440a158c1171dbe078408082b1035217fc8648101022e3b7c0f082b10352319c04385ff153e20f47738371041a00ac5cc84bd0b6e380488484f517a52e6635d9103106246fc208c4111dc52a7e2ab85511dee180c779483d810e319c08b8edf03c2017c0ce883d09de3fbc8218861005600a454f8efb17121aec8028ef30e0a1c825c4c1171dbe078402f8c67213e44b401584b7097e3bb414082751d5e35a47724a9f86221b4c27f483d822e00ac014853b107a3a64369834d275a12f241ecefb0a8a4322158c1171dbe0784043805f18ce00ac40a90c7225a43a4277853b05623b9c41e83111df6150477a8a9f096e3ee47db84db1de23abc6bf8ef8953f0c4477d85411dea14ec08b802b2ac23ec425a8eaf097e3aa48cb483d8a76045c76f81010056008c01480af01b613fc3698efb0a823bd4aa58e4f1dc612d48d58eae89ff09c425e836f0b6e4422158c815226e08340eec37104ad045e63381010056044c770808503ba13fc1588efb060e0c4c18683111dd63bbc7748ee721fe0f24030811722f63bdc8fd8ef3221e150c855411785623bec08b81151a3e34746b242b183ba0ac4775830106063ba4773883d105a2a7c35d9114953f07741588eeb06063b9c03084ff02263b840428c67107a43f48cc82f51dea0c1477783011dd20f2408a83e501b200ac25e84b72012136c77b8ef90f5a1af45c4483d82263b840ee82b11dd60c1477783011dd20f241818ee7041a13fc06c8c67020200ac88990b9056e06a4382921885630ac4773883d1d5e01740898ee103ba0c3c77783091dd243fc080826921fa354241ec1131dc207741588ee7061e3bbc1848ee907923bbc771843321fe102c13b8ee4856343fc27f81dd01b2044c770808500560ac477b8547107a3abc54f86bb0d7a55bc25b4a9fa1fe454caa1483d89fe044c770808518ce077406c8117022a00ac68f8d1d0a4612fc7f5872f89a63be2291c2ab23fe148c35d80391df2346c77842b1a1fe319c015801d005202bc15885410a8a43f477a8ef30d76172458f94452a7e2e6425f8ef11d5e3be46bf94790fae1f7c85f87cd10be097418f86e306de0b2434d816f1dda0ee412742b180c243fc27f81dd02263b840428117022a319c015892f0f9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133c49845758aea55741b78eeb21fe01c4a918eef0866167c776838907160dfc76f953b0f8a415a2cfceef1dd2023477092cf079223b481b89168aeb05eca9c41f38aea01c40578eeb1dda167c0b981f31d51167e13a8ee50fbe1f343eb91310b3e3bbc3248edf0712183a328c1d71dc519263eb91310b3e3bbc13a8ee50fbe1f3486a80cd1a3e34740f0860f06de0e2c1bf955902a9183e7cc8ee923e63b8a2cfc0cb04ea3b9406e80af070609c47cc820712263ba22bad289006e037403544f585de43fc03880af225a44dc8cb84f502e63aa41b7816888e343fc2b444619de200e426789311de61f844348ded0a663b8a22fcedf03c2488a12cc4c91de2152c68d41c79dda3be4abd8ef9084a3bac7768ee321fe02bc03082ef05320a3c7578ee50412061c69490f306de1f5c3ef9131217e1f343e081c711761aec7778b6312263bdc7748259287d071e189830d1dde071c774443f88a62e12212d5691df10b0eac08eae83f301c4057816b02d216dc2e4836f1dee1eb4885865103f20f1c2ff82aba0a23b820abc0af288e3ba43ef87cd0fae21fc02e895b01b64954188830f1dd63bec77790ff0a8a360cac38409131102ce26d8ef912b613547788eaf00ba02bc7738bf101663bcc0ab8efb023a3bac1518d7f0fae0aac7778ee321fe017403880af03ae09649118ef70b9235d2155c0af09b63be44ad811d1dd643fc18985750ae23b8c12c8ef716c612ac813425983b23fea0abc0b31de602247738bf11d5e135477884db1df2256c25f854b015e15140ab80db1246037415185231dc6075c0ec81d503a63bbc77b8edf1dc20e1486f41579df23b9c35e854508a202247578039015e032c00b8eef02ae3ba41808eeb21fe35fc29187d703c242fc76f825d06de48420abc0af041a4454382882d217e444c3f287d7056e22d403683c7079217fc75490751dc102ce7738bf11d5e1354778803909b63be425f80b31df61af40ab82591dd60c047749115217e1f5c5f48ee284b33be477386bd1d5e43fc6bf87df0f9a217ca85831e82af136c77c895b015e0962059c45b09b63be44ad80af04b23abc26d8ef909aa3bc4057895b023a3bac6bf87d7217e44b487f8313061a3bbc7748087222a20cc35d83711dbe45ec77b8ff91d5e02cc26a8ef1007212fc03587dd10421f5c85f80c10186136c77c895b00e202bc2a38efb023a3bac0ab925b1dce0aac189830d1dde3ba4911883306de05a47718173056719bc2198204855702bc26d8ef912b6150c77982598aea4ac20abc11d09b6152c913829e823b03f4159411ba2c23b9a05bc119015e02dc1838910823301c4012801b004e256c77c86c709b6446205bcee31d5e3bac08d8ee7023a3abc08c80b6823b3b8c757811b1dce14ec3698924823704640bd80b30182030c03880af114a464c776836f1dde237c2178431087e0f1c08d8e7d1dc20474335955f16c620840a9c6bb28350476060853b0cce47c42db85ff235a229a08dcd1d27e647c430790da82330c441898ee723263bba08bc43111bd02de0bd8d2c80e3045c76f805f18ce347c68e8153016e1aec038811d1dce1b4c77d81191dc202140ed811b125e1f3443081571dde54847759587080a1c920abc1171dbe017c0388d1d1a3e02dc08e8ee702323b840ed8c67010a046c8cc90b904d21b54367815306de0404015801d004600a4057842f078e4cb493790130b3e06a454f90050cd23afa08dc0b7023a3b9c1348023015e454208cc1190236404a08ec1171dbe246c0158023003a045c76f815306e23bbc63380b70d7601c40ab8eaf04b20dbc0578eed05863bac21e8425265a248c77a82f5230a3ba47248ee1023a02142cd88c70556082425f8ee52a3212d2161cc6721fe01c405b86bb230a3ba408b8edf02a60dc4777836f05b60b0c042843126350b0e87f82db064600448bc884684b30c141858eeb1dd243fc8c2415782a6045c76f845f082202bc05b8071022e3b7c77181d502ae393c77a82f50d76347c68e8eed05260a3414c8eeb1dca3be48a982c3010a3bec77086d10d9a40820abc6bb060a09a41858eeb1dce3ba487f956280e3055c7578153022e3b7c12c807108bf3bbc1b88411aada3b9a038c1571d5e14ec05b802b004602bc03880db0626558477d8fb12a8d01c603e80fb00e23bd429f8ef684b33b8c08b817d1dbd055e08b8ea902ae02cc060853b016e1aec08b8edf18ce04040159197097e12d42db81511fde506c77386cb0e5d055e031853b02a60dbc08b8edf0fae42fc0ab8ef50a7a150429f8ef31df63bdc2308ee706e210447778eed2aae03fa0abc02b0a76040406081171dbe1f5c86a81510b6e12d40a980af0b7e3bdc0ab8eeb04b215e433342598fbe1f343eb90bf016614ec05b8153004602bc06d84111dce1b4c18794471df63bbc774958707fa0962208c0b70d76054c08b8edf015e0dc488a825f9dde3a1c7744157822e3b7c01180af082102de08b8edf020200ac0ab84bd096e16dc05b8ef509ba3abc754825f018202cc0a889031075097e0158157096e02dc77a84dd1d5e13547788039022e3aa425f84bd0b6e3b7c080825f1dee078c0a88fef0fba01b212fc0b71dea055c0a981171dbe008c057825f1dd610465e380fd1dde49541b88ee684bf00ac0ab84b7016e3bd426e8eaf022e3b7c87f891b04bd) (q (ReplayFast.packedGroup 6 0x55c7798efb0a9602bc134825f04de3a1c774870501723b9c106811903f20bbc0389115105a444c3f282b7078e15fc28884fd0bfe067c155425f82ae3bcc044854b023207e405c8ee705de43fc05782b3230a0b0c12f42b383f202e477382ef21fe055c779808900ea3abc08c8efb0a96148c1598ef90d760962161c11903f202e477382ef00ea3abc87f805d00e202bc46388c3000e0dbc1b890cf05ea3b7a159c1571de6022477d854b023207e405c8ee705de01d475790ff00ba02bc35e80171dde09bc69f8d8311861014421958684df1944777426982ae3bcc0448efb0a9604640fc80b91dce0bbc03a8eaf21fe02bc25f84db09ea148c77c8847116e1af400b95870e4a102477741579df604640fc80b91dce0bbc03a8eaf21fe055c777826928f637b425f84db1df2117ca8085c903ca3bda134c0b903f23bec0ab8eef0a96046477382ef00ea3abc87f86bb04d212fc6a285232a3a4012134c0b903f23bec0ab8eef02323b9c17780751d5e43fc3e185b72aca3b7c2e48ef703ca09a477c84d32a0109a60ab8eef0f8604640fc90ff01723b9c17785b72aca3b7c2e2845b0a9601d47578d1f1a3a3fac134941b109236d2134c071015e05cc0b483811dd9055e2a5811900ea3abc0fc80b91dce02bc74380171dd23be426d8ded0d76104488a8ef1217e00e43eb84c9286d04660fc80b91dce0bbc03a8eaf21fe02bc29d815708be3aa47778e871dd209a477a811904de3bec7dc85451de23bcc01c8ded00ce136c3eb8ef9217e1af488a426984d23bdc0fc80b91dce0bbc87f80751d5e055c22f8eef0a8214f477d8ef301222efa137c0af02323bec2a28ef321a214ec0fc80b91dce0bbc87f80751d5e055c22f8eef1d0e3ba435d9561222a1f0c85f87d7107504661348ef703f202e477382ef21fe01d4757815708be3bbc08c8bbe84d307e405c8ee705de43fc03a8eaf02ae117c77780af0a7e151c2a18ef51df63bcc18990d082af01d475781f901723b9c03880af1a3e34740ab816902d60dbc2e285c91dee14fc2a385431dea3bec77981c70232116c86884d3061a3ba441990bf0fae50dc6bf80311de24e5c8ea8fb882af030403a8eaf03f202e477390ff00e202bc0b993a102e2172477b853f0a8e3bd477d81c70232134c44084f51dde207c1598ee28173484c05c839303f213fc77a83091dd243fc03a8eaf1df2134421482691dca37b40ab40b987260c4477d81f909fe3bd42a083091dd2021c1878eef05d6034487f80751d5e01c405784bf08523b9410882c31df202e477b81f30d7612ac13781711dbe078499140b980ea3abc02e807103ca55dc44b8031111202e2161c0751d5e1b2c16181f31ded10a601b806b0fbe1f3421444ff87260c2477483111df607e487f80751d5e484c77c925b1dca24642148705108e3bcc89692e51afe3bc20abc21103f201d4757839305d6036406880711de6055c6bf8ef100b21096229802e87270e4c77a80af0a96036c013895b1df21b2c26d8d42872707e418b80af24263be44ad80db072601d47578ef903f243fc03880af0da6155c2a884b31df63bdc779826b04ca05c421284fe88530bb4a93442583c63b7a0fcc1f91dd51046270948883f307e4212440baaaa3b8a161c4d71de212fc03a8eaf2a2a1b12136c8290fbd07e620a81f912b602bc35e84291df507e62058efb12b601d475780af04da3b9c2088d3101b63ba41618305222a3bbc41890bf237e21243eb81f900ea134c757426d8a66102c77d895b015e09b492a42f582e605a2136c53b0606256c03880af1246155c2578ef51dee0bd40188fe504da2d7217ac0751d5e0c0c4ad80af12463bd426882f52a5e1f84434950c8a6710542058efb12b601d405784111a62036c77482c3060a44547778831217e46fc42487d700ea3abcab380751d5e07e68cb817303f23aa2208c2fd12b601d475780af01b2104449185570aa23bd477b8ef309a2544c41a81df03ca08347708eef1dd20f647ec82091dc9104603a82c28817256c0578428818b553476f40b9805e114c22d8ef11de6130ca354075aa5a547c78b8ef901723bec4ad80751dea03ec057854b01b63b942088f171df20bac87f8ee30d7a08243e08a61226e0b2c4238ee911760c2c77740b99e2e3be44ad80751dea03ec057854b01b643fc18b8ee300e20c4418683131dce3ba477784332a3e3b9414e86ff081603141b783711dbe06340b4407588223c5c77c8ee300e202bc05c8edf0c1e14cc4268869099a54a490e8ef70b9205c403a816a8a673b8c03888bb1dde3bb40c6913c8173183c05c8ee303aa0bbc0308f171df243fc4ad84cd23d63bdc4a5807d0d9e150429e8efb1de62efc2998eef29262242367c2ef00c23f1a05ccee303aa0bbc03090ff1e2e3be404480b900223bcc22d8551099a05f4a94888d277a44dc2db893d0f8119264b281ba8c1f19cc77143939dd643fc2ac85511df63bcc1c9821104323b947528ee88727154477985571dee156477d90ff00e209c41c9957d09ff134427f439383c607941c944ff80ba0224179853b142e47fc756803108a63f920f9d521099e155c02e80af1a3e3474775860f097a17244cd8edf1d5221943eb912d21aa192427f8ee1011a07cc06d464985ea0c3c18483111dde3ba477d81e1010e1caa307c4531de200e422d8ef30b3f) (ReplayFast.packedGroup 6 0x46c77580111dbe005c06e80cd00ea3abc02e8897213e433c8c587d7226e001c2db91970f8212fc8ee40b580223b7c00b80dd00ea3abc0438085016a3ba477091b1141d046e08c80111dbe005c06e80751d5e3b8c0ea8a0f1dda0dbc21e811b010e0214a24411b80223b7c00b8ee303aa03f477a80dd00ea3abc02e88970fae054a08cc0111dbe005c06e80751d5e3bbc0f08ee302f6046cab8801701ba01d4757805d00223b7c77781e102ae427c89b90e9112e1f5c08c80cd03f23bc41068ee706e2230c0ee86bb002643e42db8996841b04640088edf1dde078403a8eaf00ba005c06e8157112e1f5c0fc8ef1041a00c401b8ee50422005c06380710849083608c80111dbe3bbc0f080751d5e017400b80dd02ae01c4057840b219d07e603a8eaf0072005c06e80751d5e01c4057840b00cd055e7778ee300ea3abc00180111dbe05ec6bb41199dde0464773815703f23bc403880871dd208640448ef3002e516c772800f06de004476f81e101ba01d47578ea9029f053c48190f283f3055c007800306de004476f81e1002e037403a8eaf03f23bac07e8ef51dc613140bd905700d107e60ab800f06de004476f80751d5e3b8c219909a82af004476f81e1002e037403a8eaf00ba225c3eb881b03f2055c0e38ef083f3004476f81e1002e01d47578ef501fa3b8c775843312f5055e0088edf03c201d4757801701ba033406380711a3e3474776837f0716055c772803723fe134441e41578422399a08cc0111dbe3bbc0f0801701ba01d49018eae81731b94008c0751d5e3b8c0c38157217e005c08c80b91a3e34740fc836f0efe08347738331065a20cc12c8ee90692004417e8efb101217143ab4011841a3b9c0ab90bf03f20dbc4198ee9002e0464198825901721dfc12e8ee301ba01d4757805d1a52095c7728011050e225c90281d31e29097600b811901fa3bd405c853f2a9909661068ee702ae42fc0fc836f10663ba400b81191fb23b948f08add1ddd0836a9281f982321054057807102d2055c44f801702323b8c07e8ef5017216dc06e80cb00ea3abc2e4819b1dee07647f683bd050e10b40378ee51dde101c2028d2882af1f5c00b81191dc603f477a80dd00ea3abc0a9c4cf07a9046677581191dce0bbc03a8eaf002e03740fc84cf09a63bd477c81571dc60964410818702a507e603a8eaf1dd6046477384f5103e055e05c85c91dee3bac03a8eaf002e0374771818703b219bc1028eed086210cc777838526d9046603880af023254940b441199dd602e400b80cb00ea3abc0578d1f1a3a05842e285cb0b92411477b82711d321aec3658efb1df2151c179955310fe1c943d68eef1412066a05cc071015e05c40b593a102e60dbc00b80dd019a01d47578d1f1a3a02e477a80fd1dc6066c7758389070a0e341c08ee71dde2a1417781d70d76464205cc071015e05c40b593a106de005c06e80cd00ea3abc68f8d1d099e02e47758ee3033609ec1c2838d07023b9c7778a8505f6075c35d82ae818b17642f28ba4817301d42ae8017062e03fa00bc20d002e155ca8b401780ea3abc0628ea900ea3abc0fc80b91dce08340628edf03c23bbc08c80af03b63b8404681e31dee2efc77d80171df23a1c77482ef21fe097c3ef87cd2a4e3bb41478ee4818b03140ab8ef503f202e477382ef00ea3abc03880af02e205ac1b7817304be1f5c85f825704ba001c35d947b132e3bcc2cf8ef084bf03140ab8ef500ea3abc0fc90ff038e465c77884bf23ad03160ab8ef500ea3abc0fc80b91dce43fc05780c51dde3a1c774825f0d76445485f87d72a9e2ac212fc0c51dde08340ab8ef5023201d475781f921fe02bc12f8edf03b6078c7708ef7011a2efc7548efb099e005c8cb8ef91a36118212fc1571dea046405c8ee703f201d475785c91dee133c33684f5111a11c2062c20d03c20794062420d82ae3bd408c81f901723b9c17780751d5e43fc03880af041a3ba4047825f1de200e426281c723fe35143eb87df0112004435d90bf113e1f34779947b04ae15441b78e8701b63bbc18683711df63b7c90f8169080a193a12fc20d1dd2023c0ab8ef5023207e405c8ee705de01d475790ff00ba02bc229825f213e022477985511d0e036c777830d1df609a435d88b91a8a12fc3e1426981123bcc2a880b91dce346c4ac86bd1df1097e1068ee9011e055c77a81f9015e097c13484b71d0e036c25a8eef061a22e2134c25f226e04640fc80b91dce43fc2a88ef3011209a425c86bb05860b6c777426980ea3abc02e81f921fe046405c8ee705de15447798089233242e42ab8ef71ff6210c191843101b2083477480af0b6e09a4777842d1b3e0dbc1e383d904ae3b840098a9f035109a60fc80b91dce0bbc87f80751d5e017408c85511de602243fc887d0aae3bdc0ab8ef50ab23bec3d68fec841b055c77a811903f202e477382ef00ea3abc87f805d015e021c10691852086427c35d883f10c244b40e38ef108a6097c6f69117096e3bcc77d80d90e0a479415b8723086210044c18eee84bf01d475781f901723b9c25f84f4838f00e4262952e82af04640fc80b91dce0bbc03a8eaf21fe0174057854b02ae071c4ad80db061a3ba4043825f213e461489686bb1afe560a12fc1570a9602bc0e3895b01b60c4c137415784d2055c35d94af04be545c2e4915a82af))) (q (ReplayFast.packedGroup 6 0xcca584beb8aaa0ffa5edc17928952f4e1d5945e956f009c55b4ba58c4e366a5cec58f297d2e660f39074972b1bdc6924b8d8ab21e5480291df01552e2631685b4970b0fdc9cf490b8206242a5c1c3ed27c92d961a693a496bb02448394b538a824d2a573c01d15cd16762ce8de496831e749e1424d8c62093256ac7a3172901be0c3806e956f006c934487d90fa4d92449c62f11252ac61a592e6953f114c9ec4a6797f6302c31f8c0694c31f0c8e885348e531ca41514a4f89aa2b82521c0552065285e070820083b7076ca544a0f8a86144c33891cf26be22fa504c18f29f9280e87491372a6635ca4e2c549291111060f48e86887710ec22087aa937b185c7ef430d861a361a4dcc17d14cd26960a181310d29266e3178573090e14c21b2c7b706c9265622990c4932721641ba4989932e13a24c3c40d067650ca4c1c48b0b6125ee37b92ee92b31ed43c7494b86761dca49ed497171a16ba498c7b90c620fcc71982aa880f1be4203491b8c621a0a48cc11f2681245e24389138df2491a47cc6f90dc923b66db8751298d231e2b99290918718bc6cb48bd87861e4a45cc6ef0fed22de1f8832b2551227e668871519a914163148505090214da43fc54f0b0521f643e85dd137121f643e85e10bda2faa43ec9a30ba62692280c50114062fbc4de85df18a1219634792da909b3cc478e817b1d8921267a483c91e99210e14d883f861e09c241ec1e908590d961f783b706ca1d243c7483b8b1e36fc2d6883580ae114c24d4833a0560dd2418c03f08de521404b482987664182406c1530dad20266c683c321491f1620087fc8f5b18d40e781c507da4fba3d4d34717ea11a4616472f86621132395c1d504011c960c18af88e47060c50646ff83025132372c4870d711b7686681651f510dfe2a9837e80e3151403846d580ae4a5c24e46d19aaa12d2367c029005a4c746d3849c8d8b015c5b2465186c63a6a327c7b921b5192e1fe840d1739183e2a1866f0c9516ae264859fa88244bc5f4457583062be447c8a0c8abf041473b45398396013c0e4453384c64e4a291c111251d13fe1d78267083a0e5a27ec6570a9619ea27bc3af02c21dfc1358fa7073a1d3c3a0875309622b7c039819889eb0ee4316813f0b5e1d542c98595294111c66ce82490d6d11866aa84b884bb09243d4825d1bc20daa22fc75f27364edc3ab41978ef609ac820839702c24f8c3aa874f0e821d4c2e68add0aae07c425880db15be0c140398197053510a655f8ad4802f005c21486e10dbe3302214c6dd1991109603f86f30549105639c87431fe510461dc8b0a88171c343838c368813163c2c993f8880f504c96e8d9d21824bb21ecd2b920524a321eac15d069249fa1e9c3f527360daa1d3c49107a50e8e3d0853887270fbca2e805507450e361fc81c8832f0154025819687170d041d39392870f0fd46ea438187ea08ec691437f88aa497217ad1b905ea17b42f98c5085eb46e417a8c8a86fb15cc7e742f5a372179c62c42db8c7a3222161c63b192d0ade64d928719590abe15789e7138a173c4e842b386922f6a157c2af269226f2157c5e524610aae3dc906684df1edc8a492cb04fe1112134cf0916a5097e2c794c684bb120c24a85ab2729096e3cb91670855096624294ac848f1d146d4420d87ee36420fcc70b148507ce1bb85bf206106469bc819082af07c43334147848e051c1b5415587da1e5ca1c41538ea61d141cc411b847e495a08cc52925e102e64c38993080a10344ca40b787e6112205ac7a127a902ce2928de900424aca057c0ef1a2d01d61f783a280e311447494017982e3f44610401180223b9ca9080ae80233bb403882fb1dde0bf477d801717e23bd41778eeb00223b7c03a8eaf1dc605ec06e80b31dca43cc3f08869052a3be426880b52aae157a05ac07100223b7c03a8eaf1dc605ec00b80dd01663b9487987d7217e435417d8eef017e033468f8d1d06de0e1c1be815504b616dc35d8a84816701c417782871dd502be775807105e23bbc1768ee905e63bec1778ee72a463e92038c07100ea02e400b80ff016e3bcc77180111dbe3abc0578ee7016a1f5c86a90bf01661f0c6f685b70d76550445340b780223b7c03a85450a8602da05acee3015e3b9c0088edf00ea3abc0bd80b9002e03fc08c80dd00ce07e441d80051de23ee48e886bb0b6e506c7f788a6815f4a240088edf00ea3abc0bd80b91dd6046400b80dd019602bc87987d70fbe44c43e6811b1dd247cc05a8eee82371f7c3e680b91dd6046400b80dd1f4a3becac388bb08624db477740b9823201c406080111dbe005c06e80cb00ea3abc05780fd117a3bd47718efb0a7e02e40bd8ef71dce3bb4aab91611ddd0466038836f02323b9c06080111dbe005c06e80751d5e3aa4507411986de03040088edf002e037403a8eaf24b63b9405c8ef501fa3b8c0bd814f21de15d473e87cd002e02e477a80fd1dd63b8c45d8cf51ddd02e603a8eaf0a7e150477b8efb0da607ca05bcefb016e3bda038c0b900223b7c48d8070816b082c4894071823202d47738071002e037403a912b1d5d01c600b8071015e021c04480851dd23bcc770821907b239148288611170502d600880751d5e3aa400b80dd02363bac05a843109ee005c06e80751d5e019c0ab800302a502d608c80b502a6055e008915a82a7) (q (ReplayFast.packedGroup 6 0x19544ad84a50db201fc1509351151a2f72257c4af0f02348c00b937f13da17b46368b8f188d348e13584af1a4613dc63683d50bda27b227bc6d909621dfc4ad875d0b1e42445ce89a515be2e3436b43d592b613da133c07f075e256c36c83d51bca099c13185711b42122c23d8f9d025a3c126f2c2a3240a0c5c1fd8435227640f25c0c5e10ba626fa406c77d060a0c1c4064655869a4ffa257c4af0f02005c6468e4b075e01fc0cd81390ba631b2283cab108f64bca257cccb191a1d9c691895b0db209ac5088aab1bca0fcc1d48a8d0f721954223844d17020fec20e841f06620ce406d8507194216343218a330d0a12bc9fc4de5991a3794725c5e113d937966468d2302ba177460c465587e60ea43dc8447083e107432a844c95631d743ca859120022ac460bc14318492c0e1d489308cab0cc425480da8b3b0d24581942c8a0f18c42ce86550c36305c33f8507256505761d7826b0efa256c36c84a500fe066c0cc9417054204d4094815d272e1a540178e730dae084c1898e930952248c64c80db0cf606d49ad4d239c9632c2581d3cd074128463be90cb07ee0d044ad8de51df60e94691826b14220e641ce84b1160540063ae87950b222ac42d8848b090a11ec573802e9c97392c2f989ec9c9717942ec8c6d10a632325eec26b0efa0fcc1d586d900fe505c150832b17ba1d443a587530e7a1a5c0a9839d1266485c0ac81351c952f761d586d900fe505c194826b17b92f560988bd49d2709ac4ad86d9094a01fca0b82a115ba0c148c1833319ba3a4c6bb4a8d882e0ea45464bdd8efa1b5c254872c96cb2d949da485d90ba4002249c49317b9419e1de8930a0af0ef45b05043a04a2aba0bac175263d4106316867ca06f18bc341503394ce18f43218bfca0570fe4814c0a70c6e072a813c14d28653afe0a6864321013786a788de0816f1ee405b4b618f7211325a4c3b518163afc11d832b02820a9465380809263424c49886748c972d845678b610c962d225b0cb6107fa2ae457850218b1e474a806c32521f50c46065831101020a7a77fcec720de3bfa7fdd025023e38f27fccc110bb230027f6c9ad0be63042204c4091b19306e1fc8c1a9fd303e40404fe5a79a07220c8c29103213f669e381c89bc318d40a28de10b5d10263a884089fa307a40e4424d8c6a09346c68139266e1a0c33e80530a5618547a24a7b866229ea1cdd3cd07353f3e1a183b91c393f1e11292589837029c173449389262fba601c0f5066511b65fb846d18352f8e2898be2935f26bc6014fb788fe509a0a7c0e9029d3ed60a0939c82d7042c0b54fb1a74605aa7d4c7b907e61132106c145041a1d542d74fa5a8b21d1c7824f8f87da45b27c4d0bf0fae50da7afc3fd27ba3e6a7a2c1c9205a07123d6c7ad1b1912861fc84a09207240c0ed4f4383b2080279ac14507ee16c43aa83669e2f090c14d445780ae115a78ac75707b6528a52bca570e22310268fc30b1a3d381637a84890f161e84702497b8eee25ea789cf8f1f121c147af4f0b8eb61e5c98c926e9e131d749c785a914853bee0158de51422348a77cc7a303913bde91b82e09deb1e7c3d3844c9de73d143398f969ddf32ec9428c649ddb3bbc8ae8eec9de30fe41744eefa2c61272776d16309352ed65c98bb50ba22eaa659ccb3191e173c63743eb87d60f7204cc53d0a2e158c8a5809897ab3e742d942f597aa49aa157c2f5055d11ce2d2804308e53bae318838c9dd3075457c4ee78a8215a2772c6f725792cde59b8b9a9dc717d42ee89ce966f30846118a87166e2d7a64acf9f197632542e78c789dc3510c9fa8e44856305fc1584edf93da27044fd417782ee3b1a75fc3f5214d15562e9937c8a17155428541dd83c20dc48f181dc9d63023c9054eaf810a42b2756c5bf03b535fe07491471afd3aa606480d70b05301631e863b180933863ae8ce09d374ec47ea4e998cde19b47a14e938252071273ec5970b99399e2138f6a9c9f37b43bd85cc9c9707140e7862b2789391601a80e70302019a719c08705da427a717c0fd0b0526be2db932f1826176c4d74e01913e33626f2c3a51c9537863aa85930b2a4d441064c03a65e274460185f1191537563a487530dad374605392a2998b3ed4662407980f20a6a419c833086d37168c790ed221936d622993b09b53163c6df812d08a616b25b0cab916c10b8e10f82e29b3f43ac63a46598cb254226cdc17d1d61365e2158dd091a710dc4698cc6951f1c245474d9197162d9e3848b66922b016435789149aef08c411e802e9aeb03442154d738b1e384a534ca7122ca29a21e6c3fd079909560f082549acb3c2ca128f1a9aa332ec2f38c789a8b0ec48304d438dee490a69fcb310e0e2cf269cc9ed1a5b1c1c4fa4d2985020e8217bc2fb05ee3d22692d43122992b161128d3891b70bb446d49a193422b1268fc7490e821d3c3aa9550822b0454ab94d1da4a2324a09ed295194904b6096813d005d285e0e98a168dff074c37f45ab807216aa0eec2fb03b9345e0ea950699eb1d74a7d4ce581d2465a66ac54128a52b9e0148ae6994f0fcc9314c67a9e24fb22cec7510b392d063cb8b4095ab18c456a4c5989a254d2628c0fd10fd19d63dc8e2e882b18bc20a452d8cea14b20a3c3f5028d30de07e8cf8982f18949254c0b87724ada603c0e91e692fee06f949a97e3) (ReplayFast.packedGroup 6 0x384a65bcc330e12324a639c19b021606625f2c2ef28d92e8e3018ee096d33bdc14f4b0d90be1b8a27bd20d09ed296e1da8a5a95c731cc2f28cb6936b2cd44da4a5b828a0fdc79a8367091611ec9cd48a98272066a36fcba307fa2da2119c141048208cc36f483d965a1794586414187ee35341b6814127351b7e1fb8fb527360d9a1f4c34307d21f6c36f883d11511b7e1a183e90fb6361c1ee44a980aa00ba212c3bd084909165c286b30ea61eba11cc2390db22b8c122929f17ca08fc25486b8848b08e436f86e119822b8c36c8a5b047e1ae4247824495c708e436c8be51ffe4a7c571823f1b4e0c5c1958c1f1736308c93d92fa9b4f0fe46d34fff84721b7c2f48c709b4f128417480a111e92f967188a5b8dbe08e452d4ae382ba2bb211ccfff023608e250fc70915c508e66d3929e841b18d40a293db041a16bc2ca823894372f9450d8709143d2f96385871117c9369e6d386e11ffe17742fa811b191a214c4f64f0b8d1e1dec2c78b9d1ae6120c7854fffa1ea1b646d392c10d1e4fea208c24308213fe63ae90209fdb447c14f4da79b4e046c777ceef18ed3bee8e4842e9ddf17a47184e73909e21548074c4188ce31026d3ce731b4e4a7a739c6e1253d375638387209b5f1c649a24da78bd231b2622c5f50bd226fa5c0c6950dad266e2418c24906f0fe46cc477d819a0cca283ca8f155d0e0e1528383053d12a62478837048b311466742358b362e1a0aec23502ba141c122877d0db205cca7c8bdc846b141c0ae8235091e12a441bc6df133508d611a877d8a0e057441b877c939f244c87a477d89521b7c3be8c1e93373bbc60f477d8a0e057412f8eee8953091425485f518390916254850702ba256c36c877d048a12244cd89cf0bb2279470986b90b262dbe2ca8de49337122403f8daf12410916254877d09524dac11ac99b0dbe3004283815d12b6369c12282351f3a17647098c10933712a4283815d199e266c2478c44933712a40ae8da7047e296a3bec50702ba1df441bc63529e91df6283815d0db21df44f886df13591df649c8b6e8953141c0ae86d90d1e3754254893927f11a063858a0489534c3436c877d04d615648ef8b8d12b64c8473984a88a0f141c0b988370bc2348a32ac6311701141e32a883702ba1a042838c710dbe2fd44cd8d9e8a0f057428386df0ba6300464990dd133751ec4cd4eef8e122f9a5c0c7b920291a0641b8f9e8cab20dc0ae895b261a1a048e4855901b60c1c32a89cf11bb174c4e146558db21df4135868f12b60ebc32a829d1702379241bc15d106e08fc777483782ba20dc6ea86d911ba1b7c77d85ed17ea1b946cf4efb93ea26b438486e5136d237646e8c709ddf20dc749cc770bda392e4fa870b12f137f64db870913e92ce659c8c650be6270a41bc161075e20dc0ae8dfd047e375452d86df1c63307c3858a209bfb4dfc0b0815d0db21acc5008dd58eb61a3c98684b1171a48cc6ea4de5848a08d40174dd592b61b6492b92dd048a00ba6d6d00513352d865b08cdd888e38c433e44a98d1e1df43ad86d7095233726d3c6d90d71296e667870b14b5349606580d90b0133763be91c923be3ec41e84ad799ae1c24626443988722b5a651c5ef1ddd314e2c78658975f01fc1d782a4974f122497540c5818a2ebc2e98ba6970f1dfca014b8188a640425b7c58f276236b2558c48f1bfa531a556c4812021284635c84811b4d28063488e9a93c32e04a678c52936b27842f289be90bb11ec61247ad8e1a26d2312c6250f551d9e1f9930e8a7314e405494a48d3b4ba46074601819228022cec75d0eae1e6c2d7458d8eba1e542c8875689ff102401744f7a6aa317a210c4210846036a27ac45325fd04b631985931f3a04b424885b4895f199c0f58620881352f42d743d5973a126c6b942678a961b420aec781095e057413380170db61e041ea86db26fe23721eacc71171e3792133c15d095e1b8413383d504d612ac4d685ed09ee2fd2133c26702ba12bc37084ab1fda0ea4135895b0db213fc61583971baa107c259868101b5099e0ae84af0dc2256c1338fed032f0ebc0cb4267895605763d68b03095e057436d8c9104ce17844f84267895e057436d8bcf19221e0400b87ad12b6167463884f5155a10245c386011946334c32182670e8e1c3442e44098db632449bd87810c02328c2c68e4b11ca102466946019bf237922cec15d095e1b6c283c5d319211026321914c82bb05741d489310f590576135877d0f5a12bc370895b08123004508815d153a273c2f68c570a0e33743898c83139e1b84600937b12b6167464b8bb316de498419c918925061ec40c1869d11ca18046924409881228443b385e113091d9e3d684af0dc21d9c4ccc5e113591d9e3b3826b0efa256c25285550bc22ac466e89dd0e2616344cc930513f926664ad88e51c9616744cc4e4b90a20ce4536869d118916762ce8421084615c433d935b177d10263d686d902ba102425786e10ba62fd26f2c70d1ffd1eb625786db0f5a32d42ec8c908f5b12bc37087ad1ff1348e62b85ed139d337631a826b0efa256c36c86d70ea226942d747ad8f5a2f765ee8c890bc227925eec5f30bb2273a546c707192520362f689fc8f5b2a343c083af0db201fca0b826b101a0a8466e877d0caa256c2528d770666032464a81390f592a363be826b075e)))) (q (q (ReplayFast.packedGroup 6 0x125424781931f3a4fdc54093ea818b07e406245bb8822051a0fcc769028e06cc5cb81f9250113c62c88aef23b507e69ef889b0e0e30f45d38b9f17822ec42788bba828f051c0fc898f0bc217d42f685f316262bac5838b27171e18b457d94f50e1a2cba272c1d913f107e60a389f50bda051c63a81f9028e1da40d9858f0c6a37842d78aaf023e45ba0fcc5f30bda17d42f081470ed206cc3c08c8718aa2ffc810878311a221446f083c5155e409408f8179266e3ae42728f24828f07e463981f90b76051c325825f0e12262a325c1f91ffd051e0fc81470b7707e463985f30bea07e42dd8fff04be192c31694f5143d192e12f870915e916ee2fa81f90b762ba45c7870725a916ee3838b1083f324140fc864b0ed206cc2dd8783119e3e844b5870b12da25f49468715095625da4b5c1f90c961e0438589708b7716ec482c1f90c961da40d985ed120a1e0c4678fa112d61c2c4bf496b8bda25aa4bfc96d147e4a3438a84ab146d25ae2f0870b145d24162f681f90c9628520fcc64b03f2392a2ddc64b0e1625aa0fcc64b0bc217d42f985bb03f218b4482825f29ea286a482c64b0bc21c2c52241f983f2097c51345bb9bc216ea3d7c6891359192e3258de1120a25fc4e187af0bd226b24bfcd39120b192c6f085f50bda24143d78bf4920b192c2f68de12459192e32589850366192c3b4878311a221447fd90e487d73e743aa90010576094494983ea8c97192c2f68a950bda1da40d9878311a221447fd8d9e8c9717d42f08769036629dc3c188cf10aa3e8446888510c6a16ec4bf8a8b120a192c6c9818302fa40941bb833b14e5241631a94f329ea2a8c08f902512092a2e31a897f0bea2adc5518b4d1b7e3c2c08f9025151649d49464b4d8bea17846004aa3891253cc70981430ea25184541c2370d6d25fe2f985f50bc225fc5418e4317f925fea7a8dc925be25fa2ddc1b30c6a2a8c2fa85bb253d2a8e2f987690f0623444288b4d1b7e047c8128aa2969b17cc2f092ac94ef267c3b481b30bda417c538906914ee2d345d6903b0f0610340bc907aa0d317d45e48ee1173529c619b8a70a0bf17b45d487970be617d482f8613047e3c3c7fe84891735417e932929f26ee24f282bd19b1b6e050c0988d9ca07b483c9e08cbe9b83046c11f82e11f32370437c829c9c8753248124ab59c864a3455a4a198e162862538c33b14e1405618e80aa8947128c9cd4ae98e0e2ba25c2cf990535091685782448dcb1be412186e48f5f090c37c90af15521eba1f2d07d07c91ebe3d78b84a0033e7415d91289ffb08fc60bc6350d6e50846f88691182d370617082e91f3251d21fac16d1b8205ba0a3c707131904ce1fa813308e21adc3a981469f9f12e47a2c45d0b59342e06f8d0a9dcf1be480a43698df20da2554c6f91551296ea788a5a94031a3c5004e7787e24e12624c0f11dcd1b3e01286ce968303bc62446f58f72246a106d4f10419091e37a824695cf00ac5734aad8f362d02286c691155904561c7811485cf1e74174850d05cd07ce3b681f2875b0bbc7fe426f875a09ba71bc53d2a0536861e181948833501c20c4d0b807e342a68fc1df28c5242e01a890a8d9f007c367460f83b2183a2afc1850abd02be0ec80ae99474fbc6c64c4983b253023e3c0890f8d11e60c28e7684bb42bc12e4471a15e11c2225d335267d04be097814087730ee470e8fcf04760cac2258d1f03750df623c837c813f027c9174b4585d22d141734ba1983612845a2c325058d127e02b849e8b531d5c22c85a92821271e2f485f5138d25be3c089b50e1e25ba546d3d1053928ce3c08ca28d1317a42fa89c28483090402b836c8b731a0c157437f87724e6c2dc4239827218d41c641b386fe06cc11c8689188e30f47cf84ab20021794a6c4689847206cc5d3837f0d12245c4e7cc770bca4c22344c239174e3cd22dcd05f00524da21bfc15d06fe34fc0d9815d06fe2cf411c86d9202a2bf21bfc23903661b642dc8689139e15cc6d0867b0ca60dfc65f92c0939f311c344c1b30b7208e44ad86890db208e480a84d5139d24f63848ba08d1319ec2e48407025248ea2dcc2390366057431885b925d630f409c848b2476395449e8f4503de19ea2dccc49146605745a28e37151a31d45d48c57152a31b463d8689066e16e2546cef70ba62a32624c1b304721b6462490158ae64052624c1b3047205744ad8c490252101a624c07f0c6248ec0cd8e5518921e8c2038683003a3d1271bd067036528ce11c81b302ba04dc31883f70392395485e436984862aa41dc83690256101a4e0cccb0db6334a0d9ca33036608e45ee84ab200217cc4e041b3836608e42dd8a33847206cc31a8489260506ce0d98a33036617b469c4dfd876a24c26d6c1f11c6d06ce59c823912b6155420381b31b5a37f20d9c1b31c1537f66cf85ed1bf9390e9158aae95531d4c1a2834721822aa216fc2df1c8516ee3168c470ae612146fc85baa04305b4a3885951e0927064e089ec9a4733846234c73961217b44c84a33a45a31d239bc19918e655ca2ddd0050a6116e620285bb0b7e16e439b45bb946616ec84045558aaa348a80ac4871b41273e4e782389e6b367c2f28f34a00332c436d8cb496232c442f0898c9fff2c542f089909f6b0fc419590569e6b30fc3848cb89def31b42e98c8c9dc312244894da78b26) (q (ReplayFast.packedGroup 6 0x233e62f846718751c5e234846b185108d6015823486cb0a94365829a868b4ec425b83650b9909c685182a1068a09c2120c24126651bae3cb80b70e2e1bac8a047f59aca06040bd8f06889b113426984c7099a3b42226c44d0992130476d444d9daa133c7c9436581ae423a03ac36500ea234c1448297119d01d61da89310fea0ed41b283ef00ea0db41b38289068e11340dd80b52ae625ae0ca911e8feb04dc2f943b7a8ba1f6c217436592d60edc3fa836512e30a2c469496b876a25ac49885f292db15ec3e1854b264d25ae09b8a24929f152c2c1494d8c6a18dc24b4941a84a3af249ec9ed0bc23232482c90513c917ce2f989ae8b7716ec60f49058ac226da2f9d32f0be523e63168ff291eb05fc78e48db9efa3dd428e8f00888b1edc99e844491a70fbc1db87b70899233e1db90b10e92428a463c0570939210e0708d4a8e373d1c77e82d11e9109b65ca92c0845f09b411742d785ae28e238cc54b1c5d1bae1898efa8d1740cc5338c05182908160738204888b210c22246478a9a19f2322c55723ad182e13a9300879b0f3430584d109863b22305cecf098a3dd2304c7b90e5d17ce2f985f10bae27422f9c9e70bbe322a1d6c48f0af50b0e10483ad29b90ade16182b68b7749ec61144718ac2312a15bcc89197a190c15b42c3a50e0b0c15b43eb81b244721e9c3d317fe2fcc2e78c0e87a70f4c92785d1190d0f4e91e8c62879b3df476584cb1ee10e1e37d879286ff1dd41dd92f686d74a145198bf484bb1e543158d98828f36749cb90d6827717d42ee89cc826735cc6b6865325ca19ea096c69515bd04ae2508c1b06025542059c0b3167a02cc50583f9026604ec0a3812d016605cc3189065025638f40538129026a072c4638d9d014e14441649249090200bc9f582371836128415d8e49052a0a5c58485e9159e2bc455c8efe82770974096813b025602cc3c08917152509760598a0a827704b40598707018904b605981331416051c096812a826702cc69f412b81662bf2062cb25160902ce12e80b3155e031409d81330d36051c0d9836b17a204ac5c5876903661e0c46c8873119e21547d088d111360cdc81d811f06ae08948cd863102e60fb489c81c9033a4c4c98b8c770b121824202928d17224d9c2e9860b0242022421b82f323650dae06290f4827704ec12ec5bb026504ee09d80b3155e06cc099869b17a22e2c095c7690f06234442892b911b221cc8b98f5f025504ee062834e82670314960412b8ed21e0c46c887311a245cc1ab8337207601041fe8f9b11b610d2062c0b30ed2051c0d9878311a221440998e3d018a1da40d9878311a245cc0a3812b016621440998eeb033a0f3433588d910e6233c7d0817312ba257c5c58cd7036a1014946921b26ce329421b854701da0bcc32389f8825702cc65c8147025617944298d9e8267047c09b9042825702cc65b85d9197103165e880b3828e0dac20880c506fe04cc0a3812b0ed204ec0d9878311a245cc42885b702e6097456a80b307d6382c6bc819d023e0f348128a7484bb19ac3b481b30f06236443988cf10aa3e84468885104ba1c2c98b88ff140a10149b388d3251a2e4438d8645257e409212ec7690f06236443988cf1f4229344a78cad129a10149b388d3251a486c38d831904b90dfe09980c506d6097c0958c770bca4be21b5d2c102570dac1fc8133028e04ac09d8133018a0dac12f876903661e0c46888511ff617cc3758a950bd22a1a1b5c133028e302c0d987690f0623444288ffb244909760ec8dae827728640a3813304ba0fe45e4812ba15e0dac09d812b08e212041bf436b84920dac1c3875325a10e1e12490af06d60f4c3a9924c84bb28640628133179206cc34580a70c6e0fe40e5819d236e047c12f87690f0623448b98ba904ba36ac538903b14d229fa12ec7690f06233c12e86eb070d1a2e06281331792097c5d485e517850fae2cb937516ba37d2059cd6d0ca602cc33d41338ed224f40d9878311b221cc4678fa1026619ac0a381730e123134202928d24364d9c469871b0e3225044a180ed09c90e1e2f48b9a84bb29f45de825d179d04ce87a8147070e3cd409991e8870f3cd43848c3f03661da43c188d110a2031438485ef188e2f9c6e7811f204a2a3a12ec68b0b124b2209fc7071ded04ce09f8132818b03140a38411028e03140fccc0b258103160a38387018a07e412e8a950ba62a720fcc0c5151d071665b85dd17cd03163b481b30f0623444289025023e0d5c1128387028e03144768ffb03f2071477741f991da1e0447c9234818b1da406281b30f0623444289025023e0d5c1128387028e0fac0fc90f48c97315c2ee8bf483f3071431881f907f23bac0e78e5501422a0447a43eba1ea06cc7cf87690f0623448b98357044a236443983f91ab62144812811f066e233c42a8d8d266e319c24a83eb16cd17ce3b481b30f06233c7d08ab4870f4b0491281b30ed21e0c46888511ff647a2096d4f7237a04b4a63425da9ee123ca638df1025904ce12e90af049204cc1c393db092a4e6a062c14717921044062424d9bca495a062c0c5028e2f240fc81b3172609343b481c50f06047c4688851204a174c53c424d975207e60fc87a307da09320e2c631247639540e481c50f46224c33e868303de40b400e817083f341943188d8d0272073c0e493371caa) (ReplayFast.packedGroup 6 0xb84174844b011e028460b8483184a0eac4d7932f0b1e1dfc823907e875718d45e9813919460e321b6c63507e60e4c3c083ab136e23c4997836d0efe36fc24a848302624e5c6ce81470b1a1e649df91570156020420f882b0e5d0eae1d581390ece4fdc0cd49cd944e17bc50d47678c6a1d9a29cc63107e614e24e3c32b21e9054e91b86b327d64ee40a949c184c64ca220ec39307e643d417083a90376088620e8417044126de1d48fa88ceb0584500462582c20652270c71114c908e61fc88b706563704324823888970fcc31a875b0f2e112a1c9c39315fa2cf21e5c48d08fa2e0a1c9c1b321ea02cc1c988b7054e1da43c188d122e636441e58ad68443088416386f9263a37c2225c6131e1e305c2418495184a0aec170843b08950e4e27090f501661e5c1c986131e1e305c2418495184a0aec45b43938ed204dc0d987811b3e141c8b785ed023e0e4c563836a89c31d6c318862501663fcc65386750dea1d2c2a686b70d6613842bf499ba402266a4d8c32b0639189605983f30eb61954312874b277e1adc0558aad20ba412a4d7c32b02360fc43ad88f90c4a4efc39390149333057c98a49939dc62664600498fa24e33b23d7c1eb01b51a263d786890bda2fd24c5c9c717f217b44d846258f7218924bfc5e1192d25f60648c608bcb116416f436786ce0d1c2f28c6c92f30094013869892db4d6481b46618192198216fcfe31abd014602882de8ae315c434149698c5a4f6a4b1c6371ba125860298b44920b4d647eb48f788c614da13bc27711ee0202480d299039516a62ab89888a47031c040446d8cb215c21c0c48924710d86233846c84870d842d4413784860e0409b43a5805e148c08585cc868324144d64243a582090c09b83a5068123de56e83988c97096c05543418682353203cc07901b50ff632585d30bd230021a3c3470e1e179451d43bb87fa2b0c56c4249993a2ee2122cded174a4ec47d78e50826f092447b8243026e0eec0598901048a0a54250940c928305f421b48f7849202cc09b83bb24a50df6053837c91a7234c0c3817d1d75234e760817f1e3122561ee842d07ba07a47fb47f58e1e28ea3edc55514391b9607e8d5926620cca370c40519990fde132829e87d316bc6df874726a50dfe3fa89411d690db669a85f2826f0fdc09b436799620d1e3878a528687525433e423ba14a3c12119d48b0cf90836106840d080a2d2a106cabb08022b420c8d2a70a6d04de09b87db04860d0c1064137826e2e540c8820d9c3a4b020c8c20d026e1d3c74a4137826e1c9c12480b3084e1b8209bc20d04921b940c881371bb20d0c3ed91f704663874710896128e202cc1f480cb094a3f4c52e826913dd05dea7e8682826f0924106819102ee08ec09b8367028a1b94710820d03220d1a0bbc13706ce05143728e21041a0644379887c826f0834372863102ee04dc9a1417782ee08340c8824906da08ee11980d301a202cc396823a86db1b9410681910c620db42528a9f10f90db6372820d032205141a3c4a510f906463da837e82ef1b9410681770c6204dc0c88b0a82ef1b9437886ed112a0db4148824901662d1c1a3816d084e05dc4fb48958de61bc4372814510f91b961069215049212c411980b312d114363d488d284db0364950420d841a0d0c70e834e841b083411990970c6e23da11dc95b0122023c2138963168e3c4a106c02d12f208ec106850d258108364bc802d0476083437292c0841b25e4016823b112a09b410648ab915631ea11dc23b1741225625284b112f218dc44a8453082325b4298420d8dfa08342088b5492f325e45ca8c4692f30924059940c91ef420c47b48958122116c11943fd96fe2f141fe8b2c885310a45b847b18ede1ec44c988e6885310a42068abf169d11a644a8c0d2489119e234846718dd23f65b68ad30802101455e48f791fa23da233c46708d6310a234c46908d630ba120c24112f125c64e08cd8920302cc52f44a3894627ea3bec9b70e1a27b2312c7950c491b865a38e011edd128e37089ec877303643be43b781f20ba21b4c0d501920cca124c249077201d412490a906d24b02124c3b704921d7c801874f0ca911163878b3087df1c9c18e828b05121c0a124c249076f08ec12192c0876b35444fd4393967227ea1c5ca570e1a1c3c51442718e1e3322124c07514b60ed4851874921420abc03a83b5214642a412480770945092603a83b5214651748548aa907de0924152829b0de63e64564424980ea0ed485190a915520cac96042418e1e27b20fcc1f10b99050659d878280eb05046fe807482831d3c3cc814107de0ed48018367051252aa03ac3b5028201d41f7875f03f251741c983410efe09dc1c5839d010205940638d5526d107e6120841103f1090685482330042050404080cb01920cc40dd83b7085e08ec1a7414180ea0fbc3af83b5028251741c98241212618c43dc8fa90556107c20e917f01ea0b7c06d93590cae19fa120c141076a2954a2e90cb16aa25c48a44141876a09041388249226642bc229814084e342a412083b507de08cc11d832b169200b4222424192020ed4960812f00ea09040dd802d096220fc78b424192020ed4960812f04820ed403a84b10652090c138424192020ed4960812f0d220fbc145905504821ada222c44505361b2c37e417782ee3c7a469cc4118d9))) (q (q (ReplayFast.packedGroup 6 0x24ec4e887791dca1e8c20f839a919f0ce4608823b16be1e5c4e38c2315da27bc467840517361edca1d48cf866e308c8138c01119e20442c78b9b0f4216bc08f8fbe93df2bb461183391822271c5fa81230b9e30043bb87c517361bdc85849c18ede0dd49c890308f8b0cdc2028fbe8673271c37b87928477271c61183390f8a1ed49b7921515da3004206877310ae214489a902517ea047c11d47c5938e30444e887c517361edc19c8c23138220445768c01081a409a3e2cc23067210040fd8fbf02462fd431a87c4938f0ec44e349e7a5c627462f38bf4938f308c57689c713a230041e189ad0dee0efca3485bb173653fc60849e38b1e1ddc99d9357068b120c1a249d1938e308c5768137150e0f0c4d6814d077e2e6c5c887d311d616ec946460b8d1e1ba43ba860a938f1dd43748aed0f161dd409b8a8718461edc3da947f17363044112922928ae18e431f863d0296300473e8c0893834dbc6088635253e308c77287b7173607ec3e2ce3f0f8a047c6df8c008f8b50bc3e24523826e2a1a00dc01b0a4526de1258237005d26be177918c905720ac0e7496180b225824cdc1ed02d5260e0be817f1d8525fe1098137049d25663638fdc917f14f428988be9267061467648cb8aae4ec47f8930a8e5f00e403494d501ce3cca2f9cf030be605e40c18eb68be73c0c6cd8eb284871d7c1214391897612e406688ca87170ba41c5426984d24bd42f942698be609a439783909233447c415d38728f90e4628087790f1e1e849b585ac84d324642f98a510a0209ac31a882b04c617cc4ac828512fe04c40a1802f126651843bc875908b20e44134497f8a020fe431a8fe51bba197c49982b71d9925662f98a5104fe09e4250491992321402499c65f0af60d044e48f7a92330e2c13186dd8c661b72489d3cb15191c5e3a3871692031e8482c48f98dee2942478c2bb26511a4e3498a82919f1edc408485d8f2a18a470c43e78efe0f9a41ec631027236ea415ce5128f612e422e861a8fab1de44ac4769884623b45b794c6883f204499d86351b7e1e6420f476788a637921cdc34907360f7a069d15501a603440678091011a20a43cc87a10f460c54a758d96832306442bd4417a4f2278a1f3c34d280109be1a4841707ce09ba398c7310d11115e31a814308ae16c23a8c32b19891cc60a189828e5f1de43ac87178ea21d545b246eb8df6519a36ec423184a12440a185b48a6f1f0c53085368d3b1cc467c4471997611c4610453380aa093a1cbc34b0a65065e1358161072e4f8c7d386591aea065a050c01b004e1274a04405b814208f403b848b0286016a344c85d28c1028e24e88c7014515e642891730af1184e05383f90c6e38f430981ca8ceb08c411e8bd51aed195e059864b826e0d1e0d9834689e34214223434787e613f41a3875d14ba49dc05384f111f2192c9bb8aad0cad13c627e8a5d09e2234471e811f0e0e029c5578fc722bd195e32a859b0cae07d414a86ea8caf1954381859b8b360202325c1430145184e08693e689e3331c3c1876909e10d1e27e8347014e18dca52861312ca0cac861461389fa0d1c05386370c25191e94b93e72545184e1f9832b24b206ec1de93e88b3703ec81f4347868e13f431b859b014e0fcc7da93e924b1166e27e869b0dea15cc94f85e90fe915e61548919285513f634d8c4689e32cb441e85ef0bb22bc45c78b1689c31ee45b0448d90421caa212c3bd00fe0cac1f882e1084a2e120f9cfa110aa07ca23ec85710a21a8c95c443d80fe03ec2bf43718c4e13c217dc37105f5108e2c98fb6848f091c702440f8f2a4014055855723de1e643cd81f10f3a1e5c1828ae5087a33744ad874f0faa1d0c21791f9073902f612d80d70f2e109c1358925017a09f484c81f486230c1c1884407826e24ca1f1c40f1e290f2e0778bde8727114471b4381897e2ed217dc2fb140509769e98666844725fc4fe41c585e642da0d5c717119d01ee2bc807b01fd054e0a9811b21e905662708a2c82a7088c87a83f902a612246338c1682a743d41118913070243d41fc8223038a054c1c9878108fa123432593970df2101c35993eb15ce1d443a58b4502b20abc12e86dd0f7606ac80481c3106d0e0687a8223122643d41c983e3038a088c203802915ce0f2c2118f9f04bb1dfc0b2859b13fd05661d7812902b20652111c1c502a60e4c3c087bb070218d4393822321ea0fe4309825d0c964efc3a5874f0156305c4cd831d22ce24048ca89c08447088c1a7438186d607160e283810726071427e815321ea0fe4111864b182e264c24184950b1e314c6f68b870c8d192e012808b1689088e1a48ab7182e12542418c250d260aec11146478906192c0a344fd974e214c09c8969097107163188393026e071487a83f909fa313c32385551226123437c86b327d61d4436e86590cae13648068b688c8f04dc87a84fd038a0e4c2aa863107f2313c489863107f2101c01481b10796129c9c2842089fb0e4c0e2937f089502660728098838b07141c986890cea1adc33a86b309fa346a2c6c6470d0507160e28709196e177460f436da53a1a72110c8ab0bd216ea0a9c36d07020db41c986f9075243d41958913116e42749f582210796054a225cd9f0ba632da20fc13107550db64e3836c883b163c2418b8707571254241814686db0e4c20e83f306da) (ReplayFast.packedGroup 6 0x383c17882f305da3d347ac8f4905ba3bf428b918f1e8e084c5918f4f00b22fc476284e509023cc2272c0cd018e114c26c802f096e3fc4366938e85bb3d2404a8f5301e63b142728f5718b23d1c16e900a89cb3d6404a8f53087e09ce0e38f4e80fb10bc04a8f5301ba158c28b8efd01ea54a47a54003812a3d4c7aa853f00fa3bf407980f51e9602647628f31012a3d4c21780dd030e01744468889225a02bc0018068813310bc04a95291ea501f67988083012a3d4c7aa853f085e032c27285b704e602bc02e80011d8a03e47a5807d1ea2026416482d3059a3d1c6c38f4880fb0174762807d0f8509ce21780951ea603743eb88890ac6147428b8f4f1ea21f0c26c8ec5006609ca272cf5503b2020c04a8f530a7e10bc06e8505112e4d1444485ff0ac6144428b84e48a0b10bc04a805d1d8a01f433d8936885f02547a980cd1c1a383c25f84cf098213347628f4f1eae03e40798453087e3d2c77e8f31096a3d6433985b705e616ec7aa842f03b23fac28285c500be3c722ddc0951ea6133c76280f91e9613347ab84c11e9e10fc7ac82f30a8212fc798867301e63bf404180dd1ad63c7402f817d03aa27e2217c0951ea613047a784cf1d8a013422980c7272e4cb4798867301f219ec21781bb07763d32282c0951ea614fc04180dd216e4d1428885170bfe13968038f50885f032406580c7265a4e5c217409581ee03ec77e8ec509ca0254676450392fe3d22231c4c909a63d3c21f8f56812b1f6487884631eb203ec76280f71dfa00cc07e8f4b01ba025427988c905923d1c1868f4889cb03ec7628487830e3cc2231c0dd01fa03ec07b8efd1e62118c7a78ec5006613245f484870fb243c47a580cb119202547a482c91b0d121e3ec90f11e9613cc7a34481a3423c32231d49d09aa03f47a582f301f63b1407b8efd0066020c798818708c635ac78e84810a8a3d442908fb30ca615ea240c1d501ba472a231c0fb1d8a3cc40c380fd1e960bcc02e80f71dfa020c06e8f550cde151c27243ff9e623b144268181211e3c32153cd711ade1eaa0e6c1cd054e36221edc23f02a50e7e0ae88e0867f1b5c2ac83fe863b05cc4c742bb899e448208cd397073d02f63a587950f3a046c11f92430e4e1adc05e80ab02320ba414b825b852a07d205ec74f0e861e5c4d8831d04b6109c05e8295067d06be3ad80a7035e3eb43a58aad249106be5ec85030f3238f41fc9029021a0234053875b035e26dc2408505271a118c1ed929b1ce906be71e83f92052043404684a120ae28440d78a891b3a1adc2408297005e0aec2dd41af89420c041fc9029011a38f40868a1120ae140c3cc80a70eb606d40d782c72aa21a4c2cb8619090e241437b92348a070fe4814808d0e8e2f6411f84a106021a140d786c10a064032360c637197e1f2430d468597b20fe4814808d1c7a04343a2924d047e1adc240802f05761284508829720ae16ee5cc8137052a06642dd4647847e2d122ddce3d07f240a408680a70c6e184c3238693036a2d12200c401014e16ec437885122e60aa480f942a8b7745f418b902909420674562459b875238aa291c0e713f1107e5a386571341103619e819500a6022c19e84e30a56243c0948139092e3674921439b808e19dc81681c10a5615cca07859a84c3185c4ba421b84c2086c44a43478d022aba19dc78102ba192c1e24087810e33a219acb43068e2cc217ac81d2172207c874810703b606942db82ad8bfe197a03cca7b00f10a76082824b8c06347a0a7c103029d06c60d881f3036630820d8cc23253e06c45cd8075150e07cc6108cc711a221443ad824b044a29b45af87970caa06c45cd8075150e07cc6108cc711a22144125822514da2d7c11f834e849706c45cd8075150e0fcc0f98c21198e23448b981530c6e092c5af928b023e38f40e48a21033a0ab460f424b83e630840d88b9b198e235c443876304961a143478c1d0b761b02125c75b03e630840a986370c9e36dc1b541b183e6308466388d110a224ec14e929f066a0fec202840115da2d7c1a483ed1f1e0f74a1681b1035a092c0a98e3105720aec54493592079092e2008b5f07f610145768349285a06c41f683dd0f2e1d6c0f98c21127608941098e31026e092c4db8a871b3a0bd41af8c01023e174c4b48bf4866b4a7c0f98c211f46307c0f98c210e2610c493d930d01650a760f984310f7630446108cc711a2214494f8137150e0a741ac835f14da1cd419a811f16be0fb489c8db118110a7621881f31842331c46c8873044a054c97e8b5f166e45f415382cb18362882137c14d27e2420211dc6f1276107ce94f88f90a4608ec4d681f312f630020f9c26f16be308c576840d067608ec4d689c703e6213c812811f032a052c4c39081182218e49e4426f95da271c137829d06731dd4988429d862e0ce45cd8137150e271c14e839b0dee3f321cdc63918461e843da8c110c7e18f46008c090b2e37b430d429d9846101419b89c7138248a412882250dee0a7219cc23b135a1bdc552426f95da1d6413787b7067228843888fab17cd0ce611f8aed04de271ca3f85bb0e4e0cac7b2426f826e2a1c611876f1736101458e913f044a51fc2dd423b8a46308c11d8b5f06723044467826f17360e6c1fd902f10da3e843fe8c0113ce1a3c60e85bb1fc10e6e19c8c1104762d7c0b988cf138e)) (q (ReplayFast.packedGroup 6 0x10fc7ac827303120a5c79888cb1e3a3d2c3f98f5500be0bcc2018f5284e71d9c367843f1eb23d1c10384530a221a6c762803704e6093446587191bda3d547a98f950cda0aea139cec51e8e14440378f4b299646d43f08efd10d214ac4718f52840b0274101c057121a02340868453093218dc0de824d26c105b62db85bf096a155c7aa411183b63c7204ec139013903763398f30813b02747a9806f133a3cc204ec0dd0af604e4088816d1ea2080c979809c840712fc7a784510b4201bc69a81c31dfa00fc28c846f10ce1f845fd80f882db037408bc003022d0276037865f0139045e2a48580822303740018a4e821f062419e40f583b63ca206ec13900063cc406e8485129d03767068e0f1e9e509c97987470eaa163c088871702da3c7406e80f501f3137476240f5897e14442d0803917d21f5c3ec90d5107211bc00a88a70b7e197c7aa40dd9c1a383c133409d93923d52037c06f1e61026e02882a0813306cc373409596720ed2041c4cf1d8901be037809880fb1474418406f80de060c786406f830e3b140b980031c1a383c024810b026e0204a3e863509b216b499d8717203500f609b8148800701f477e80f51e9600f47aa8f31012a3d4c338853f085e000c41188692a51000e03e8efd00de03d47a580f3007a3d5479881d9012a3d4c338800301ba03245a08201086605cc7a6838f07fd01ee28e934d164501be04a8f53007a3d54798867101e6037478e884d0e56207c8968116807b00f47a7800300de3cc4087842f012a3d4c06e807b01f203cc7a58efd0a3a2c8c3f487ed104221a466a8f5929763d342198673040501ee03d8f29007a3d3c001806f1e62043c21780951ea6037476282730e5e00e468787d70fba50a477e81a3104203d41008f4b0cd610cc3308f4d0bfe04540d281071e3901ee01e8f4f000601bc798810f0ea61d243aa842f012a3d4c06e80cb1c1a01ec762827300ba1cbc687912d1dfa03d404d809d1e960f8c8828f491ea214f4719407b807a3d3c798842f012a3d4c06e80f901e63d2c77e851d164601ec3f587ed0f9a21a466a8f5929763d3421982f1064100f61028ec50106114c01e4083812a3d4c15f8f31000601bc0878af9103a43c433982051d8a03cc77e80f91e9603745b980970106145c22a8f50821f075c0ea8f4d022a3c7201ec0f31dfa000c3a48755018e3834707803d00763d1c786810f065d0afe798806f00061d4c3a480c91c1a383c0b9817d1f623c72102cf31012a3d4c0318273057e3c740ea8204890f1bfc79442bf800601bc08a8f4d09523cc2041c0030196031c16482d3059a3d1c7a4821500b24cb415f407b80061d4c3a487550196383416482cd09c901be04a8f5300de3d3c04184871d8a53543eb87dd21aa20842e48f1d00f63d340f08f310ce64402243c08300de3d3c04a8f5301ba03cc77e8f310b923c743398505091a1fa2041c0831e6102660be8f1c80df01bc06085c90132142c76288f5090d142e7a6842f01f213647a581bb1e6210cc5cd4487890e3cc2272c3e31e91121e76280951ea608163398205022f3b1421791c0813302547a9806f0b923c742a08f59087e3d5c2db842f01ba139476288f500f63cc440790e90ce621dc40f85fb22ea057408b406f80de139476284870131139600180c7009a114c996939720b502660378ec509ca3cc4217807b1fde1f748e0407b9e6207542db8003085e02547a980dd1a2e229c0ed836f000a3ca47408431013101be7988f4d09523b1407c81bb09523b1407c8f4b08660bc40eb806f1dfa10bc04a8f530ce601ec041c17d09c901ee04188431256249c03d88ee8953075c0378efd085e02547a980330ce60ac65f482058fba2084880406f812a3d4c07980f51d8a3d2c798843303ae01ba04cc673030e48fc5f44003812a3d4c001807d1dfa02647a782050562383470785410a7a3d647a885c30b8e14a487042b189523b147988187012a3d4c33991e7000a08142db8f3109523b14001842f01ba172478e81d50561081604c8f4f09523b1403e8efd1e62061c07a8f4b000610bc06684531a4212d435d84d71eae33943ef87cd10be22ec37186e71e9a0574325936c813312a4762807d1dfa3cc40c380951ea619cc07a8f4b000610bc232872f0fba1f844108869189222fc7ac8f5108b602640608205086210cc7a6936d1f7a1f0c69086c709d101f603e8f3084e73b14064817311ea061478685c902d501f62548ec50066000c21780951ea619cc5f481870fb21f748788821142e3ca42858f4f04e6144428b807c8a1712a47628033085e2fa43ec90f10a0b02545918f52895303cc77e80951ea612a47a7851d1e6219cc21780dd16461fb4434856a89cb172478e44a9885e0b7626c81b084e7037404b42139e5201f68888f50800702547a98f550cda02547a98f550a7e000c03e8f5108b6084c77e80f301ea3b147a582f301323d64446850b225a14a413942139eaa02547a9853f04261f9c3f6912d10d202647a580f905ba3b12109cf55000601f47a8845b018e139476280f91e963cc417982ed1eb23d242858511200a463c8d086291e8e3c34a5b82130951139679882dd0fba1206410944085bb3cc4019842f17d101f604a8f530a7e10bc03e888d111644b487882dd1e9603d407c8efd1e623b140198be885bb10bc04a8f531c1a) (ReplayFast.packedGroup 6 0x146c8d041bf800a3914786412d800a3c34082806f025a283476281351e9d062600190d10a92001478688150c9a06247a58d31060a21220c4c0051e1a04140e98815034a17fc03780ed040219ac094866f1fea3d520a8c06f060e0c4c7a581171e9904d622a804d09c646a2096c0051e1a074c3928f530252039ca20855f1eaa51147a7412983a6001478681051e3a04a476280e71216157c40a8f4f034a17fc7d94129800a065478e8f0d020a01bc19e8f4f141a1fec86a81db0b6e54fa08bc0ed20910456001808f177e3d540028f0d00de153c798844101da0764794860304025244a2140858a22145c24c80531df901ee03781ef00f63c7201fc03917d10016002803f1dfa04a403780851e9e04547a98f31037a3ca40e9866b01de08044118869098204b408b90070ac6144c7a8412d80de02147a781151ea600fc77e8f31037a3ca40e980050cd603bc100881f225a5354762881d217217fc97994a7007a3c7208bc53d022d04a603780851e9e04547a9803f1dfa3cc40de8f2903a6001433580ef0402207c89694d51d8a208c434881d2172144433d8d490982158c2a08f5916b22fac7a68f490792413c2ff9004822b02147a7803f1dfa3cc40de8f2903a60014335806f022a3b1401c80e70402207c89684c900d1045601f8efd037a3ca40e0804f000a000c2a584dd0102062478e857f020e19ac7068e0f0a4a3d4433b8f550c0616fc2a18d1e810b00fc77e8003010a043e295810e810b00fc77e804f011600140018453010a3b1426c867b01024ec409c8129013b09344864085807e3bf40a88f30807f0014335803f1e9e02147628f31013a3d4c26780f581be01bc5fd82130fba3d544108f42813b027479481bf1e620214762803f1e9e001400180f5021f13547ed40f58066037c7068e0f0a22025c33b87e909023d5204ecf31010a3b1401980df01260014318866b00de000c0ce8a170396207c40e87a3225a43c45fd8097097e1444119891a8107020c7a94085810a001401f8f4f0006024c31886830f46072c02b84d9040604e40404085800a00fc7a780850cd601bc271810f067a3c7409c8f310e56207c8748453040605b407a403f807e02160708f30807f119400286311c1a383c0428f1d007e0274762803d031235cc81087170b59027679480050cd601bc2648bfb0fba208450b8f30807f3cc404680851e3a042c01f80050cd601bc0018e0d1c1e027428880970fd2208410081d903ae3d547a685c90aae437c4cd8115072a108409a8a851aaa1854096409d9e62023401f80050cd601bc001809d012e1f8c3f488751042080406081d903ae3d547a68557220a11045df8f51216a13ea04ec51d0a323d4c04e8f50810b00fc002866b00de088428880848443001401f866b00de0884042c097010a1fa2110c519022f4ac47a8409d8a96000c8828f551e6216ac07c857e810b208403dc72b1e6100160378085097e001403d8f4f013a045c28885251dfa00fc07c820597f6037c6824117800a045c04e40dd80fe0aba04ec07b1e9e027406e803d1d8a00e404284bf040a027406e803d1d8a1f74410822103de3d54a208f308443001404e80dd007a01ec2a58ec51e9e3cc42d582731ea9070e17580da81bb001404284db1e3a001404280dd0b6e16fc7aa84dd1d8a3d4403d8f4f013a01bc6858efd038606f40cc82af115a2a5c3c840dd800a021426e8f1d1ea2037476242059d8a01bc03640dd80f63d3c01c8085097e01bc6858efd037a3cc4794890317d101ee00284d5010900167a980dd000a3d54042809d1e6201ec01e82211e3901ee7628f531e6200147aa807b1e9e021425f8213040a3bf2109c0ef00de00cc5fd87d90fba43c441080971d3e285c2888212840b3b140a8cf53037a3ca40e98b5a800b3d4c04e80051e3a00f47628f3103b22d6a002cf53010a12fc03781e30b7e0a84762820521aa054479880050b3d0a8603d8f4f09b20212102c4bf00de03ac3eb919680f73d4c04284bf013a08147aa8f3100f63c7401e85ab1d8901ee077853f0cda01ec7948107137101ee0de807b1df9081679882051e3a07bc51a42738b92199a01ec10b0092062401e4205810a0814762822180fe07547a9809d00de04dca3e810d15f20bd479442059ea619cc077806f29aa12343ee41f38d4e3d1a097c3371ce64092042c085025e3d3c76281ab899206c2097c12f0fe63d4a097c0851e9e13047988673025e02741b58c12825f02147a7812f00063f2c7a984c103e504be3c080851e9e02740018f55025e4184a3387770f4208147628049010206241488f310b9a3f5435b866f25ea1fcc2cc8ded280a3d4c7a881ab09262f845f142058b6e3d540428f4f00de00e42648f310cde0dec5f4412f9e6202147a7806f00061f0c7a884510a8604bc76280390992039c034868b0fae17fc43a8a0f09f23d4c2888ae0825f027428080851e9e06243f98f1d1ea616fc2608c00810b027402b84530932243431b94ed013a015c4868453093206bc03780031c1a383c0428129282a3b1409789150d5a3d5c9c78ff10a9615442ac8f53069e244c26890b5135504be0018129282a027402b890d025e1aac150412f80ae24342298e0d1c1e4e3c35986c9087e12e47ac877704423802042c09d00ae2434229812f0932081479480850a2200bc0a487670d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc7a68f55000a14b488f82970b6a2a047a581bb0b922d5c21986f1070102fe0078f510112021c7a681d705fe024c76280051e1a16942328f55017e03bc07080ed1ea63bf47a582971eae1374144852d1e8e1ae42da8bb680a3003c7a88451000a3c342d2804308e611bc352851100a23d1a05fc00f1ea202240eb82ff01263b1422880051e1a1694021806f213e46646c187ff10f2444c40d846f0a22146477e804727ee0b2408b8a0d1e96004c7f381b71e91024e02e84c901ce41ac01f40879eaa003c7a880051e1a000c0f880930a9a3a1c7a480bf1e9e010c2d2845101ea3b140cd805d0992039c01f87d70fb244b443a883908de146477e808b177e3d6404388b503a607542ff8f291e3a2e64089842119f903d60028f0d017e3d3c2d28f55001e3d44037800301ea3d645ac8bbf1dfa023428c8b51020a3ca207ac005017e3d540f880030126153474380f520c62f1a07ac00f1ea23d243828f4f00063d2c07a84e705223d1c72c8841034e32a403840f59e9e3d5c26384dd036102fe7aa8093000a02fc072cec5067a037ea228194817f3d540f88003012615347438f49001e3d4404480051e1a01bc07380bf08c63d64a4e944505f216dc9d48f1c817f001478680351eaa024c5f480bf00cf019c77e40bf8fb2220c3eb9131225a039c0028f0d006a01740f880030a9a3a1c7a483fb001e3d44037808b121e2efc8e28bc705923d6485a82eb1e9606dc04382b51cb2004c0e9812481270014786806f1ea619cc0498ec5006a479a049c0151dfa3d4c33980ef1eaa02bc001808b177e3d640f8800f1ea2155c04980db1d0e0bac1828f491e963124448839310c23d3c390845309b22dea057c005097e130488f8f4f013735ac0ca4093801e000c5ac81f11d0e42d2041c4af0cbd003e00280931dfa020c023800f1e9e14a426c8212801f116c2a8800f1e5202bc7aa81df000a3c3408280931dfa01bc50687fb034606942ff85090a4a3d4c2ba8f30810702bc7aa80931dfa13ac04180e501363d4a057c0051e1a024c77e80af0a523d3c2d280430a4a3d4c2608511001e3ca4082806f141a200c40088670fba11dca6a8ec5017e0a443508f56817f00140498efd015e14a47a78f0d001e3ca408285110a4a3d4c0378a0d008613042d2880310ce07cc23b40afa8ee3d3c79880051e1a003c794810500de28343ff81d30aea3d4c06f81ef0251003e00788051ea9003e05f8f5301263bf40028f0d00de19b479881d908b603bc100881f21d22f6c78e81e7001e3d3c29492ae801f03bc336806f03b2080440f87ff1036024427580051e1a000c391800b001e04d40e180ae81cb3b140758082817f024c8ac8efc812700147868003012600ec79880e1017e00547aa80e51e52185c0f58fb321a23d3c2d280f51e3a05d433591c281eb185c1018b9907da35e469240e59e6202fc7aa80051e1a005408281d3025207bc06f87ff0e4604b47a7881d1f6642e44a840df903e062205fc4eb017e0014786803b00de000c07081d90cde2de400a851109ba527a05fcec501be020a04dc5251b4a136c26e8ec501d2026c7a540839ea200147868ec5006a01bc0418f53099e19b429f80690fc221a4a888562813b001478681e7090e3cc2041cec5000615240418581000a3c3401a806f0a2214942908efd1e9e132410240839d8a4ac42b9852103563d3a033c01500ce3b1427181b080cf0014786803b00de081438888b0802b02fc04e82a3013a3d2c05f8ec5002a019c02c806f0d5e020c45882c9059a140a04ec0bf1d8a019c7a9809d09a20a2c7ab409d817e3b1400a80051e1a02740828f291ea600ec03782050a22145c7a8845504c23d5407a8f30817f019c0028f0d013a040c78e81051e5204047a982911eae01bc07281e700fe4f340b4946702ba27ea033c0bf1eae019c00a8f5309b2039626681b0817f019c7a380051e1a3d4c072803b00de0a5c7a582d309e63cc43f5867316e61f3405f831e80cf019c762806f1199019e0888ec5000a3c3404e81031e3a041479481e71ea6039401d809300de000c38d8d3100ce1f648788e9f026b15447a8409d802a3d4c0028f0d007601bc0ad809d044204d47624221802a056c04e82dc842711548d3900682b73d4c07280051e1a00ec0378f510a2e025c3f387ff024e005403780051e1a00ec7a98f510a2e056c762804d0b42024c22984d9127e12620adc4cf040901f62b081b0802b3d4c7a784c11ea63d3c03780051e1a2c8c3f387ff01ca1694506801500f904d628f820482233b147a3806f26e63d2a07ac67101e9027625f8455000a1f0c6f6809d0c1a084c6df8ec5009a04d424e8f530dda13347ab409d897e1f0c2db8ded08aa02440028f0d00de000c7aa809d1e52088411985110a42149c294804d1ea63bf4040803b01ca36fc04b849d0fce0934874815b0221027625f84550f86000c04e90070c2209cc4e28f5284e7157425f8005010636fc0268498813b12fc3e185b71bda115404880050a22148429385291dfa09cc78e8083022636fc026809c84e70014786806f03c64eec40390f123423cc2119cec5042612fc1108521010508866f684550f86000c8038e0b23b6293c24c84971ea60164a3f815308e1084e25f87c30006133c7a98fb30a42185c70592728407543c5cc41c1800a3c34a0f880721e2) (q (ReplayFast.packedGroup 6 0xae25f802700163d4c33881d9000a3c3426c802b1d89009e01d8f4f001e3d440028f0d0b4a002c0318f29010e02242a181d9004e024c762805100ce01ec2ff8b99266e026c2638f570cde01bc14b8f4b01da251c4fc409b801619bc0378c0113462fbc9f19215126202cc5fb4087801e3d44044803b1e9e002c2a181d9004e024c07c407b801e3d44044803b1e9e002c2a181d9004e024c76284dd000a3c340078f51001600ec7a780631e5202242a181d9004e024c762845100060144033860f11421f9427c854b1951019e0f38639001e383470785b71caa152c58f84bb08ba398c9c582b280c704143018723233a510a013c03b1e9e002c31c800f1ea20014786800305d601ec2db80631d8a13742a58b1f0976009c22e80db00a2446c97a85a503ce3ca4311860317da3172031c2eb0016019c03184bf000a3c34001854b09b63d5c5ed895b1e3a021c06d40638076018c04d4087801e3d440f39455013901ee058803b00f63b14043809b9d8a3d3c00580051e1a01bc0cd866f0b4a13244d38b891345021e0028f0d00763d3c021800b00de12fc03487dd108a19bc2fb407b89ba01ec78e80871e960bac0028f0d01360414794808d03ce248a04dc07b1e3a021c7a582891e8e02ec058803b1e9e002c0ec800f1ea201bc04d8f4905f2082c7ac87c718a220843358200813701ec78e80871e960bac047809b1eb20bfc7a681ed1245026e0078f510016150c08e8c5103ce19ac1258f28810f000c17882ed05e63d347a48f59011e220203dc0bb05d6003c7a8803b1e9e11440028f0d0086002c0ec808900de040ca0f8af300ce3b140e08efd010e01ec7a54087840e0a247a3820b1e920b64160407b8016003c7a882f105da0bcc7a68f491eb219bc08a40679fde1f740df403b80f63c740028f0d00ce507c874881f00de021c058872b0cd600ec25f800f1ea2070477e852b0af5021e005807b1e3a019c0028f0d0206003c7a8854303b202240378e6b236603840738f4b1dfa3b1414b840c80f701ec76280871e5202340f3805d001e3d44005854303b2022403780030cde152c0e18522810f3b140028f0d001e3d445d1800a80f7003c7a8800b0a860014786866f00ce01ec14e8f2880f70cf4026803b097e3834707808d0226152c229949d1f723fc401788530b8a0cbc8b586ce80cf16dca4e403b80ce14ac0028f0d00160764337802b1d8a0cf42a5843c805700d4158400b801e3d440028f0d1eaa002c29e85451ea63d6401d802b1d8a00d45f487d721aa01ec7a784d51ad6114c78e816d283d01ee7aa800f1ea2002c29e8f530a8a3d6401d80051e1a00ac762803517d21f7441087d91072030429d80030b4a1144237851909da3bf437f808b1e5207ac0a880da80573d540078f51001614f47a985451eb200ec0028f0d09ba01ec7a785a500a207bc2e48b57163e25643fb802b22363d5c5fb815d02e101460028f0d0b4a003c7a8806f1e3a0654081911f02223bf201dc005000612fc2318ec500f63d3c2638f5712b247342e48021032a0202005cf5500763d6400584631d8a01447a98015015e3bf2028c03b1eb2002c2318ec5097e3d5400280511e9e01ee04d833c80a300ec7ac800b08c63b1425f80871eaa003c7a884c71eae03d44ac8efd0b6e17240e08f1c801700ec7ac80871e9a075c7aa800f1ea202240028f0d0006002c762803501ce2fa409687d90fba0bc417b90f110423d2c75880bf00f607ac77e86731e520b647a9855f121e3d3a005c03b1eb2021c7a68f55001e3d440028f0d0006037c005805105e20bdc7a58eb1051207ac0f78f471e52065408280e5052e0cf47ab8f4f0d4a1144391847310ce200a072c0051e1a3d5401d8f590006021c7a680df0016014417b8eb103d63ca408281d71ea600542ba8efd02523d3a005cf55001e3d440028f0d001603947a980151dfa04a47a785a50a260492072c05f1e3a17240028f0d288a137458f8f4f2236169449a40df9eaa156c0028f0d00de383470780ef01c203b47a98efd1e96022c08e829703de3d5c1448195081a0e6c7a386b9223e3d3c80b86a504b216944df405180763d640438f4d03ae003c7a88089233243c444b881b017e3bf484f887900de27e408b8af90cd63d2c7a98c51052e138c7ab80511e9d02fe0eb80051e1a01bc00a891d022e07fc1648f4b086230da01dc0871e9a075c7aa800f1ea202240028f0d05fe02fc7a7810f1dfa00ec070801501be0394096c05d02b5037e0028f0d021e3bf407080bf1e9e021c7a682ff03ae3d540078f51011212fc06f8ec500ba427c4858d6b1e39037e25f810f1dfa005400280bf1e9e3d54001804d01be0202087c0bf1e9e3d540018e0d1c1e04d425f810f1d8a02bc7a9854d121e14ac096410f8006133c0878f52826b021c7a682ff03ae003c7a88089000a3c3409a8ec500ba00d4073815ba0d62fa209ac0bf1e9e3d540028128825b0fe433b857c825313646b5896a817f021c7a682ff03ae003c7a88089000a3c3403784650b4a024c76280bf0016044477e80f5024a144c7a9933709ba24d2092c00f1ea211440028f0d008601bc237887b1002049a07ac4650982131c7a980f51ead044628c8b50817f003c7a88089010e3d340eb82ff01263b1423280051e1a02fc26084c71ea63d5c07a8efd01c21464a6d919881eb) (ReplayFast.packedGroup 6 0xfe42c7875d2116034c07c801f0042013c1748b4505ce4b8c34c901309660e84196842081f3051c07c83f921164a9207cc0d300aa03e486b81470d2e3a6a0a3c05501f21dfc099c75d1aa903e606981330b1e03e2099c3f92116026c02a858f219a114c2ab93b1093604643cc8795081e4edc170830b23de07c44b64119934a435a069c3f92116026c02a877f0b1e1d740b2933b00ae07140698459093600bc10f8c1a81a71e5480280d281f31e6c2d640d383ea44f405540bd843e30e204dcee1017a02941fc858f047e026c24a8b9d01a636642d9804f0161034e052863300ce503204dc3f9047e422c02a80bd21ae1a442c7809b046a051a052c1c1014a123c241848901a61e643ca8811240e4bc405583852099034e05281c100aa0fe42c790d701361ab484580f8814b030402a877f0b1e1d7431a80a502c220a406983b3073a1e648228da8814b18d40e0877f014a1e643c58119014e2ab208cc4d71075029631a83b100aa1dfc3ae81c108b2435c6df858f08120fe409b81310182070c84b8217043e087408c82e11872508c18281bd02ce326202ac753014a49241a4834b069a0294623863328120154017845b27190296052834b069a04cc045802f08fe1d3c1d58c4682670d242c781df0cb204cc87341df86960d340ef8c4706960d241fc864683bf163c5c7863320f20222052c34b06920fe44b0405587f2163c05283a700aa2d120e6c1bb0f75071688f83b70101070e69d802e838334d43d08d44837f128c0d84169930605a20dbd253281a06bc52f41a79ac2358c3d541a3967e155c69086ef115d05a675e81871e3503be4a5857910ad03061df80c0803b03bca478acd003904fe3868b30803b00749d340ef8b1e372c6da85cc803b0074010939902d1030609b80c1027e03bc4c285df038504fe07787b720c204dc54e40ef8f6e41843c7813f0346069c0db81bf1f9a1bec0d88c570dee32342358687066e1d84077870f19061c34522885d186506fe0d381c10f6e3f3437d86f7036206fc2e885d718ca3ed43fa41b7834e1edc7e69061206a2c5458486fb0ba206c20d3c1b70f6e3f343c7874720c2069c0e1ce270361069e70992f30cbe0adca1384bf034e15ec0e184c909823b620e1cf91099e3b4a0e0c1b70f6e1e3c3a38da30f6e3f3437d9061126214020dbc1b70f6e3f3437d86f7183206fe3db9061191a175c4988cb0836f1a6c3db8fcd0f1e1d0c37d92c1129a38620d3c297120216b20d1c7b720c242cc7e689310df632d464881958bae06c209fc11f0f6e4184859878f0e8e3f3437d8931018214049b585b081830fcc3db8fcd20c240d406082bd0e6d04d609f81350346065468e883d196d06562ee8135027e06c49bb8c47128a2a8c87a413f834e174c63a8707034e174c0ca813f18d5069e0ca813f192506561fe813503463b9c22541359f3e068c09c8135034e32bc12c8194834f17bc2ec8c0104b232da0cac36d0e0e065209ac1a31b1a4cdc31a8ba7091e27341fc932b0b2a164c4db8134834b30642f7819483472f741118555034a04d411281b30f02331c4688851132653cc08f835f0345069649e87071a5a178464941a3826e043a0cacc85183106261548b7c82eb04dc553417180b2101a0b6ca6d16f9058e3bc8f2314a20ec437b82690f321e3a0adc137078905460ae8782826b23b40a9412d9b7e1e8440841298c6220da092c247267603e44f140bf8f6a02fa08bc1d7022d04561d9862481a70ecc06940f58eba03d201fc4c9007d044ea7b876882230ebc1cb410f80de2aca082c45b0aa2497c460404b809609da07cc489083903d63ca824481830f0406040ef8b1218142d340e7a75e36fa072c1532819038601b8f89135d037e2c7873081831edc22340bf8f6e0eea05dc6f9156102c692c87ba815f0d5c4c240a9a91a4b8204ec76b227d026e3ad886481271eac3a083dc8113108c27f408792ca0b92042d47107e901ee88f882a80df0d1c9128067835e0f6a031caaf244a06bc340405387e218dc05381cb077a0cac32490c280a318dc1fc80a7039a306a021c02d0042093a01dc8d5156500ae0748e59006e2422013c405227d005626b936a801f3a64779400b968e3cda002c0cb060e168a001cf31001607640138f530ce201bc07780151dfa00ec7a7800300861444100881f21d2014c054802b011618e40078f51000a3c342298085093618d45d2838d00a23c74a0f85b702364daa028cb9902264cb461289b711e1010e013800b1ea619c431c80430cf6254a021c00b004e3d4c33880ef001e3d442a181d9011201bc4fc8027002a3bf401d8f4f00a600ac045800b0c7200140018e0d1c1e0bac0218f1d00a23d6417980631e950146229892d087e156497f877b0d9a036c68985c508be1d5ca8481631dda4cb410a83528087009c0058f530ce203bc0ec806f00a23d2c0318f5924ce0014786803b1e9e00ac021406385d6009c00a8efd00763d3c02980031c1a383c17f82f91e9a3d247f382d90a5e10ec1994051800a3c3401d8f4f0056002c0138f530ce203bc0078f510a86076404481c51eb2159c44690e90087507c2db84f48077009c0058f530ce2003c7a8854303b201bc28984c101de158c560888e8057002c0138f530ce203bc0078f510a86001478684bf00563d3c02184510a26158c44688792879))) (q (ReplayFast.packedGroup 6 0x39b43868707155e08a413d83a90526388c68a82fd231a20b487888a31a8e0b64601421399861c5466542058eb633043838cce84071d740d987271d5622ac0d98e3b0e021d6c66181b31cda195c2f683af13e908063ad895683ff16dc3ae803d01e907d66ff82871cd9077e7508d1503be06c20f9c3990165009e3ad875917962ccc0138ccc83bf24b42628e8c839b1e9c84594e8838b107c72d40e381c60b4c18d413f86ae04fa037c13700dd065e2f481968387056c73641c1a42e14cc008416d88b223da09dcc451352424409d413f827e2bda0a0c151028105660b68aa682671bdc45e411783ae0bc408b88210265054609a8151009605746638a6502b205746638fc882b3054412f815100960574663815902ba331c3888c4c832f17bc632415182a21d940ae8cc719a607040ae8cc7038612ac0cb898a83870574663878109562caa0cbc3af032d0706581815d02a21d946638781165612ac57141718eba3f8c0b885330b61021e0438af28377021c96b41af810e4d120c8c0870795062604391fe82c3021c5a94153810e441a0a3c0871cd5051604387be8287021c3fc4133810e13ba098c087213d04ae043892e824b021c83b41198af6125c23883611ee10416136815681ff177c2f88c7e81f303e416882d31c5103e66f382cd1bd503d600c8d6081e71e7c3d384491251039636386fc81bf19441b18a12817b0c0c7cc8894815715343d740a993c2323a028c11f00a1029667080a727d100263a1874b0e062e340d986d71c02002204dc1230f8902260918c64810f021c47f870b12bd021e043895f035e2552043c9430e12257a027c75d16a900be0c48aa68017163c9ab804f07f2015431a8853010e163c22b80ab0112012c017815b016627ec2138b471d8e061c005402f8b1e368c229804b009e421c043858f1b4602940a2813107f2115c02a875d005e026c521821f025622dc054409b814a18d402a809b235e10541ea409b8b96015404d80d71fe1026e2c783f9010e115c0989087005e02f41b8865b014e0c9c04d40bd809e015402580bd07d63fc205ec77b0e4e163c1fc808708ae04c40259087005e368c02a863510a602ac04485b701be3eec72780bd1fe1037e393858f07f2021c22b81310096421c01786351cee368c02a88530156029404485b71fbe3f2c18a80bd997e14ec56693eb046e054c19582391c0211c41418f2f1dba3c9c7c68f5b180e22ca027c58f1b4604c41fc808708ae214c31a804b017a39dc20c80df07c2013c48f841b21264ff49eb40df8b1e114c6d140bd956e114c02740ab810203cc0e540a590a60154025858f20461e543a190050156417448f94150b9a103c5df918681130154025858f0eba030404487970f321d3c2138443020a02aa044d33b10a618d46df804b0b1e1ddc229813110260fe4043845700aa1d7405294ef0386013c521821f183602a4a3f8124810f163c3ae808d233e050c09881bd010e1ddc99d8aad08a600bc52180bc810f467c0a281bd0262050c046885300aa012c2c7875d0112037c3bd8695010e3fa40fa8cf501ea0d4c10a80bc810f0fe4025919f037a022404681430262037c34a80870166039407c8797168e397207cc08d233e050c09886950ef605140de804b0b1e1d7467a80f506a6085417140f5811a050c258932c81cb451421383d719e9021e04381ba81bf02248cf81bd0286214c02593c7011a01541fc82c90e4e037c07a80e501f23fa46e080171f0a3c947808f631e763dd446d8f7d00be0754179851481f3037c072805501f206c2072cd730112467c0de81310c6a015402583f91d5215ec0729053218633844b281cc81f3015404680df01ea02241e640f59ffa1bf2072c0fd0321037e8cf814300aa037c6f684531f7232fc24d40dfa33e04c4046825f090626dc0724089a33e06f4429804b07f2056c92080891ae61ee45568d228113214c025815b233e06f419583f905ca214c025815b233e06f402a832b028a04c404683f924b2026c6bb828d0962037c0d682b90112467c429804b02b606f492c808d026212b46bb4089826218d42c780db01fe02242bd40df80aa012c1a982c701aa03d482840a587f2338402a8d991075026e8d282e88017109c005405580aa4cea011c0250046070a02acb8f0912311a027c02f265a5332025c04f00962e3c99d847b00aa1e547e180ab095608c406f895b07dd015602580550136013c99d877f0b1e1d7425585e48097013c04d80550efe163c3ae80f9009602946aa82de814b1e642cd404b81f2013c04d80a500aa1dfc2c7875d00960a3c0a3804b009e029404d80f9051e046431a877f00aa013c42983f9026e34ec0998674828f179408cc0170231012e027809b0b1e18d4969875d0efe0154429804b1fc603e42f290d712f25182025c797009607d208cce6f051a1c0a07cc04f047a01540a381610046046402a81470eba1dfc07c83f919c205841358165074218cc1f38439014a42443dd4161828e0fe402a88531ff204dc69d41478f36163c25884b30b5a214c1fc814712b6006c846825b0e05051e2c7804f0f364b4c04d849b276e1e540a391ef0b1e013c3cd92d30e9601543bf859d04620e920a3c58f0f3219644b683050616430a027c853009e2e3c07cc09b188d013e31a858f009e16ba069c2950731013e04d80550efe) (q (ReplayFast.packedGroup 6 0x1f3414f80051ca639fc21982f10e821e9c8f9841301c638ec1648d4706121fc407b80ab07bd01a63ad875909b61bf2027c1d70866061c358404581a6341c0228cee8027057c00940438b6e0062009c0130366013a009c165097e046411280050f4a1e9c3cf87590eba1d7c26d94df1a2a394c01c8043054e50dc3eb87d921aa43c40098651021604346ca8db302fe20bc05789fa80270ef486a90bf00260014729818b1b2a09d47118ddb114a0dbc0748173234639fc0ea82ef00ba01a40ed8db3037a39246a388c91c7501a62db85bf28f63a9c74b88df1b063aaa009c0051ca6062c6ca82751c46376c452836f01d205cc8d18e7f05de1cf439c86bb0dae1f0400988a7077a16fc46f8ea68087059426d8d15000a394c07494df007212fc08c875b0ebe061400c80690b6e1f5c85f8181008609d44908e230d760bbc3e0801308f106060b284bf09b63454a6f8039000a394c074818500d21f7442287d9107243c400c85b70b4a152c1648181124251ec2278e9708de35f42888d4701ee160433581350bf9060600284db29be345472980e9094a11e43d38005211a04046bb416582320a3c0d8816501d634520b2c16502cf131c0d8416582320a3c0d880eb1a0d046608c8e5f02bf016408ec75b0eba13544864119823200143d2875b0f4e1d7c7208cff1ce20bcc01c811d054639b410884cb28da0b2490b8533039d047667f84db0355046600280e5079e0a8a072c75b0eb2136c07240fd89a606c2075c4d309923a32069c039006e37da051c4cb09863432036c4f7196500163ac80050eb6494a002c0050269013e3ad875924a5009e3938e70800b0014013875b0f4e1d74198804f00da09ec13f8cff1cda256c259925501a612c425581b12932132c0518e5e81a7034c25581b080db009c259800500da421c53d406d804e12ac0d8804f000a033c0368173077a08547548e6501d6034a036c02709565344036404f800a0cc4013875905260a5c2558e6d0966256c53d80fd282a013c88f93f281fb256c0d8875b0eba08540398ea9121a39942618e5e818b1e943d3879f030205ec0d3908f1b09024e00c8d52800b00143ad87410f4e1d6404980c5052a046407e86e51ab20712075c28b0d7633fc0018def01d643cc3eb86c7217e448c7384119804e031437981b1052e0a5473284cf19fd031601384ab0126009c062800522d21d643ad81190cae331208cc75b0eb21d7423440d39cda39942688cfe818b0da4a74873d0e7203f408e93ab0665024e0498005018a07c40f687390e7e1732062c3250859024e0498005004e0a541438293125212c425581cd09664034a688ea902be06c43ad875d089a231c0c94093804e00140628e5b05921e943a087a70e761e7c3ac80b3168e0f7c04982d91a6e059c0d680d302ca33fc255875b0eb21d7408c804f0a220c720b2c73d0e7209f414b833e81a7059406941ad8eb61d643708bca82cf1d643ae8bab080a31f20b2c4ab004d034e3ad875d036211ac72f84970f4e1d049eb8325000a37d40d69005120903160598759168500160028167004e1ce43a0873f04d607e41e84005804e1cf439c8741018a034406c83050606034c00240c58e82009c1358c2b09561e943ad879f0eba01b42c6867d0d0603f42bf80a1122101b63ac804e804f01b40138759052a01e639381f480db1d643ad8027051601e40e6829704fe0a5437e81651bbe1d643ad86fd0b6e1d040369393017901b63ae84bf0db21d6c32b8def000633fc0a08037041223444288019166a03140369025045d059639c8741060a07ca05ec75d167101e601387590eb61bf43d287a70eba1d7c194832b017a01e40b28c4f1bbd05963ad875d12dd01e63ac875b004e0ca414b827f052a0a2c37e8999210e129c03c40bd86561d6c3ac8cc4804f1d6c3ac82030ea2080c01380658eb21c9c0b2402780ca1d641018cd104020c5c3ad87390e821e9c39f801712e2070c05e827b050e24a42538fc5004e40340af85cd27a619748f78acb1c221af474140278eb233443ad89710ed61d7c01d8a63004e1af46f1821784523322013ce030452009a05ec75919a21d043d382171cf6396c5a380bd00061af473885591f89085e3ac80d71f8a07d67008e708387070c192832d00ca080439c87410e7e07d406d81670d5254248f78fc1074107d63ad8759094e005a0e1c75b0eb2080c6624065840608043ad87590e7e019400b8971038607d432c821d0d3a085a10ec32d064a19e210bc75f0eb61d6401d80170e721d043d38a63042e0c14180830325b20e6444f82871c063a0c1148ada842f1e943cf857083eb080c3ac815b094e3f1444f8e7083871d641018cd10eb601944b8876b002e0c5c3a087a729a24dfc4ef84a71cf634c41ee889f159644fc5eb40658b6e1e943d3879f1cda07d413d8e23041201940b983af29a239ec00c8e7f054e07740c58d9480cb080c3ac8065094e070a032ce6d052609ec0fa820300c9070e7e281659c023aaa032c75913f634540d8806503860dbc01b8e230b6e1e9439c87410f4e1e7c10b8e7f074247840b2882d21e2087410fc019054d08763ad87590eba1d7c36a850f1d1a351c04b851106c1085e3ac81c3070a36540bd8dda842b1e943d384e0840b17a40d842038eb61d7c0d987271d56080c16b83011bfe0814109865706de) (ReplayFast.packedGroup 6 0x147298dff059638ea01fc027050600ac002802100261e9c01f843107523e64170804f1ca637fc71d803705da082c6138847104e08b43258064807f009c141802b000a0084009875b0eb200fc7cc8383075e0e2402c81b31dbe01e40348bd7011f37cc2198db880f30014038cd8102f6370a034c75b0eb21a8c6644059800a00442fc805d1ca637fc73f8d95006e0bc40f081611d561ef40ef8e97097e14f40c4403f804e0a0c0158005002200842fc80130f4e0b840278e531bfe38ec01f84bf03be37b47558ea51d2d00fe0138283000a004c3d3802b05c2013c01f8020809f1d640d98a62807f00147298dff00b21c9c75540278056001401080130eb61d6415286fd097e39046f78059004d00ae009827504f239b40d9875900f10086010827519fd0086009804f1a2a06cc3ac875b000a33ec0088d0d1992259c3af803b01e21e9c1528cef00564d8c11482e905c253847cc8d0907060e2429e8d0319c60bc40f08124802700840098011007e1b2c3698ea11d5601a46ff82751cd901a6179875b0eba016425f84c51d1a125c74885111b8a351a02cc03705e60b54a36403f8026031a010c013000a1b2c72940138042001400982751c810086002801319f6004472684d10d7637ac62c87df04d6217c02c401380261aec008826b004212fc01f82f300d209d402c80050bf222143f08d690da6380a034c03f05e61b4c738403f8d76004c0088021097e1d64132826b0ebe043c00285f90db21d6c01f804500ae0a940348899110a211c3f0831f2a5e2fc416480350381015e25f80050bf21d6402b80598dce195c37140579132221442387e106463394218817302b501166fd82751cc900fe01b943728da1f7c1148b0c80431d6c3ae81b101461344744890d0da6125c74880591d4614446a080211bf5004e008875b0eba004c0d880a31a0e125c748890d0da6144466d80591a3233bc010c2f31b89004e00887a50f3e1d643ae84ab0d063252008c013002200fc010802b0eb61d640224021802200fc00980050eb61d640108deb1c8e1a94022c1b31991008600886d90026001414f8021097e004c01f804501d2004403587df10be015c034c6bb097e026202bc021097e004c01f804500221d6c3ac81b300ae0bcc138946c80af00440d987590db200844ad8013000a1d7439f805706123e645d7809508da1f6a02bc7590eb6332400287a70ebe0b849b1914f1c0500fe26a802180221b64009800503620a7c01f84c700ae14ac010405789a6341a01fc0110db2004c002829f0a9615fc07b8021800a1e9c1748759036616140108a62805733bc3528d068043001407c8d331a4e0b2c6974011804200443ad856d188d00860108057002212fc01f8013000a136c26a8e531bfe0114074806b0fae1f6486a90bf21e2539471180711c7600ac8a780691d561c1474b4071861e37fc0028e5300e203dc2798d4680e3023c8e28d1308823a9c6ca81691d5a36ca034c00509b6394c95891590a22463c6a3402180ae004425f803f002600143d287a70f3e1aec26d84d529be394c02280e900d61f643ee8839104201a4a3d84bd1d2e00842278071054e169423785110a32351c07b8de91fa23a1c17040719d2e1e943ae875f0e7e4a5c0b98d0b1a8e06f46ed8db30c4216ac0e98ea7220207c46784069802212fc00984d5008a015c26d80051ca603a403587d9104a1f5c86a91310d7600fc2db87a50f4e1e7c00c82a71bfe001472983fb07060a9414f8f99107e1fbc71d82071b2a0b2c176918102fe076c5e6822a80af345426d8011807e004c00287a50eb61e7c3ac80690dfa1aec0088cfb19de015c683854b0d8e1b2c68c8cf329ca027c161882d19b61f9404580f71b4a15fc684851100e233dc18591c50cf9015e677800519f61e943ad87a70eba125c295851101420ba466d80ab231e15bc2bb87e7270244dc06d94e5061e33ca008c0130362152c00884c91bee475c08e85b700ae024a008c75b0eb201a400286fd0d761b2c2a580af23ae047474885b700ae00640088d5c815f06c43ad875900d21bf435d86cb0992034c70a94e5217e1f5c057406980d23452063cd15009f0a0c67f403f80261d6c3ae854b009e136c0d8803f19de13246fb91d708a6231c2db8092807f00fc009804f0eb6136c0d886cb0d8e152c35d875d018e15fc24b80f701a2034e0028cfb0992391a063c1b1007e1aec002875b0eba031c67d8e571c1213248918e47217e14ac22988c70fae34cc4998d5c818f144401f81b10d761e943ad875d018e14dc2db84b10032004446380d181a2132467982c319b500466ab82c30021034670a82c31a79031e002801306ca06c46d28e91008a031c70a84c919e5031e35d87410eba1d7c030820929ba20b485f88390fae02bc6838d031a1211440a28101018e17a42ee84750032195c66f92bb0a1d031e3ac875d18f216942f585d119be27ec12a818b19c502be3ac875d299617d42f58c78813f1e9c2c1857b013e02ae0d8875d032e288a027c0051a2a394c6ff8e7f006e013c6ed40698a961e943d3879f036203ac8eb811d0b6e015c10f403f807e004c0348d151f7203ac39380051a2a394c6ff8e7f1d4e3aac074803705e207942a38188807f1e943d3854d007e031c06780d120ca187a01fc00500d234540098dff1f723a346ed803f0fbe)))) (q (q (ReplayFast.packedGroup 6 0x1d6439f8035007200f42e680dc806f1d741b540138062004c08f8031007e00ec01b403f89ba001a01dc75d0b4a3a7201cc0070f4a1d6c3d3879f0eba1d7c4da833b09be0a9a01bc75d1bae319401b803f1acd00de26c800680631e943cf867c804f00c4013800700fe1d643ae8094806b01fc00340278062001c01a8e6d006e009c732403781f621fa01ac0310362001c0198e5f09861fcc7324033800e1d6c3ae92b4806345a400384dd01ca001c0188e5f009a0472018c1671cd9009e003843f09be397c010c4c10361004e3ac875d008648d2008c5d10031001e0028011007617e402e802703620084009875b0eb21d7c087800705360a8c11286d90de639940018dc705de06440188173232e00cc3eb8be5217e0112018c75f0eb2001477a8e6500ba0bbc6e381911cd2043c01880570866396c0f880c513f60d5c4c840318eb21d745eb8ba90bda267a003c7590ebe043c0028011007617e4013802100261d6c3d3879f0eba00c4177803708620ea41de844906460cd41fd8847066e44b489b8d6900d6001c01a803929ba0d743b8884f10aa0ddc8e38db91a9e373494b80df0c26541201bc0210022004c013803b00620bbc3ac875f021e1d7401b892906de0384027805900ae2f5c5d4899f02a2048c93840598f4a1d6c3d3873b0f3e1d743af8db9051e376c0ae8e8b1a9e4a5c06f82c9014a35fca828dcc80af0bbc02e875d032210cc02b839f101a31ea02bc7590f4a1e7c4fd81fb0d0632ea027c36f0eb2374c6fd88a5051e363c750838502ba39e42198bd6806f00840088013004e00ec01882ef000a17e402e8173075e465c3ef912d0f9a0c7c02c80571ba622ec0328037009d01966e982c905de076409885471d460b546fd830d059e38d202bc0210022004c013803b00620bbc00285f902e6465c3ef87cd063e1f84434805700ca14fc8dd4065875e00142fc82ef02e6465c3ef87cd063e016400285f905de05cc8cb87df0f9a0c7c191875b21763f22027c0050bf20bbc0b991970fbe1f34027831e80af0014008803b0bf20084009802700620bbc0b991970fbe1f3418f83af00ba064445d805700b31d6c2224057800a004401d85f90042004c013803105de05cc8cb87df0f9a0c7c02780378eb21d7c0878005002200ec2fc80210026009c01882ef02e6465c3ef87cd063e0c8c1d781b10eb600dc1128229053e4aac66540378eb21d7c087875b24520d5c66586db00ad00ce3ac875f021e0bbc8cb87df0f9a0c7c191875b000e00dc47d92291f9100c600285f91c3636f402c8065007200cc0188e151a5605cca7091971c2e1f84339853d1a01019603587d70fbe1f8486a87cd10d222ec90e8e111c3e01941d788df1c4a0bcc2a08c49243e07dc0c440658eb21d74494836f070a35ec0bd8d1711ba27ea02ccdbd036200143d3879f08620ef42248e85006201ac3ef87e10f9a21a4191921f243a030c7128e1f0ad22efc5b1866b09561802018c75b0eba1d7c0188035007200cc01b8d571c2a34ac6f18149037a037c81587ce809f1d643ad8270808b09c41ab8257028240e4107403b80760044686875b0f3e1d6448d8cff075e33ac3398cb10cae32ea01dc04519be00ec6838021002633cc17780610022343407880270eba1d7c94b804f1a22019468c854100b21444289851d1a12336c4ba82610a1e17fc67381010216530c7574065804e0044686801319e6018401082ef00761d740278d1119fe06c439c87410eb213a43ed80950de6172437a8b63074224a202cccff008a337c010801319e60bbc0088d0d01e2009c3ad875d289e1594164888d1122037c89b87cd19de0c8c4d7843106de24a2027c19119d5011601d8d070eb21d742d2801918f216dc09a403b8076534c3ad87591a2a06cc929403b8026009c0d8800509ae0a7a013c021002600143ad8759097e009c679803b1a0e011414f8cef0dfa1aec1618e9119b5011625f875b0eba009c01d8d0708a64b3201dc011004e130468640278022291c26784bf0eb61d7424b80110026386c01087a508a63a4496693611a8237ec35d82c2804300440028e4d19f617e401087dd10421e943cf8759004e00ec720804513f61a0c05e4045800a062c6c08ee91b8500ee0028d5d0022393467d85f90076011400880051c9a1e7c48d8759197600143398dc2808b0114008875b0f3e1d643ae891b0cae00642db806c808b00141d78e408077009c3ac89fb000a357401a80210fb2220c01d8d810206049c01fc5d3003100ee0028d5d296a00ae02193cc804f00843ec90f1000a009c0c28d5c804f05cc002875b0eba1d7c94b80271a6600cc59180971c8e144424f402782e61d743af80050a1e042c0384021800a1d6c3ae875f038e391c2678d6917e201ac8cb8deb1a6600d40b98d5d1c82037c94b80a7093d004e00980110eb61d643af802b007e3a8401d81b3008a085c0028011004217e4009875b0eb200ac01f8ea1002e12fc01380451ad21f7c3e682751c9a1e9c02782e11f320e0c73c84131ba500fe1418e648057001401080130f4a1d043d3879f0056009c141803f059201647cc87f106de0ea41c183af07120f7c0328e531bfe39fc6ca82d303c2351c0de82a706fe053a032c0050eb61d640d98edf00e21d6c3ac875f19922f5c9b1808e80b30b24141875b0eb201640d98cc480b3) (q (ReplayFast.packedGroup 6 0xc2028c7b907e60aac7d4860909e236b40f4867f0ae614e2027c5ed048217a40d8800526fe3bda01fc0ed022d001627e80750f0200fc32b8051069229743cb80690d3618dc05380430f7604d43bf8dab000a258c0278e3c807f01d4028879700d206c452e803f032d01d652e8657009604d2028c06f0cae0544468917310a229743838051171501a652e8e3d14ba01bc32b815111a2029c1fc8781023e457c1128069009a02c405383f90c6e072c2b9867b06fa26f47eb40718c36004a036d1db002501ae1b7820d0dbd01a63cd8797168a42540e5403f8c5e00fa032c9fd192e175463d405194da0aa41128050800b00140b6405d800a099a02dc00508c1016600286d080af0014327404f800a1b12026c0051f59010e0028faa807f00147f9403d979a2df201cc557010500de05d80371bf2004a01bc633090a50242ff92c112c6016c0168688806b14dc2a59324805700149698406802f02cc01580170c961e040d885f50276263408f81bf22e100c600286548057192c015885320ce0692015c1b120ce065a00bc64b00ea2aaa009c031002603045de4013826e2a840098031002e00ac01a80370f46202201bc0310272214c31a81c91caa3682015cca10062005c4bd802b18b6173c641402b993600c40998017802e1c3c4ee802b0cd632b401e8337080a00e43e290270c6a047c6df8c82805700dc01a8b21007e18d465689dd00620cdc2028c9b0f6a00ac1379025023e4244641403f808600fc62d4043806e00d46568039163100fe01b8035164200c43da863113ba010c65640378e1e005e6568037002e293401f800b0072004c01a8b1a808f0cdc20287d0807f005c1aa8a4d07f234ec0188163002e00fc63f89dd08622c6412483370ee6215c42c885110e24094022c183086d00fe6568017149a0fe401b89dd007e011431a8047161e32043e2811f0e1a38e4618404783f618fc85d8b20808b32b401c8b010b9e2c3a01fc01706aa29341fc8d3b02c600c2019c5f10361005e5268037000a00c43da8631195a0d5400b803f1f561c1c019403f8816005a01bc031006e1ed401f81290e96350a01fc031006e1ed431889dd0d3600d46568a07066e00fc518804380560d6a01fca07080a00c43da8631048e09bc90389e3148100de4ee869b006a32b401f8a07149200dc19b84050f8a409c31a811f1b7e290201fc9dd0d3600c4656803d0072002c12380ff036100f601a8b208073101401c803d137600fc43788e5086e19bc90d403f880a214495c9025007e047c0908043086a0b544b98e3d13661c244ed404383fa21c443688591f422e444dc921a807f409409092b90082089447984050ede0cdc01890bb1066173c21b8641041e21c442c8b91010e162c9a7869f0d1a275ca3f89d8807b10143e2902f10e2216401dc179172100e6202894918ca27542ea835b0246213c428812f1f4221bc946921b086a10dc17e81d90a8e03b40d74037940e28c44b9809b1491005e64f8cad186a0fe401887b50c62100400b8b74806b00c465086f714a200c2019c3f916ee1004557403199564c4c033813c8057213c7d093f12435009e23581b0803303b40924017800a230a009c7071949004643588610286054c0308372800f03b40ec8124800b001c00284dd000a001c03f87a50f3e1d643ae8011095616e2008c005000e005c008807f00261d6c3ac80191d1e3aac7388b6b051a33243528e0280331d74002800700fe1d6470088ab0bda212a00bc00709be0012009c00709b200160028011000e1d6c39e87390eb2009c009802b002d004e00280070026282400887a50e7a1ce43d3879f054e00642db802b295d004e0028011000e1cf439c8027002600ae14086d6804f00ac002c0070062399407d80051c820044738802703621d6c3ac875d0066152c72f84c71cda0a441428def000600d4a5787c3096a48d435d8e61089e04d4a72854508ce20b428887e509f217fc0028e410f4a1e7c6e3867d037607443344035800a39046f78007098e39b41428003041205cc3ad87390e821e9c3ac875d0e7e16dc9c981ff1b0a17340ee8ef51cb607c474382e11c5a02cc1658a5908d628f2018c1b1098200cc72f4027800e1e943cf87590eba2d5443e85b702ee03d2009c03303621e943ad87590eba005c6f68e8d0a621432008c007004e0a340098011000e137400c85b70f3e004400387590eba246c06e402b8532001a009c027000e0a6400387a50f4e1d743af802b10561d64009802b13f600443ad875d006a00dc01c80311aa61a9463785d5015212ac3934031800e011c04587a50e721e7c3ac875d0ebe4a5ca3e803d005200c41d2867d055d00e600387a50f4e1e7c3ae82a7007a376c0be8d94806f001c3ae8d67007a37340be8d8a806b001c26c8010805700d4008c027000e1e943d3879f036200e40c7829900220a9c26380331acd00460d880130eb21d740088c7880271e943d38013006e047c01d81c9005600c201dc035006e06c42ee8018806f009c00387a50f4e1e7c01b81b10072063c2f4803b05320a9a01dc75b0eba23a201cc0070f4a1e9c3ae875f00f500de0138007006e06340c7923a806f004c00394bb004e00143d287a70f3e1d7401880f30532057401e82a68063009c00380050e721d04a5d8d2901e5004e0138031002600dc3ae80070e72) (ReplayFast.packedGroup 6 0x41209dc1a3001102fe05f80088273350c004403d815600f209ac60b0011045608a80088267519c00441318faa0022097c6eb001104b6055826c825302ac1dd4125815610a2090c38700110476055820c82333e940044117848e0022089c0ab134102e605580b8821f02ac47e410d94a20022085d4830011041e0559260820751640044101a8d2002207fd35d001103ee983800881f3485400440f7a1a6002207ad061001103ce221800881e3205c00440eb8f260022074cfcd0011039e3c5800881cb1e2400440e38f6a0022070c7870011037e3c2800881bb1de400440db8eee0022069c775001103460558bb2819f02ac5d440c7815610aa062c0ab084d030e0558332816f02ac4cf40a781562f42041c0ab179d01ee3c8800880ef02ac5e1407585b6325a039c0ab077101a61e18008805702ac004819d07f619ac213826d14d601e431e802b28161ccc4728a9111361ddc2e685870c0d014e0558ba9080a29aa025c08f152100fe00486eb0156002445c933900fe1bec3a284e9131251ec22980d9019a1ca41998d43197e127c0cd402780fe22a2009c0130106154c0ab40178012009c00b8f23007d005e0048017004e0e1c3758069009601e201fc0ab00d202dc05c8e66802f002400b8027070e1bac37d8069009604dc036805300ea260400987a30e8e1e3200bc00901563ce400b8073004e0e1c3758069009602dc0ab86671ed607440f581ef1e563c84083803f01720f1c0d4881510320bec3e6800304fa22ec7b0403f80123c8c01340178012009c79180ab0012009c1c386eb00d2012c05b826d1ed602e400b80791e55005e0558009004e01a405b826d1ed602e41e380171e221bac06b816f1e42040c02f81d70a7601cc1c3804b0352205401f82fb1ec209f40014017801202ac013807300ee0e1c3758069009602dc09b80c104da3dac05c807b029201d403c804f014e005a03dc0d9005201ec1a883e481833c8c00440a78aa6020a039c009004e0e1c37580690096002437d86eb25ea1e447e685a90e8e51ec3d0807080d3002401386fb0dd601fc45c8f231312035c8fa402780124bd400480c1016637b40138ecb03563dc4331936b0aae41843d08069014e002483087a1276614d44bd8496804f002405980c100e6030c8fe8f7f018a4dac7b881671efa1bdc01340c58012030c8fe8f7f018225ec48680271ee1030e00480c101b212ec331897b1ee21c9c7bf802780a2009c45540c1801202f409b80b301823b2c88f839120c21e843d189190169030600480bd016e06ac07e8f711efa198c9b5843f0aae48547bf8f7b1e7219bc20b40bda5ea0022025c0b70102012a05dc0950066319205bc0b71d96061c79c40b7801204dc79c817302fa060c7908f11021651f4002863502d651c4a4080cf02c5019e002864500cd02ce31a800526d63f3a058c3b1001102be37d800881371bdc004408981122a9a04cd3270af5025e04b809b01323b4a04bced9012e3e42055c0c1001102a62ed8c90812319bc7c140818102274c4f440818c860202046c63528e2406c2d740878bb6175463240818c7a272a037c6f10011019e3e1803480ab1db43d986390c8601b2025c2ad1ef500d6027806e805707c4043402383ce066200ec7c30821002e01a857a800b0024002812d078600146df87a101ce2a6c378801c800b008c02a933b106a163c31984090846509c002877710a6015401180c10096173448f908f019e035406480d70016309419980810cc64edc01582650de20a7a025c42300ce163c31984090eee214c02a80230aae4ec402586f10f161e640058c25134a00ac13293cf06221cb2033c77700aa1ed4a2c823b2081012e0468091009500768ae8dcb00461ddc002801c8047008c4bd82470eee00142c78067068a368a033c6f701cd008e4bd825f048e1ddc19c92070dd21a3c25887990f46039c87b90110d66090c0118f08800b02a447c80048097033c0334005800a097c054400580960012054c04b2581029e0538f7880d301a403840a79ef6180c79540a58db23ee4004877528b2029400480a701561b647dc8775015251644ad949d09aa2654221881300161b7438c879902e20fda055c58f293902a6977833c814f1b640048fb90eea516424584910af501be0378070814b12241d640a3823e0286027806f0b5d027e0c38906813713440d84099898606c204bc4cb036102562f581b08127133c0d8408f8bbe06c2045c5e30361021e2ff86648027187400940838c42004a03dc1b9002501e60da801280eb18ac009406f8c4e004a034c597002500f610c803c80c7018c28340678cce41c4332405780be021a01ec263043500c601e8aa6802f48240094005800a28aa004c1b7000b005c00480050c6a00c400580a70a6d00c601892c080a74e0c009405184263302027c591002500c600b81130009005e623806721e90026002803700123b846234009800a00dc87a4005800a019c0044005802e00144f685ed0061005e0048067009e005c2f481b126fe04d200bc0b3002e0024037800500a6109411281b3027d013e0048067006300146364009939e31dc00490f51d263b9c1024009a58e0d9c318800900ae013c0594009809e02cc1b3804f002e1ee4449804f06ce002405b905b0a72292c018400986ce013c00b80510f020a5413d82930012))) (q (q (ReplayFast.packedGroup 6 0x2e200ec005001b005c092808f0171001e00e80070c5a003200ec019000f00146448007003a007e26d86350006039c3a384d50b59007600380130006006e07380d30165004e00280390c6a004c2d6874d0eaa0172009c005293900360098003000a52746d3813a800f00640ba801916fa03142d083552712003400d8007003a067c0d08cbd0c8601547a08f8b11ca21440ac802f0082060c9f08724803b3cb4a1586430b7a16fc431901d1659001e31a8019000600140ce8007023e2a7c2da85af01f64fbc26b80d70969006e00c806d0142067408f80068033000ca0c400d800a0ab431c8355197a1db43d988e510a2028c017400b822e00a438681128007000c01b8117188d001e79f80308007005c003801b223e014400287a1007a02cc29b800307d2012441a9415003e5182003c0170166000c003800b000a0054046879901c600b43e1800d068200643228058803300f40718005006a02047cb80fd1db100363d08799007a038c01680050be605a441a85ad00b2013c04b802500e9002e00a80b30006001400b808d0f461e840718423001612448eb8537025a34e42f988d3037a0f84019812880171e84071801c800f00143d080e30015000e01e8005022e458c49c80028003000400a8715167900060008715026e2aba000c00d0002018400c80068003000419b800d201e11f403440198e1e0006000800d8e2a029a000c001066e1dac00c86bf04a600345c8806b2032227495c9025044e01c48a180730b82078c08493bb00ae201c2c58883024d01ce0bc902480e3000400c806b20324b0a035c76b0e3e1c7400086bf001a2e44202833710e2239c21b84352436076418c82d506b2213c3e585c1021205f40a3400d880a003200cc405066e403c006c85710b2214443892c480031c5405383370e3e1dac202800700be000400680ad06f2515c42c822d10e2209ca5c8434800f1c540358c9301b6101419b871d0e3e1dac003900f17221afc0a580710c72006443788c50b0e173200cc437003210d2035c3370e2a1c7438f876b00d501c685d8019228501ae00b840513ea257400387728033075400c40078fa6216447588710f6610dc003843480d31a1c19b84050ed60dd442d88870d8501962f38088800704d4001405ba8e6000a028c281000500fe14c8002807b0394001403981c2000a016c0df0005009e14a800280470a3c0014021851a000a00bc069000500560588002801f000c34d80b11a7d00263d08ef88007000c00a800f024204bc0048d390b42021c2f38c888007003c060812f00fe47d40018017001e04844be80c901aa030405780bd00fe008c394902b0185005600780af00f61d1c07487a1025e000c00b80bd002a315c7dc85ac802b003c057807b0e9203a43d180c1024204bc0018017001204dc00a8c650042009c7c0854d020a09740878f6c804f033c63d8b09152a531463640218c7e31ea00ac00f015e01ec3a380e90f42000c00b8009006e16b42048994801f000c00b80bd1f72003c07a87a10006005c07c80bd0a9637b404c401381c619f2007c003002e02f4a574003802a000c07c800f002632f403b84051651004e001812f000a004c0458c7a8027000c09780050026022c0674013800604bc00a800f000a10140458b08801f000c0978015001202f40078013025a2494331805100423dda009c00f000604bc00480bd0026198c393805100423e1a009c00f000603e42ae80090aae3cfc658400f800604bc007807d000a03d43d080150aba02f4634812d1bda198c298808b1859003e00180f90e0e32e2001c015005a02bc2ae80270072048403d8747000603a43d187a1197a2ca409b8aa713ca0cdc644814d1d7e02140778f1f002601e45be4003802a00b4057855d007200fc02d80e90f4602f40078f3f025a249401e80030d7a024479e403d818a00f441f405b802a15740168027292a048408280391e6e31a478f817d13c900fe0168121002a157401380bd007e32d201cc03907f600b4057807b0e9203a43d180150aba009c09080bd00b60f747cc84d9132e0a8c93e807280b7041c05c85db025100e601680af00f61d1c07487a1024202f4a3d805b007201c202dc02d015e00542ae802701d21e8405e947b0a6201ec39387470b5a048400482ad07f601947b391ed010e03442028b14805b02f49b580150aba02f401084bb1ca204b433d802c802b02f406e80c101ee04c43cc806b002a008425d805b01b2035c0168349018d005608680bd002a01ae004810d000a01aca7180f7012602d2035c093022a002406080f70f4604342ae806b052e0a4408583a30715024e06080bd046a001409b809327ce51f40354093800a030405e8235001203dc3d0855d28de0444024911908b624342988c4680d700840498ec8805b15642ab8f731ece19b465e4009813601ec0048745027203ac1a74009817a002408b80b28013026c03d874502724b7400480bd0e4e0b14035802d01d6031403d874502663dbc7ae8f690e0a0f4c70390f480d702f404d813328f500fe05489f0805b04cc07480bf024a173c087402980d6047457f40258c76190c65e401f819a032c0168029004a007c25b8ff100de09943968b80804f009c01f40598c6a16b42ab87550b860162055c5570c6a001425e89971e89002647c800880d702ac03541058156) (ReplayFast.packedGroup 4 0x1c0918c7b0006001c0028123019e0024584803b000600140038123019e216443880448013000c00380050246033c2028b08800f001c0808aa7001200542f3800a8013000c0b9800d06de001408f8007020203cc55387a10f4601940c18179153200247ec802b1e31001e0028007000601940438a90800f00341b78005023e05cc0718631000e0d0c2f9400782e6001c01081030e8a03fc0718631290e1ad46234007800e040400180950095003600a8a6e8017000c0298a98800b001409b8062800f000c05d40058016001c00280150baa2c52005c005002a000c5844007800a001c00180150bce2c22003c101000a005459440058006001406785d50bce03440808076800b4094427885110aa21bc00280070baa179c65e8101192d001e001902510a221bc427885518f600165c884051281000e002800302a9001600a800d000a000c07880aa800b003400380c5000a00640b9808d00163cfc00988d28017003401b800a8033003400380c5004a007c79f40138c6a000c27384e326e2039a006c00300360034003866b003a03140028067055a004c79f400d807218d4003866b018a00142d6874d0eaa013c156800d032a0492006c05d1e7d001e0028007001a001c09480190006001405780e702321d1c02d8e13014a138c0b48025802e)) (q (ReplayFast.packedGroup 3 0xc638400b80160132008c00b00850016000800500de020a006c06f0009002e01e800480030014057800b012a001c00a801700c6264400089fc8017000c0118027007e02bc0038015002e1aec0678c6d1612270c3878a3b094231ec24b87a90e4e22ac04f8ed6801302bc00240078136001600b8007000a392a003c00513fa04dc4c28009000e00544c8811b047e0cdc20289f1109627d404e87b1062e43941288ef1122e3fb2004c005016d001e0028d38800327b405b8001023e1df471e824080031014812884f10a23e8442a886f251a486c5c88435086e00042a382f303c603b40088dd4800b04dc00a8003000a) (ReplayFast.packedGroup 2 0x48137000e00340008003002a005c0008005012a27aa002c00f0026018c0028001001648a458e83d9008e1c1ca2b81d90a8e0bcc076805f02562184390400b8016005c00080950f59002e0318229044a00140098405002e004406280190016202c2504019800202544bb4013802e000404a89f28007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45349 : (runProg 6 (evenMask 217) (s45349,get4 s45349 0) p45349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h80 h84 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s45349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z780 u14 14),Z5197,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1557,(R (R Z5677 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2308,Z6396,Z2308,Z2308⟩⟩,⟨⟨(R Z189 u67 67),Z3663,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z1004 84),Z5353,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1744,Z5790,Z1744,Z1744⟩,⟨(R (R Z2505 u80 80) u108 108),Z6596,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩⟩,⟨⟨Z387,(R (R Z4244 u56 56) u120 120),Z387,Z387⟩,⟨(R u71 Z1158 71),Z5465,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1898,(R Z5992 u28 28),Z1898,Z1898⟩,⟨(R u54 Z2723 54),(R Z6999 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z557,Z4792,Z557,Z557⟩,⟨Z1370,(R (R Z5574 u56 56) u120 120),Z1370,Z1370⟩,⟨(R Z2080 u120 120),Z6190,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3071,(R Z7766 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z5255 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1590,(R (R Z5705 u56 56) u120 120),Z1590,Z1590⟩,⟨Z2346,Z6440,Z2346,Z2346⟩⟩,⟨⟨(R u78 Z290 78),Z3752,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1020 84),(R (R Z5394 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1764,(R (R Z5825 u56 56) u120 120),Z1764,Z1764⟩,⟨(R u54 Z2572 54),Z6682,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z450,(R Z4405 u117 117),Z450,Z450⟩,⟨(R Z1206 u56 56),(R (R Z5485 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1951,Z6036,Z1951,Z1951⟩,⟨(R Z2848 u56 56),(R Z7252 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z618,(R Z4837 u127 127),Z618,Z618⟩,⟨Z1393,(R (R Z5605 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2136,Z6248,Z2136,Z2136⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),Z5277,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1641,(R (R Z5740 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2411,(R Z6494 u28 28),Z2411,Z2411⟩⟩,⟨⟨(R u7 Z315 7),Z3830,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u117 117),Z5423,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u44 Z1829 44),(R (R Z5854 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2634 u35 35),(R Z6784 u80 80),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4541 u56 56) u120 120),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1265 121),(R (R Z5505 u117 117) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1987 7),Z6082,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),(R Z7458 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4864 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1439,Z5632,Z1439,Z1439⟩,⟨Z2202,(R Z6304 u80 80),Z2202,Z2202⟩,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z5309 u117 117) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1703 65),Z5769,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2449,(R Z6546 u28 28),Z2449,Z2449⟩⟩,⟨⟨(R u7 Z336 7),Z3880,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u118 118),(R Z5442 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1856,Z5960,Z1856,Z1856⟩,⟨Z2680,Z6885,Z2680,Z2680⟩⟩,⟨⟨Z529,(R (R (R Z4712 u56 56) u117 117) u120 120),Z529,Z529⟩,⟨Z1317,(R Z5531 u127 127),Z1317,Z1317⟩,⟨Z2041,(R Z6130 u28 28),Z2041,Z2041⟩,⟨Z3018,(R Z7692 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z722 7),Z4883,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1497,Z5656,Z1497,Z1497⟩,⟨(R u44 Z2252 44),(R Z6348 u80 80),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5218 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1563,(R (R Z5684 u56 56) u120 120),Z1563,Z1563⟩,⟨(R (R Z2320 u46 46) u61 61),Z6406,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3689,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),Z5361,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1752,(R (R Z5799 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u57 Z2512 57),Z6610,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4316,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1167 71),(R (R Z5470 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1919,Z6006,Z1919,Z1919⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7072 u28 28) u80 80),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z574,Z4800,Z574,Z574⟩,⟨Z1375,(R Z5580 u127 127),Z1375,Z1375⟩,⟨(R u57 Z2089 57),Z6200,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3115,Z7785,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R (R Z5265 u56 56) u120 120),Z882,Z882⟩,⟨(R Z1602 u127 127),Z5710,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2382 126),Z6450,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z296,Z3763,Z296,Z296⟩,⟨Z1025,Z5401,Z1025,Z1025⟩,⟨(R u99 Z1797 99),(R (R Z5834 u117 117) u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2584 u58 58),Z6708,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u78 Z467 78),Z4437,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1213 84),(R (R Z5491 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1957,Z6048,Z1957,Z1957⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7322 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z625,Z4843,Z625,Z625⟩,⟨(R u84 Z1425 84),(R (R Z5614 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2171,Z6260,Z2171,Z2171⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3548,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z5285,Z908,Z908⟩,⟨(R Z1656 u80 80),(R Z5748 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2418,Z6504,Z2418,Z2418⟩⟩,⟨⟨(R u71 Z320 71),Z3840,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R (R Z5428 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u44 Z1833 44),(R (R Z5860 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u99 Z2647 99),(R Z6840 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨Z490,Z4621,Z490,Z490⟩,⟨(R u121 Z1274 121),Z5509,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2007 71),Z6100,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R Z7568 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4868,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1461,(R (R Z5640 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u99 Z2233 99),(R (R Z6312 u28 28) u80 80),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3324⟩⟩,⟨⟨⟨Z163,Z3611,Z163,Z163⟩,⟨(R u84 Z950 84),Z5314,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1724,(R Z5773 u127 127),Z1724,Z1724⟩,⟨(R Z2453 u127 127),(R Z6558 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z3885,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u118 118),Z5448,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1870 u108 108),Z5968,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2694,Z6889,Z2694,Z2694⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4724 u56 56) u120 120),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1338,(R Z5541 u127 127),Z1338,Z1338⟩,⟨(R Z2055 u56 56),Z6148,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3022 57),(R Z7735 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4888 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1533 126),Z5661,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u44 Z2256 44),Z6356,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3441,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5231 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1574,(R (R Z5690 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2330,Z6414,Z2330,Z2330⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3694,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1012 84),Z5373,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1756,(R (R Z5808 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u121 Z2541 121),Z6628,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4356 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5475,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1924,Z6018,Z1924,Z1924⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7132 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4810 u56 56) u120 120),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1381,(R Z5586 u127 127),Z1381,Z1381⟩,⟨(R u121 Z2115 121),Z6216,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3121 u108 108),Z7809,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨Z35,Z3503,Z35,Z35⟩,⟨(R u84 Z891 84),Z5269,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1606,Z5717,Z1606,Z1606⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6460,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3799,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R (R Z5414 u117 117) u127 127),Z1044,Z1044⟩,⟨(R u99 Z1805 99),(R (R Z5840 u56 56) u120 120),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2607 u118 118),Z6731,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4457 u56 56) u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1225 84),(R (R Z5496 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1971 u118 118),Z6056,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7413 u28 28) u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4848 u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1429 84),Z5619,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2186 u108 108),Z6284,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z5294 u117 117),Z917,Z917⟩,⟨(R u1 Z1666 1),Z5754,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2427,Z6524,Z2427,Z2427⟩⟩,⟨⟨(R u71 Z325 71),Z3859,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1082,Z5432,Z1082,Z1082⟩,⟨Z1837,(R (R Z5866 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u99 Z2656 99),Z6858,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z515,(R Z4648 u127 127),Z515,Z515⟩,⟨(R u121 Z1280 121),Z5513,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6112 u80 80),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2961 121),(R Z7591 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z705,Z4874,Z705,Z705⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2244 44),(R Z6328 u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3333⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3616,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z969 u67 67),Z5327,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1735,(R (R Z5780 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2463,(R Z6566 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z344 7),Z4004,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z5453 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨(R u84 Z2701 84),Z6893,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z545 u67 67),Z4775,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1358,(R Z5558 u127 127),Z1358,Z1358⟩,⟨Z2061,Z6164,Z2061,Z2061⟩,⟨(R u57 Z3033 57),(R Z7743 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4895 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1541 126),Z5666,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2260 44),(R Z6364 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3447,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5244 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1581,(R (R Z5695 u56 56) u120 120),Z1581,Z1581⟩,⟨Z2339,Z6428,Z2339,Z2339⟩⟩,⟨⟨Z270,Z3732,Z270,Z270⟩,⟨(R u84 Z1016 84),(R Z5381 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1760,(R Z5819 u117 117),Z1760,Z1760⟩,⟨(R Z2556 u117 117),Z6668,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4377,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1196,Z5481,Z1196,Z1196⟩,⟨Z1931,Z6026,Z1931,Z1931⟩,⟨Z2839,(R Z7193 u80 80),Z2839,Z2839⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4823 u56 56) u120 120),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1389,Z5592,Z1389,Z1389⟩,⟨(R u121 Z2123 121),Z6232,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,(R Z5273 u117 117),Z899,Z899⟩,⟨Z1633,(R Z5731 u127 127),Z1633,Z1633⟩,⟨Z2401,Z6484,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z310 7),Z3822,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1051,Z5419,Z1051,Z1051⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2612 u118 118),(R Z6754 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u78 Z479 78),Z4488,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u57 Z1242 57),(R (R Z5500 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1976 u118 118),(R Z6064 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2949 121),(R (R Z7448 u28 28) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z644,Z4859,Z644,Z644⟩,⟨(R u84 Z1434 84),Z5625,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2190 44),(R Z6294 u80 80),(R u44 Z2190 44),(R u44 Z2190 44)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z5301,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1695 65),Z5759,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2434,Z6532,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z332 71),Z3864,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,Z5436,Z1105,Z1105⟩,⟨(R u99 Z1848 99),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2666,Z6875,Z2666,Z2666⟩⟩,⟨⟨Z522,(R (R Z4699 u56 56) u120 120),Z522,Z522⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5518 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6120,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4878,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1487,Z1487⟩,⟨(R u44 Z2248 44),(R Z6340 u80 80),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3352⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3635,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1000 84),Z5343,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1739,(R (R Z5786 u56 56) u120 120),Z1739,Z1739⟩,⟨(R Z2501 u108 108),Z6582,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 Z366 71),Z4221,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z5459,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1893,Z5984,Z1893,Z1893⟩,⟨(R u84 Z2708 84),Z6899,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4781 u56 56) u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1365 u28 28),(R (R Z5563 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2074,Z6180,Z2074,Z2074⟩,⟨(R u121 Z3048 121),(R Z7754 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z775,(R (R Z4900 u117 117) u127 127),Z775,Z775⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5671 u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u44 Z2266 44),Z6380,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z782 u14 14),(R Z5204 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1558,Z5678,Z1558,Z1558⟩,⟨Z2310,Z6398,Z2310,Z2310⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1005 84),Z5356,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1746,(R (R Z5793 u56 56) u120 120),Z1746,Z1746⟩,⟨(R (R Z2506 u80 80) u108 108),Z6598,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4249 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z5466,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1899,Z5994,Z1899,Z1899⟩,⟨(R u54 Z2729 54),(R Z7038 u80 80),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u44 Z559 44),(R Z4795 u117 117),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1372,Z5575,Z1372,Z1372⟩,⟨(R Z2081 u120 120),Z6192,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7767 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3475,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,Z5256,Z859,Z859⟩,⟨Z1591,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1591,Z1591⟩,⟨Z2347,Z6442,Z2347,Z2347⟩⟩,⟨⟨(R u78 Z291 78),Z3754,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1021 84),Z5397,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 Z1793 99),(R (R Z5829 u56 56) u120 120),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u54 Z2573 54),Z6686,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z456,(R Z4408 u117 117),Z456,Z456⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5487 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1952,Z6040,Z1952,Z1952⟩,⟨(R Z2849 u56 56),(R Z7254 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z620 u14 14),Z4839,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1421,(R Z5607 u127 127),Z1421,Z1421⟩,⟨(R u44 Z2140 44),Z6252,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u126 Z3203 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z905 84),Z5278,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1653 u80 80),Z5741,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2413,(R Z6496 u28 28),Z2413,Z2413⟩⟩,⟨⟨(R u7 Z316 7),Z3833,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1073 u117 117),Z5424,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1830,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1830,Z1830⟩,⟨(R Z2637 u35 35),(R Z6791 u80 80),(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4543 u56 56) u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1268 121),(R (R Z5506 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1992 7),Z6084,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z7481 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4865 u56 56) u120 120),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u84 Z1440 84),(R (R Z5635 u56 56) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u99 Z2226 99),(R Z6306 u80 80),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3593,Z141,Z141⟩,⟨(R u84 Z945 84),(R (R Z5310 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1704 65),(R Z5770 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2450 u127 127),(R Z6548 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z3881,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1125 u118 118),Z5443,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1857,Z5962,Z1857,Z1857⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6886 u80 80),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z532,(R Z4716 u117 117),Z532,Z532⟩,⟨Z1328,Z5534,Z1328,Z1328⟩,⟨Z2052,(R Z6132 u28 28),Z2052,Z2052⟩,⟨(R u57 Z3019 57),(R Z7695 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4885 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1498,Z5657,Z1498,Z1498⟩,⟨(R u44 Z2253 44),Z6350,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3427,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z817 1),(R (R Z5219 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1564,(R Z5686 u127 127),Z1564,Z1564⟩,⟨(R Z2321 u61 61),Z6408,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3690,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1009 84),(R Z5362 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1753,Z5800,Z1753,Z1753⟩,⟨(R u57 Z2518 57),Z6618,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4319,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z5471,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1920 u117 117),Z6008,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7080 u80 80),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z575,Z4802,Z575,Z575⟩,⟨Z1376,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1376,Z1376⟩,⟨(R u57 Z2091 57),Z6202,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3118 u108 108),Z7788,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),Z5266,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1603 u127 127),(R Z5713 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6452,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z3776,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1027,(R (R Z5405 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u99 Z1799 99),(R (R Z5835 u56 56) u120 120),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2589,Z6710,Z2589,Z2589⟩⟩,⟨⟨Z469,Z4441,Z469,Z469⟩,⟨(R u84 Z1219 84),Z5492,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1963,Z6050,Z1963,Z1963⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7357 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4845 u117 117),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1426,Z5615,Z1426,Z1426⟩,⟨Z2180,Z6264,Z2180,Z2180⟩,(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R Z5288 u117 117),Z909,Z909⟩,⟨(R Z1657 u80 80),(R (R Z5750 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2423,Z6512,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z321 71),Z3841,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5429,Z1077,Z1077⟩,⟨Z1834,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1834,Z1834⟩,⟨(R u99 Z2649 99),(R Z6843 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨Z493,(R Z4636 u117 117),Z493,Z493⟩,⟨(R u121 Z1276 121),Z5510,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6104,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2958 121),(R Z7578 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4869,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5641,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u99 Z2235 99),(R Z6316 u80 80),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3325⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3613,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z952 84),Z5317,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1726,(R Z5775 u117 117),Z1726,Z1726⟩,⟨Z2454,(R Z6560 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z341 7),Z3886,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R Z5450 u117 117),Z1129,Z1129⟩,⟨Z1871,(R Z5970 u80 80),Z1871,Z1871⟩,⟨Z2695,Z6890,Z2695,Z2695⟩⟩,⟨⟨(R Z541 u67 67),Z4771,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1339,Z5549,Z1339,Z1339⟩,⟨(R Z2056 u56 56),Z6152,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3029 57),(R Z7736 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4889,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1535 126),Z5663,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2257 44),Z6358,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5234 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1577,Z5691,Z1577,Z1577⟩,⟨Z2332,Z6416,Z2332,Z2332⟩⟩,⟨⟨Z247,Z3696,Z247,Z247⟩,⟨(R u84 Z1013 84),Z5375,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1757,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z6656,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4369,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z5477 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1925,Z6020,Z1925,Z1925⟩,⟨Z2825,(R Z7134 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4812 u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1384,Z5588,Z1384,Z1384⟩,⟨(R u121 Z2117 121),Z6224,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3123 u108 108),Z7810,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z5270,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1614,(R (R Z5722 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u126 Z2391 126),Z6472,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z306 7),Z3800,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,(R (R Z5415 u56 56) u120 120),Z1046,Z1046⟩,⟨(R u99 Z1808 99),Z5841,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2608 u118 118),(R Z6733 u80 80),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z476,(R Z4467 u127 127),Z476,Z476⟩,⟨(R Z1232 u120 120),Z5497,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z1973 u118 118),Z6058,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2941 57),(R Z7418 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4851,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1430,(R (R Z5622 u56 56) u120 120),Z1430,Z1430⟩,⟨Z2187,Z6286,Z2187,Z2187⟩,(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,(R (R Z5295 u56 56) u120 120),Z932,Z932⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5755,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2428,Z6526,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z326 71),Z3860,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,Z5433,Z1088,Z1088⟩,⟨(R u44 Z1838 44),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u99 Z2658 99),Z6860,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z517,(R (R Z4661 u56 56) u120 120),Z517,Z517⟩,⟨Z1282,Z5514,Z1282,Z1282⟩,⟨(R u71 Z2018 71),Z6114,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R Z7592 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4875 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1475,(R Z5648 u117 117),Z1475,Z1475⟩,⟨(R u44 Z2245 44),(R Z6330 u80 80),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3339⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3619,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),Z5328,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1736,(R Z5782 u127 127),Z1736,Z1736⟩,⟨(R u44 Z2472 44),(R Z6568 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u71 Z361 71),Z4017,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5456,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1883,Z5978,Z1883,Z1883⟩,⟨(R u84 Z2702 84),Z6895,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z546,Z4776,Z546,Z546⟩,⟨(R Z1362 u28 28),Z5559,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2067,Z6168,Z2067,Z2067⟩,⟨(R u57 Z3034 57),(R Z7745 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4897 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5668 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u44 Z2261 44),Z6366,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z5247,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1582,Z5696,Z1582,Z1582⟩,⟨Z2342,Z6430,Z2342,Z2342⟩⟩,⟨⟨(R u78 Z287 78),Z3735,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1017 84),Z5383,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1761,(R (R Z5820 u56 56) u120 120),Z1761,Z1761⟩,⟨Z2560,Z6672,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1203 u20 20),Z5482,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u54 Z1934 54),Z6028,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2840,(R Z7200 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4825 u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1390,(R (R Z5595 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u121 Z2125 121),(R Z6236 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),(R (R Z5274 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1634,Z5732,Z1634,Z1634⟩,⟨Z2402,Z6486,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z312 7),Z3823,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1054,Z5420,Z1054,Z1054⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5850 u56 56) u120 120),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2613,Z6755,Z2613,Z2613⟩⟩,⟨⟨Z480,(R (R Z4504 u56 56) u120 120),Z480,Z480⟩,⟨(R u57 Z1248 57),(R Z5502 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R u121 Z2950 121),(R (R Z7451 u28 28) u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z651,Z4860,Z651,Z651⟩,⟨(R u84 Z1435 84),Z5626,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2193 44),(R Z6296 u80 80),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨⟨Z87,Z3577,Z87,Z87⟩,⟨(R Z941 u20 20),(R (R Z5304 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5765 u56 56) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2438,(R Z6534 u28 28),Z2438,Z2438⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3866,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1107,Z5437,Z1107,Z1107⟩,⟨(R u99 Z1850 99),Z5954,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2668,Z6876,Z2668,Z2668⟩⟩,⟨⟨Z523,(R (R Z4700 u56 56) u120 120),Z523,Z523⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5519,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2023 71),Z6124,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7626,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4879 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1490,(R Z5652 u127 127),Z1490,Z1490⟩,⟨(R u44 Z2249 44),(R Z6342 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3353⟩⟩,⟨⟨⟨Z185,Z3637,Z185,Z185⟩,⟨(R u84 Z1001 84),(R Z5348 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1740,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1740,Z1740⟩,⟨(R (R Z2502 u80 80) u108 108),Z6584,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩⟩,⟨⟨(R u71 Z367 71),Z4224,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R Z5460 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1894,Z5986,Z1894,Z1894⟩,⟨(R u84 Z2712 84),Z6900,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z551,Z4782,Z551,Z551⟩,⟨(R Z1366 u28 28),(R Z5565 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2077 u120 120),Z6182,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3058 121),(R Z7760 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z777,(R (R Z4901 u56 56) u120 120),Z777,Z777⟩,⟨Z1553,Z5672,Z1553,Z1553⟩,⟨(R u44 Z2267 44),Z6382,(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,(R (R Z5205 u56 56) u120 120),Z783,Z783⟩,⟨Z1560,(R Z5679 u127 127),Z1560,Z1560⟩,⟨(R (R Z2316 u46 46) u61 61),Z6400,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3668,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1006 84),(R Z5359 u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1749,Z5796,Z1749,Z1749⟩,⟨Z2507,Z6600,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z392 1),Z4280,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z5467,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1902,Z5996,Z1902,Z1902⟩,⟨Z2735,(R Z7043 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4796 u56 56) u120 120),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1373,(R Z5576 u127 127),Z1373,Z1373⟩,⟨(R Z2082 u120 120),(R Z6194 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3104,(R Z7768 u28 28),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,Z5258,Z864,Z864⟩,⟨Z1600,(R Z5707 u127 127),Z1600,Z1600⟩,⟨(R u126 Z2377 126),Z6446,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z292,Z3756,Z292,Z292⟩,⟨(R u84 Z1022 84),(R Z5399 u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 Z1794 99),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2576,Z6688,Z2576,Z2576⟩⟩,⟨⟨(R Z461 u14 14),(R Z4420 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1209 84),Z5488,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1954,(R Z6044 u80 80),Z1954,Z1954⟩,⟨(R Z2850 u56 56),(R Z7255 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z621 u14 14),Z4840,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1422 84),Z5608,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2151 44),(R Z6254 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R (R Z5282 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1654,(R (R Z5744 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2415,Z6500,Z2415,Z2415⟩⟩,⟨⟨(R u7 Z317 7),Z3835,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1074 u117 117),Z5425,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1831,(R Z5858 u117 117),Z1831,Z1831⟩,⟨(R u99 Z2642 99),(R Z6808 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4544 u56 56) u120 120),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1270 121),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1993 7),Z6092,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z7486 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4866,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1443,(R Z5637 u127 127),Z1443,Z1443⟩,⟨(R u99 Z2230 99),(R Z6308 u80 80),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3322⟩⟩,⟨⟨⟨Z159,Z3609,Z159,Z159⟩,⟨(R u84 Z947 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1712,(R (R Z5771 u56 56) u120 120),Z1712,Z1712⟩,⟨(R Z2451 u127 127),(R Z6550 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z3882,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u118 118),Z5444,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1860,Z5964,Z1860,Z1860⟩,⟨(R Z2690 u20 20),Z6887,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z535,(R (R Z4720 u117 117) u127 127),Z535,Z535⟩,⟨Z1336,(R Z5538 u117 117),Z1336,Z1336⟩,⟨(R Z2053 u56 56),Z6136,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),(R Z7696 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4886 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1499,(R Z5659 u117 117),Z1499,Z1499⟩,⟨(R u44 Z2254 44),Z6352,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3428,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z823 1),Z5222,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1566,Z5687,Z1566,Z1566⟩,⟨Z2323,(R Z6410 u28 28),Z2323,Z2323⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3691,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5369 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1754,(R (R Z5804 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u57 Z2521 57),Z6622,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4328,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z5472 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1921 u117 117),Z6010,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7097 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z580,Z4807,Z580,Z580⟩,⟨Z1377,(R (R Z5583 u117 117) u127 127),Z1377,Z1377⟩,⟨(R u57 Z2095 57),Z6212,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3119,Z7790,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3500,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R Z5267 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1604 u127 127),(R (R Z5714 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2386 126),(R Z6454 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z303 7),Z3789,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1032,(R (R Z5409 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u99 Z1802 99),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2596,Z6712,Z2596,Z2596⟩⟩,⟨⟨Z470,(R Z4453 u117 117),Z470,Z470⟩,⟨(R u84 Z1220 84),(R Z5493 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1965,Z6052,Z1965,Z1965⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7367,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4846 u56 56) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1427,(R Z5616 u127 127),Z1427,Z1427⟩,⟨(R Z2183 u108 108),Z6272,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3231⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,(R (R Z5289 u56 56) u120 120),Z910,Z910⟩,⟨(R Z1658 u80 80),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2425,Z6514,Z2425,Z2425⟩⟩,⟨⟨(R u71 Z322 71),Z3854,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,(R Z5430 u127 127),Z1079,Z1079⟩,⟨(R u44 Z1835 44),(R Z5862 u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u99 Z2651 99),(R Z6845 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z503,(R (R Z4637 u56 56) u120 120),Z503,Z503⟩,⟨(R u121 Z1277 121),Z5511,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2012 71),Z6108,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2959 121),(R Z7588 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u78 Z703 78),Z4870,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5642 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2238 u108 108),(R Z6318 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3326⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3614,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z958,(R Z5323 u117 117),Z958,Z958⟩,⟨Z1729,(R (R Z5776 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u44 Z2459 44),(R Z6562 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u7 Z342 7),Z3996,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R (R Z5451 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1873,(R Z5972 u80 80),Z1873,Z1873⟩,⟨(R u84 Z2696 84),(R Z6891 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z543 u67 67),Z4772,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1340,(R Z5550 u127 127),Z1340,Z1340⟩,⟨Z2057,Z6160,Z2057,Z2057⟩,⟨(R u57 Z3030 57),(R Z7739 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4891 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5664,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u44 Z2258 44),Z6360,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z5237,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1579,(R Z5692 u127 127),Z1579,Z1579⟩,⟨Z2334,Z6418,Z2334,Z2334⟩⟩,⟨⟨(R Z268 u14 14),Z3713,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1014 84),(R (R Z5379 u56 56) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1758,(R (R Z5814 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z6664,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4371,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1177,(R (R Z5478 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u54 Z1927 54),Z6022,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2836,Z7158,Z2836,Z2836⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4813,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1386,Z5589,Z1386,Z1386⟩,⟨(R u121 Z2119 121),Z6226,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7836,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),Z5271,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5726,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6474,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z3818,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1047,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1047,Z1047⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5844 u56 56) u120 120),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2610,Z6746,Z2610,Z2610⟩⟩,⟨⟨(R u78 Z477 78),Z4473,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1235,(R Z5498 u127 127),Z1235,Z1235⟩,⟨(R Z1974 u118 118),Z6060,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2947 57),(R Z7439 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4854,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1431 84),Z5623,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2188 u108 108),Z6288,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,Z5296,Z935,Z935⟩,⟨(R u65 Z1692 65),(R Z5757 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,Z6528,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z330 71),Z3861,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u54 Z1089 54),Z5434,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u99 Z1845 99),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2659 99),Z6861,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z518,(R (R Z4683 u56 56) u120 120),Z518,Z518⟩,⟨Z1288,Z5515,Z1288,Z1288⟩,⟨(R u71 Z2019 71),Z6116,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z7594 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4876,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1484,(R (R Z5649 u117 117) u127 127),Z1484,Z1484⟩,⟨(R u44 Z2246 44),(R Z6332 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3341⟩⟩,⟨⟨⟨Z182,Z3620,Z182,Z182⟩,⟨(R u84 Z998 84),(R (R Z5337 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1737,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1737,Z1737⟩,⟨Z2482,Z6572,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z363 71),Z4024,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5457,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨Z2706,Z6896,Z2706,Z2706⟩⟩,⟨⟨Z547,Z4777,Z547,Z547⟩,⟨(R Z1363 u28 28),Z5560,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2069,Z6172,Z2069,Z2069⟩,⟨(R u121 Z3046 121),(R Z7746 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z765,(R (R (R Z4898 u56 56) u117 117) u120 120),Z765,Z765⟩,⟨(R u126 Z1544 126),(R (R Z5669 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u44 Z2262 44),Z6368,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z5248,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1584,(R (R Z5699 u56 56) u120 120),Z1584,Z1584⟩,⟨Z2344,Z6432,Z2344,Z2344⟩⟩,⟨⟨(R u78 Z288 78),Z3739,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1018 84),(R (R Z5387 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1762,(R Z5822 u127 127),Z1762,Z1762⟩,⟨Z2564,Z6678,Z2564,Z2564⟩⟩,⟨⟨Z436,Z4389,Z436,Z436⟩,⟨(R (R Z1204 u20 20) u56 56),Z5483,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨Z2842,(R Z7217 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z599,Z4830,Z599,Z599⟩,⟨Z1391,(R Z5597 u127 127),Z1391,Z1391⟩,⟨(R u121 Z2126 121),Z6240,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),Z5275,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1637,(R Z5734 u117 117),Z1637,Z1637⟩,⟨Z2404,Z6488,Z2404,Z2404⟩⟩,⟨⟨(R u7 Z313 7),Z3824,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1060,Z5421,Z1060,Z1060⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2620,Z6762,Z2620,Z2620⟩⟩,⟨⟨Z481,Z4524,Z481,Z481⟩,⟨(R u57 Z1253 57),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u7 Z1981 7),Z6070,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),(R (R Z7452 u28 28) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4861,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1437 84),(R (R Z5629 u56 56) u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2195 44),(R Z6298 u80 80),(R u44 Z2195 44),(R u44 Z2195 44)⟩,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5766,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2440,(R Z6536 u28 28),Z2440,Z2440⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨Z1108,(R Z5439 u117 117),Z1108,Z1108⟩,⟨(R u99 Z1851 99),Z5956,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2669,Z6877,Z2669,Z2669⟩⟩,⟨⟨Z525,(R (R (R Z4709 u56 56) u117 117) u120 120),Z525,Z525⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5520 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2030,Z6126,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7643 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4880 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1495,Z5653,Z1495,Z1495⟩,⟨(R u44 Z2250 44),(R Z6344 u80 80),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3355⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3641,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1002 84),(R (R Z5349 u56 56) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1741,(R Z5788 u127 127),Z1741,Z1741⟩,⟨(R (R Z2503 u80 80) u108 108),Z6592,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4240 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),(R (R Z5461 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1895,Z5988,Z1895,Z1895⟩,⟨(R Z2713 u120 120),(R Z6961 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4783 u127 127),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1368,(R (R Z5569 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2078,Z6184,Z2078,Z2078⟩,⟨(R u121 Z3059 121),(R Z7761 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z778,(R (R (R Z4902 u56 56) u120 120) u127 127),Z778,Z778⟩,⟨Z1554,Z5673,Z1554,Z1554⟩,⟨(R u44 Z2268 44),Z6392,(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3424,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,Z5214,Z811,Z811⟩,⟨Z1562,Z5680,Z1562,Z1562⟩,⟨(R (R Z2318 u46 46) u61 61),Z6404,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3670,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5360 u56 56) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1750,(R Z5798 u117 117),Z1750,Z1750⟩,⟨(R u57 Z2509 57),Z6608,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4313,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z5469 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1908,Z5998,Z1908,Z1908⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7051,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u44 Z564 44),Z4799,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1374,(R (R Z5578 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2083,(R Z6196 u28 28),Z2083,Z2083⟩,⟨Z3106,Z7775,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z881,Z5261,Z881,Z881⟩,⟨(R Z1601 u127 127),Z5708,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2380 126),Z6448,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u78 Z293 78),Z3757,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1023,(R (R Z5400 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u99 Z1796 99),(R Z5833 u117 117),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u54 Z2579 54),Z6702,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R Z462 u14 14),Z4421,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1210,(R Z5490 u117 117),Z1210,Z1210⟩,⟨Z1955,Z6046,Z1955,Z1955⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7286,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z623 u14 14),Z4842,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1423,Z5610,Z1423,Z1423⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6256 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3547,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z5283,Z907,Z907⟩,⟨(R Z1655 u80 80),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2417,Z6502,Z2417,Z2417⟩⟩,⟨⟨(R u71 Z318 71),Z3837,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1075 u117 117),(R Z5427 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u44 Z1832 44),(R (R Z5859 u117 117) u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u99 Z2645 99),(R Z6839 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨Z486,(R (R Z4577 u56 56) u120 120),Z486,Z486⟩,⟨(R u121 Z1271 121),(R Z5508 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1997 7),Z6094,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7491 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4867 u127 127),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1447,(R Z5639 u117 117),Z1447,Z1447⟩,⟨(R u99 Z2232 99),(R (R Z6310 u28 28) u80 80),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3323⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3610,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),(R Z5312 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1723,Z5772,Z1723,Z1723⟩,⟨(R Z2452 u127 127),(R Z6552 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z3883,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u118 118),Z5447,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1863,Z5966,Z1863,Z1863⟩,⟨(R (R Z2691 u20 20) u56 56),Z6888,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z538,(R (R Z4721 u56 56) u120 120),Z538,Z538⟩,⟨Z1337,(R (R Z5539 u56 56) u120 120),Z1337,Z1337⟩,⟨(R Z2054 u56 56),Z6138,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3021 57),(R Z7733 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4887,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1530 126),(R (R Z5660 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2255 44),Z6354,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z5227,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1569,(R Z5689 u117 117),Z1569,Z1569⟩,⟨Z2325,(R Z6412 u28 28),Z2325,Z2325⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3692,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1011 84),(R (R Z5370 u56 56) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1755,Z5805,Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z6626,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4340,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5473,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1923 u117 117),Z6012,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7128 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z586,(R Z4809 u117 117),Z586,Z586⟩,⟨Z1379,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1379,Z1379⟩,⟨(R u121 Z2112 121),Z6214,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3120 u108 108),Z7796,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3501,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z888 u20 20),Z5268,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1605 u127 127),Z5715,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2388 126),(R Z6456 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3795,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1038,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1038,Z1038⟩,⟨(R u99 Z1803 99),(R Z5839 u117 117),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2602,Z6713,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z472 78),(R Z4455 u117 117),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1222,(R Z5495 u117 117),Z1222,Z1222⟩,⟨Z1968,Z6054,Z1968,Z1968⟩,⟨(R (R Z2876 u120 120) u127 127),Z7391,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z629 78),Z4847,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1428 84),Z5618,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2185 u108 108),Z6276,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,Z5290,Z915,Z915⟩,⟨Z1659,Z5753,Z1659,Z1659⟩,⟨Z2426,Z6516,Z2426,Z2426⟩⟩,⟨⟨(R u71 Z324 71),Z3858,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u54 Z1080 54),Z5431,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u44 Z1836 44),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u99 Z2655 99),(R Z6846 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z514,(R (R Z4639 u56 56) u120 120),Z514,Z514⟩,⟨(R u121 Z1279 121),Z5512,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2013 71),(R Z6110 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2960 121),(R Z7589 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z4873 u56 56) u120 120),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5644 u56 56) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2243 44),(R Z6320 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3328⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3615,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z961,(R (R Z5324 u56 56) u120 120),Z961,Z961⟩,⟨Z1734,Z5777,Z1734,Z1734⟩,⟨(R u44 Z2461 44),(R Z6564 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u7 Z343 7),Z3997,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z5452,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1876,Z5974,Z1876,Z1876⟩,⟨Z2700,Z6892,Z2700,Z2700⟩⟩,⟨⟨(R Z544 u67 67),Z4774,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1341,(R (R Z5556 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2058,Z6162,Z2058,Z2058⟩,⟨(R u57 Z3031 57),(R Z7740 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4892,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1539 126),Z5665,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2259 44),(R Z6362 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5243 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1580,Z5693,Z1580,Z1580⟩,⟨Z2336,Z6426,Z2336,Z2336⟩⟩,⟨⟨(R Z269 u14 14),Z3729,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1015 84),Z5380,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1759,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1759,Z1759⟩,⟨(R u121 Z2548 121),Z6666,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4372,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z5480 u127 127),Z1182,Z1182⟩,⟨Z1928,Z6024,Z1928,Z1928⟩,⟨Z2837,(R (R Z7192 u28 28) u80 80),Z2837,Z2837⟩⟩,⟨⟨(R Z596 u108 108),Z4818,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1388,Z5591,Z1388,Z1388⟩,⟨(R u121 Z2121 121),Z6228,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7846,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z5272,Z897,Z897⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5728 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6476,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z3821,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,Z5418,Z1049,Z1049⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5846 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2611 u118 118),(R Z6749 u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u78 Z478 78),Z4485,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1239 57),(R Z5499 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1975 u118 118),(R Z6062 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7444 u28 28) u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z641,(R (R Z4856 u56 56) u120 120),Z641,Z641⟩,⟨Z1433,(R Z5624 u127 127),Z1433,Z1433⟩,⟨Z2189,Z6292,Z2189,Z2189⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R (R Z5300 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1694 65),(R (R Z5758 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2432,Z6530,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z331 71),Z3862,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1103,Z5435,Z1103,Z1103⟩,⟨(R u99 Z1847 99),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2661,Z6862,Z2661,Z2661⟩⟩,⟨⟨Z519,(R (R Z4684 u56 56) u120 120),Z519,Z519⟩,⟨Z1296,(R Z5517 u117 117),Z1296,Z1296⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6118,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2964 121),(R Z7595 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4877,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1485,(R (R Z5650 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u44 Z2247 44),(R Z6338 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3351⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3633,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z999 84),Z5342,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1738,(R Z5784 u117 117),Z1738,Z1738⟩,⟨Z2488,Z6580,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z364 71),Z4212,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z5458,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1888,Z5982,Z1888,Z1888⟩,⟨(R u84 Z2707 84),Z6898,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z548,Z4779,Z548,Z548⟩,⟨(R Z1364 u28 28),(R Z5562 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2071,(R Z6176 u80 80),Z2071,Z2071⟩,⟨(R u121 Z3047 121),(R Z7747 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z768,(R Z4899 u117 117),Z768,Z768⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5670,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u44 Z2264 44),Z6370,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z5254 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1585,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1585,Z1585⟩,⟨Z2345,Z6438,Z2345,Z2345⟩⟩,⟨⟨Z289,Z3750,Z289,Z289⟩,⟨(R u84 Z1019 84),(R Z5393 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1763,(R Z5824 u117 117),Z1763,Z1763⟩,⟨(R u54 Z2567 54),Z6680,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z440,Z4392,Z440,Z440⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5484 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u54 Z1940 54),Z6032,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2843,(R Z7248 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z615,(R (R Z4835 u56 56) u120 120),Z615,Z615⟩,⟨Z1392,Z5602,Z1392,Z1392⟩,⟨(R u121 Z2128 121),Z6244,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),(R Z5276 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1639,(R (R Z5735 u56 56) u120 120),Z1639,Z1639⟩,⟨Z2407,Z6492,Z2407,Z2407⟩⟩,⟨⟨(R u7 Z314 7),Z3825,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1070,Z5422,Z1070,Z1070⟩,⟨Z1818,(R Z5852 u127 127),Z1818,Z1818⟩,⟨Z2626,(R (R Z6783 u28 28) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z482,(R Z4540 u117 117),Z482,Z482⟩,⟨(R u57 Z1254 57),(R Z5504 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u7 Z1986 7),Z6080,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),(R Z7456 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4862,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1438 84),(R Z5631 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2196 44),(R Z6300 u80 80),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z5308 u117 117),Z943,Z943⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5768,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2448 u127 127),(R Z6538 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3875,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,Z5441,Z1114,Z1114⟩,⟨(R u99 Z1854 99),Z5958,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2674,Z6884,Z2674,Z2674⟩⟩,⟨⟨Z526,(R (R (R Z4711 u56 56) u117 117) u120 120),Z526,Z526⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5529 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2035,Z6128,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7658,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4882 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1496,Z5655,Z1496,Z1496⟩,⟨(R u44 Z2251 44),(R Z6346 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3357⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3661,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1003 84),(R Z5351 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1743,Z5789,Z1743,Z1743⟩,⟨(R Z2504 u80 80),Z6594,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4243 u56 56) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1149 7),(R Z5463 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1897,(R Z5990 u28 28),Z1897,Z1897⟩,⟨(R u54 Z2722 54),(R Z6992 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u44 Z555 44),Z4790,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1369,(R Z5571 u127 127),Z1369,Z1369⟩,⟨(R Z2079 u120 120),Z6188,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3060 121),(R Z7762 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z779 u14 14),Z5196,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1555,(R Z5676 u117 117),Z1555,Z1555⟩,⟨Z2295,Z6394,Z2295,Z2295⟩,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45349 ok45349)
