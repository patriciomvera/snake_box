import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s39538 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125354526933003) (lf 7453205266386399789082) (lf 90117)) (node (lf 12416491657) (lf 963870381587218460) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874309) (lf 9371927874227233570870) (lf 57729796874309) (lf 57729796874309)) (node (lf 974899) (lf 1103489671180615706) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 981886979388424203) (lf 7231979450987862016036) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 7822230229749414133804) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 8486403099391829803072) (lf 14430134419) (lf 14430134419)) (node (lf 1153061708850118878) (lf 7305586267904576503816) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10268893331) (lf 123155503644700) (lf 999903577860980798) (lf 10268893331)) (node (lf 16711622809) (lf 9371927868729675431980) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253867210) (lf 9150593976835685220424) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277089) (lf 6272559594774731063308) (lf 3277089) (lf 3277089))) (node (node (lf 1297089471455658000) (lf 109961363947592) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1597507) (lf 8412679166894570913844) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 9371981935014948159574) (lf 7047258149) (lf 7047258149)) (node (lf 3424597) (lf 828744804740546580) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 125351036682251) (lf 6272631663363885400096) (lf 1597587)) (node (lf 26941055131685) (lf 105558217064476) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362699792520) (lf 9371810782835944980538) (lf 114362699792520) (lf 114362699792520)) (node (lf 2007269) (lf 134701181108260) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 954873077803057159) (lf 891803992664358950) (lf 2214731789)) (node (lf 29140480991253) (lf 9371765739143089799212) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 9150539929242110165056) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 720650714149552136) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 1116987275789402156) (lf 101715094462601) (lf 101715094462601)) (node (lf 855787295844221082) (lf 8043600170231632674868) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451415) (lf 1035945568885194828) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 7231817308207136849932) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 963886878691082324) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 7084387493895012302902) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 9371981940512506298464) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342687) (lf 6494019607249497178132) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074084997) (lf 1116987273641295883) (lf 882806692772347936) (lf 11074084997)) (node (lf 103915460059277) (lf 119852807847964) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167947789) (lf 1116994970222952506) (lf 5167947789) (lf 5167947789)) (node (lf 16712130775) (lf 134703463465030) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 1026937269984591883) (lf 101166881767472) (lf 10403094675)) (node (lf 34638307581975) (lf 8412580083304722071596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951382) (lf 8486529200181396406336) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260685) (lf 7010555456314998652936) (lf 3260685) (lf 3260685))) (node (node (lf 10404369013426299748362) (lf 864791194214334518) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 69823350956087) (lf 7822284277342989189172) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 1144050653250650188) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 7010510422517748121612) (lf 3391803) (lf 3391803))) (node (node (lf 125906229436579) (lf 1026943870544150624) (lf 125906229436579) (lf 125906229436579)) (node (lf 954873085387358340) (lf 8412580088802280210486) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196222757368004680) (lf 1103489669972656136) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309935) (lf 6493974572352735019030) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1188989884648439812) (lf 837769590141796359) (lf 999887085186564128) (lf 1188989884648439812)) (node (lf 7449468967) (lf 1117010363385823260) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 9150566947541339553850) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140754200461496) (lf 5903588682303826657288) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 117110136283283) (lf 1144037459110920203) (lf 936857586492899398) (lf 117110136283283)) (node (lf 106115288719541) (lf 1035922479140929580) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549304248285167688) (lf 8412670170690432434248) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3277079) (lf 855758702970912776) (lf 3277079) (lf 3277079))) (node (node (lf 1319063) (lf 981886983549435962) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 954862082686812212) (lf 1581121) (lf 1581121)) (node (lf 1153045214430625952) (lf 9150611997831264501844) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3162439) (lf 936849886958714892) (lf 3162439) (lf 3162439))) (node (node (lf 10847144912192639614982) (lf 1144008871808172060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126457260597442) (lf 1116992771199696950) (lf 126457260597442) (lf 126457260597442)) (node (lf 1648378493358686254) (lf 1103490770289606676) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3416479) (lf 7231916392896497319958) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 98959536390155) (lf 7453223280784909303834) (lf 155655)) (node (lf 101166211170440) (lf 1116992771199516700) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259970569) (lf 9371954895824997842998) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023669) (lf 134702523744288) (lf 2023669) (lf 2023669))) (node (node (lf 11543879812) (lf 900825483422728203) (lf 7453367401470543560740) (lf 11543879812)) (node (lf 3691405331) (lf 8412526040109193527340) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 963875879145537600) (lf 1744981) (lf 1744981)) (node (lf 17249067257) (lf 5903651732698609958920) (lf 17249067257) (lf 17249067257))) (node (node (lf 14429659287) (lf 139648178307100) (lf 936856481612562500) (lf 14429659287)) (node (lf 32439015923739) (lf 9371954890327439704108) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 9371972920119112007752) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211559) (lf 7231790286609372577804) (lf 3211559) (lf 3211559))) (node (node (lf 15100813465) (lf 1008916277895102536) (lf 15100813465) (lf 15100813465)) (node (lf 5570617411) (lf 8412697181293080428596) (lf 5570617411) (lf 5570617411)) (node (lf 125909316706469) (lf 9150593986731289870426) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277145) (lf 7010456383720266088468) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 819749693805658123) (lf 828753601639006240) (lf 872488965)) (node (lf 3020251173) (lf 1116998268757737500) (lf 3020251173) (lf 3020251173)) (node (lf 99739700883462732043010058) (lf 8043681238323460374586) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 1103489671985922086) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 116553870311435) (lf 792726999885283370) (lf 3288473609)) (node (lf 169328347742228) (lf 7822257251347178405932) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839052823) (lf 8412679173491640680512) (lf 5839052823) (lf 5839052823)) (node (lf 3449251) (lf 7231862342004387381256) (lf 3449251) (lf 3449251))) (node (node (lf 101715631349897) (lf 864790094702706740) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559227) (lf 9371765743541136310324) (lf 12953559227) (lf 12953559227)) (node (lf 12913288357932668993614) (lf 1026940568519524428) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3375413) (lf 6125039685380314759180) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 1117009266021957716) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 7896044233139708969014) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 9372063007504822370404) (lf 135805726941383) (lf 135805726941383)) (node (lf 3514795) (lf 909828289731313684) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 864790088797028363) (lf 999900283084193824) (lf 13221601413)) (node (lf 792728653582860428) (lf 136347495530524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 8265096210403906191418) (lf 7449747535) (lf 7449747535)) (node (lf 17114783927) (lf 134706147819630) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161207443) (lf 1026938369496236043) (lf 7674728336952530599984) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 7822320301741961707564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839167561) (lf 9372062987713613070400) (lf 5839167561) (lf 5839167561)) (node (lf 3244303) (lf 8191147077034557440008) (lf 3244303) (lf 3244303))) (node (node (lf 120409073868947) (lf 963870386016665654) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216672815) (lf 8412580087702768582708) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510223393) (lf 8486466160781729382484) (lf 6510223393) (lf 6510223393)) (node (lf 3350935) (lf 8781397853597086302220) (lf 3350935) (lf 3350935))) (node (node (lf 12148056197) (lf 1035953268822163556) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276696404100) (lf 7896107283534492270646) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040681643) (lf 1103472078054785036) (lf 16040681643) (lf 16040681643)) (node (lf 3391859) (lf 7010501420816051503126) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13490004101) (lf 100060658843659) (lf 7231889378995314442276) (lf 13490004101)) (node (lf 35737416605713) (lf 1117012562409111580) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 9150593969139103825978) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 7010393326728413020168) (lf 2007261) (lf 2007261))) (node (node (lf 117110136283269) (lf 1144039658134208523) (lf 936859785516154954) (lf 117110136283269)) (node (lf 106115288719513) (lf 8043735273822407524396) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909905947) (lf 8043744296414825070664) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 882780300735184904) (lf 3195163) (lf 3195163))) (node (node (lf 1564827) (lf 1116994972370796602) (lf 1564827) (lf 1564827)) (node (lf 1441187619047604256) (lf 1026919677798481972) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876195) (lf 8265123247394833252438) (lf 1876195) (lf 1876195)) (node (lf 3342663) (lf 7674701295563557027852) (lf 3342663) (lf 3342663))) (node (node (lf 15503515811) (lf 98961147199516) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 8265096208204882935862) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 1103473178237517846) (lf 17114718439) (lf 17114718439)) (node (lf 3441023) (lf 7305766419586253045782) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286739) (lf 105557411463179) (lf 7674638252865355120666) (lf 286739)) (node (lf 10994466657705893576714) (lf 102259682131996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7047028745) (lf 9372062982216054931510) (lf 7047028745) (lf 7047028745)) (node (lf 2023651) (lf 1103503965234642976) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 981890277923356683) (lf 882806693175001126) (lf 385041)) (node (lf 12148170899) (lf 7084369473998944649260) (lf 12148170899) (lf 12148170899)) (node (lf 121510330785941) (lf 1035933474257207360) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105593) (lf 7674539163777948139528) (lf 2105593) (lf 2105593))) (node (node (lf 118209782145171) (lf 864785696656195628) (lf 999910174930747466) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 9150620983040286703660) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160135155924) (lf 981901273039798348) (lf 123160135155924) (lf 123160135155924)) (node (lf 3326247) (lf 8191020978444014092300) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 1144024266716463176) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8486511179185817124916) (lf 14161584323) (lf 14161584323)) (node (lf 134155788124324) (lf 9371972930014716657754) (lf 134155788124324) (lf 134155788124324)) (node (lf 3391835) (lf 828750302298767380) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 94563100622855) (lf 7453250305681208459296) (lf 1409392645)) (node (lf 3288702989) (lf 963880277192015900) (lf 3288702989) (lf 3288702989)) (node (lf 44535388921925) (lf 9150485882748046737466) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 1103489672254357546) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 125351037075467) (lf 7231979454286396899370) (lf 5436219409)) (node (lf 101716973625493) (lf 9150422824656682041388) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 8265123235300205346880) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 7010510420318724866056) (lf 3211529) (lf 3211529))) (node (node (lf 828746454143238280) (lf 963869286505037876) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 7822257255745224917044) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862871) (lf 1035951066443415628) (lf 140202833862871) (lf 140202833862871)) (node (lf 3506485) (lf 7305631306099873546252) (lf 3506485) (lf 3506485))) (node (node (lf 55528894341157) (lf 1026938372986011734) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853827) (lf 8486340043499488362550) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071983720075411622) (lf 1103464381204840456) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424615) (lf 7305766418486741418004) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 963869282075574283) (lf 8191210140623480274976) (lf 73735)) (node (lf 3288719403) (lf 1008922871206674460) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 9371900854828492554298) (lf 6375989319) (lf 6375989319)) (node (lf 9372063017957162926262) (lf 1103490773510832196) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 46732801122323) (lf 1008926169741606923) (lf 891817192172601406) (lf 46732801122323)) (node (lf 100617327796375) (lf 8412616112101741101100) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120885321) (lf 1008916274136842312) (lf 8120885321) (lf 8120885321)) (node (lf 3178773) (lf 891813890416492552) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 1035927980054724662) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575607) (lf 900818886621462580) (lf 12953575607) (lf 12953575607)) (node (lf 123710025113761) (lf 8412697198885266473044) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506497) (lf 7305676342096147333132) (lf 3506497) (lf 3506497))) (node (node (lf 125905692565637) (lf 1144050654995529848) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 9150485880549023481910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973564586) (lf 1103469879568367636) (lf 15973564586) (lf 15973564586)) (node (lf 3375481) (lf 738672809240461334) (lf 3375481) (lf 3375481)))) (node (node (node (lf 221195) (lf 1026920777309929483) (lf 828759099465662500) (lf 221195)) (node (lf 1369129474381430800) (lf 1117015860944044060) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5839151171) (lf 9371972912422530613306) (lf 5839151171) (lf 5839151171)) (node (lf 2089087) (lf 5903624711100845686792) (lf 2089087) (lf 2089087))) (node (node (lf 7822230218758660702340) (lf 100065759117340) (lf 7674728344649111994430) (lf 7822230218758660702340)) (node (lf 136901614297241) (lf 9371900847131911159852) (lf 136901614297241) (lf 136901614297241)) (node (lf 1558297154224209946) (lf 9150548940839411433544) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375389) (lf 891787499989942280) (lf 3375389) (lf 3375389))) (node (node (lf 1827007) (lf 954868684320047168) (lf 1827007) (lf 1827007)) (node (lf 106115557171377) (lf 7896161325630509187124) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 8412724221582542372950) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 8191246158425383026700) (lf 3342667) (lf 3342667))) (node (node (lf 11879637157) (lf 1026919677798285340) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 8265105215404137693238) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248690353) (lf 1103489670912180246) (lf 17248690353) (lf 17248690353)) (node (lf 94568200896523) (lf 6051252716781923729434) (lf 94568200896523) (lf 94568200896523))))) (node (node (node (node (lf 1204357) (lf 119852807454727) (lf 7305766421785276301338) (lf 1204357)) (node (lf 12550774955) (lf 1026922976333217820) (lf 12550774955) (lf 12550774955)) (node (lf 114912455598217) (lf 7896071256936496496698) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859763) (lf 1103486373316771876) (lf 1859763) (lf 1859763))) (node (node (lf 385031) (lf 1116998268757737483) (lf 999900283486847014) (lf 385031)) (node (lf 12550824099) (lf 8043600165833586163756) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653364884) (lf 8043735284817523802176) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105537) (lf 7305631303900850290696) (lf 2105537) (lf 2105537))) (node (node (lf 84122774184073) (lf 963864888458526764) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276715) (lf 7084369478396991160372) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701915) (lf 1117009263874179148) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 6125012663782550487052) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 125354526933068) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 9150611980239078457396) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 8486529217773582450784) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211615) (lf 6493992585651732906004) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630683653) (lf 981879282806915083) (lf 7453277327278972731424) (lf 4630683653)) (node (lf 103915728511147) (lf 1117002666804314140) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 981886979388571706) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 1103503966308384816) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 981901273039798283) (lf 855785096081817648) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 7822284272944942678060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 8412724209487914467392) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326217) (lf 7231889363602151653384) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 1035926880543096884) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 9150422829054728552500) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070935) (lf 1117018059967332428) (lf 14967070935) (lf 14967070935)) (node (lf 3424567) (lf 7231862344203410636812) (lf 3424567) (lf 3424567))) (node (node (lf 11611185315) (lf 1008926173499752538) (lf 11611185315) (lf 11611185315)) (node (lf 117111478853765) (lf 864791189114060854) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498697) (lf 1103473177297993736) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 7674755343157132083220) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 1026919677798285319) (lf 882793494874718240) (lf 1122313)) (node (lf 3154468903) (lf 981902372551442460) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 8486466146488078221370) (lf 53331750412361) (lf 53331750412361)) (node (lf 140754200477940) (lf 134704133898320) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10182981046450943836164) (lf 1026943867054456839) (lf 891820490707484740) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 963864884029259820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967241) (lf 1144024264971223112) (lf 8120967241) (lf 8120967241)) (node (lf 3326229) (lf 7231979435594699227144) (lf 3326229) (lf 3326229))) (node (node (lf 1279039888305635340) (lf 900822190256619578) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551866551) (lf 8265042163909842763828) (lf 140200551866551) (lf 140200551866551)) (node (lf 1013431976714698912) (lf 8486511196778003169364) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195205) (lf 792710507210866700) (lf 3195205) (lf 3195205))) (node (node (lf 56628540137507) (lf 981879282806915100) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007083520195) (lf 981884780365316150) (lf 127007083520195) (lf 127007083520195)) (node (lf 630829) (lf 1103478675661520916) (lf 630829) (lf 630829)) (node (lf 3506553) (lf 7231889371298733047830) (lf 3506553) (lf 3506553)))) (node (node (node (lf 15944059559941) (lf 102259682131975) (lf 7674638258362913259556) (lf 15944059559941)) (node (lf 12953460909) (lf 1144039658134208540) (lf 12953460909) (lf 12953460909)) (node (lf 14295916739) (lf 7896107289032050409536) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884026638398) (lf 6051207670890045292552) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1252030384766599174) (lf 10201169948) (lf 891817186803892286) (lf 1252030384766599174)) (node (lf 16711622837) (lf 9150548925446248644652) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439179) (lf 8486484168583169130568) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522845) (lf 5682263784414951669772) (lf 3522845) (lf 3522845))) (node (node (lf 53328528777233) (lf 1026926278358106176) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933595545760) (lf 8486457135990288580660) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 8486529212276024311894) (lf 1876069) (lf 1876069)) (node (lf 3260753) (lf 999876090070286348) (lf 3260753) (lf 3260753))) (node (node (lf 11879637129) (lf 864791188308672540) (lf 11879637129) (lf 11879637129)) (node (lf 7047028807) (lf 9371909859828724056118) (lf 7047028807) (lf 7047028807)) (node (lf 140753461969072) (lf 1103473178505953306) (lf 140753461969072) (lf 140753461969072)) (node (lf 102264782405643) (lf 828750302701420570) (lf 102264782405643) (lf 102264782405643)))))) (node (node (node (node (node (lf 155653) (lf 136349643374603) (lf 6272631660065350516762) (lf 155653)) (node (lf 12416589961) (lf 981884780365135900) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 8412724203990356328502) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 1103472079396962336) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 1026922976333217803) (lf 7305766427282834440228) (lf 81000834017446539126980612)) (node (lf 3557187603) (lf 7896017206044386557996) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 9150485886046581620800) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708850118846) (lf 7453160220494521352200) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 100615582834835) (lf 125354526933020) (lf 7674737355146901635140) (lf 100615582834835)) (node (lf 9150449853405433594008) (lf 8412724198492798189612) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 999920078253867162) (lf 9371954905720602493000) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195173) (lf 6493920523659648335884) (lf 3195173) (lf 3195173))) (node (node (lf 10625756967207516209168) (lf 954873082366558280) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 4765294659) (lf 8486466143189543338036) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 9372062999808240975958) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490133) (lf 7010438369321756573716) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 136347495137291) (lf 6493992592248802672672) (lf 1597603)) (node (lf 26941055131661) (lf 954868679756480540) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362699776136) (lf 900822185156345914) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007253) (lf 1103478676869480486) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 963880277192015879) (lf 936839988938145830) (lf 3288473613)) (node (lf 169328347856932) (lf 7084387488397454164012) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376054855) (lf 9371900858127027437632) (lf 6376054855) (lf 6376054855)) (node (lf 3252619) (lf 6272631650169745866760) (lf 3252619) (lf 3252619))) (node (node (lf 88520954912905) (lf 1144008873553674284) (lf 88520954912905) (lf 88520954912905)) (node (lf 855787295844155546) (lf 8264961099116549947444) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364451407) (lf 1117010363385823308) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 7305604284502109274124) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 1008922874964869204) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 7379535399074901999670) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214755541699262988326) (lf 9372063005305799114848) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375457) (lf 828759098391920660) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221568645) (lf 1144008871808172043) (lf 891813892027105312) (lf 13221568645)) (node (lf 103915728511141) (lf 123151745384476) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465227) (lf 1144016568389828666) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 134704134553680) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 1117009263874179083) (lf 7231979457584931782704) (lf 12013707411)) (node (lf 11437260579116744491030) (lf 9150449846254446313516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108003719927611542) (lf 9150611986836148224064) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326221) (lf 7231916385199915925512) (lf 3326221) (lf 3326221))) (node (node (lf 12550627475) (lf 900819991233364022) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956079) (lf 7896071253637961613364) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510338129) (lf 8043744303011894837332) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 7305658327697637818380) (lf 3440955) (lf 3440955))) (node (node (lf 12148121765) (lf 1035951069798908000) (lf 12148121765) (lf 12148121765)) (node (lf 1026930679425286276) (lf 9150449851752004452406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621361843598295112) (lf 1103490769484300296) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3342703) (lf 828750302432985110) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1188989885118226438) (lf 837769590141796363) (lf 828753601907441700) (lf 1188989885118226438)) (node (lf 7449600047) (lf 1144031961552699420) (lf 7449600047) (lf 7449600047)) (node (lf 15101206729) (lf 9371927876426256826426) (lf 15101206729) (lf 15101206729)) (node (lf 2105589) (lf 6051162634893771505672) (lf 2105589) (lf 2105589))) (node (node (lf 99516071190661) (lf 1035953265466703883) (lf 999907981276201030) (lf 99516071190661)) (node (lf 12416639157) (lf 1116987273641558060) (lf 12416639157) (lf 12416639157)) (node (lf 1549304248956272712) (lf 8486457146985404858440) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3293463) (lf 7305793433487435923464) (lf 3293463) (lf 3293463))) (node (node (lf 1564833) (lf 1008908581313708090) (lf 1564833) (lf 1564833)) (node (lf 35738356162593) (lf 963869282075770932) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 9371972926716181774420) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 999900281742016524) (lf 3227975) (lf 3227975))) (node (node (lf 10847144912193109417990) (lf 819754091852234780) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035945575462789314) (lf 1144014369366573110) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1958119) (lf 134700107366420) (lf 1958119) (lf 1958119)) (node (lf 3359103) (lf 7453277321781414592534) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 100059182235655) (lf 7674584209669826576410) (lf 155659)) (node (lf 101166882275464) (lf 1144014369366392860) (lf 101166882275464) (lf 101166882275464)) (node (lf 7047094345) (lf 8486529194683838267446) (lf 7047094345) (lf 7047094345)) (node (lf 2007267) (lf 1103486373048336416) (lf 2007267) (lf 2007267))) (node (node (lf 1409165) (lf 105558217064459) (lf 828755801064947750) (lf 1409165)) (node (lf 12282405043) (lf 9150395803058917769260) (lf 12282405043) (lf 12282405043)) (node (lf 5704933397) (lf 981890277923455040) (lf 5704933397) (lf 5704933397)) (node (lf 2105599) (lf 6051225685288554807304) (lf 2105599) (lf 2105599))) (node (node (lf 118209782161559) (lf 810742501127651372) (lf 999906876395864132) (lf 118209782161559)) (node (lf 1414164371814629418) (lf 8486529189186280128556) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305051) (lf 9371981927318366765128) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 7305577262904345001996) (lf 3227943) (lf 3227943))) (node (node (lf 15101075617) (lf 1026930676404617288) (lf 15101075617) (lf 15101075617)) (node (lf 6644392003) (lf 9150566944242804670516) (lf 6644392003) (lf 6644392003)) (node (lf 134155788370116) (lf 9371954915616207143002) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293529) (lf 7305604288900155785236) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1409359877) (lf 837764092583575563) (lf 747685506053357600) (lf 1409359877)) (node (lf 3020251149) (lf 1144019866924613660) (lf 3020251149) (lf 3020251149)) (node (lf 12175202411205714526218) (lf 8265042167208377647162) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147495) (lf 1103503965637296166) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 117653516156939) (lf 855785095679164458) (lf 5435957257)) (node (lf 103915996995749) (lf 8043618180232095678508) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641470487) (lf 8486466149786613104704) (lf 52232641470487) (lf 52232641470487)) (node (lf 3547567) (lf 7453223270889304653832) (lf 3547567) (lf 3547567))) (node (node (lf 6789122479188201341064) (lf 900818891721736244) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107381) (lf 7084387492795500675124) (lf 12685107381) (lf 12685107381)) (node (lf 123710025195735) (lf 1117012562409111628) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391797) (lf 828750301761896460) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 1144030863786229844) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 8043618185729653817398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 9372063008604333998182) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539297) (lf 999900282278887444) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074183301) (lf 98961147199495) (lf 101165808025632) (lf 11074183301)) (node (lf 846773498580123788) (lf 139646433067036) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5302214727) (lf 8412670162993851039802) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 1103489673596534846) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 1117010363385823243) (lf 7674755358550294872112) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 7896107278036934131756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120885333) (lf 954873077803089992) (lf 8120885333) (lf 8120885333)) (node (lf 3260687) (lf 792708308187611144) (lf 3260687) (lf 3260687))) (node (node (lf 119859250946194) (lf 981884784526180406) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115691405495) (lf 8486367063997741006900) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457250336) (lf 9150548947436481200212) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375425) (lf 6494019602851450667020) (lf 3375425) (lf 3375425))) (node (node (lf 15369412773) (lf 1117018062114979940) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 8043681236124437119030) (lf 1630279) (lf 1630279)) (node (lf 15235375275) (lf 1103475376589717516) (lf 15235375275) (lf 15235375275)) (node (lf 3424627) (lf 7231862349700968775702) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13490135177) (lf 954863182198259723) (lf 7453250307880231714852) (lf 13490135177)) (node (lf 11215908654132681342992) (lf 1144034160575987740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 9371954898024021098554) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 7305541231908302716936) (lf 2007229) (lf 2007229))) (node (node (lf 810731505810817156) (lf 1144050653250650123) (lf 122058139566174) (lf 810731505810817156)) (node (lf 136902151184567) (lf 8265096202707324796972) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 8265105225299742343240) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 7453376393276635529224) (lf 3244315) (lf 3244315))) (node (node (lf 1826971) (lf 1144016570135068730) (lf 1826971) (lf 1826971)) (node (lf 175926222913568) (lf 1035926877187440692) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 8412697199984778100822) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 8191210129628363997196) (lf 3162443) (lf 3162443))) (node (node (lf 15503646887) (lf 954862082686615580) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 8412670160794827784246) (lf 44535120453701) (lf 44535120453701)) (node (lf 17248936145) (lf 1103478675795738646) (lf 17248936145) (lf 17248936145)) (node (lf 3506559) (lf 8191210135125922136086) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548883) (lf 5100503051) (lf 855785094605422618) (lf 548883)) (node (lf 10994520702000933650442) (lf 954865381221548060) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912455614661) (lf 7379562422871689527354) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023635) (lf 134700912672800) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 1008911876090232839) (lf 891813892429758502) (lf 647185)) (node (lf 12550856883) (lf 7379517379178834346028) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1116998268757835840) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018081) (lf 6051252706886319079432) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429905047) (lf 900814493675225132) (lf 14429905047) (lf 14429905047)) (node (lf 105016045559979) (lf 9371981911925203976236) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 1008922871206674508) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 666609717644263436) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 116558433779788) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 9150593965840568942644) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 9150621008329054142554) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 7010483405318030360596) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 94563100622859) (lf 765699904562872352) (lf 2483134469)) (node (lf 3020201997) (lf 1008916274136809500) (lf 3020201997) (lf 3020201997)) (node (lf 5436448843) (lf 9371846811632964010042) (lf 5436448843) (lf 5436448843)) (node (lf 8523800663) (lf 134702523875376) (lf 8523800663) (lf 8523800663))) (node (node (lf 1204243) (lf 126450682920971) (lf 7674701312056231444522) (lf 1204243)) (node (lf 103915996881045) (lf 9371783753541599313964) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 8412697187890150195264) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 8191102041038283653128) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635278472) (lf 981883685014552628) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058221) (lf 7896044232040197341236) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1117015860944044108) (lf 15101321431) (lf 15101321431)) (node (lf 3522869) (lf 6493992581253686394892) (lf 3522869) (lf 3522869))) (node (node (lf 55528894275589) (lf 1035945572240769110) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571876035) (lf 9150422830154240180278) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 1103466580228128776) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457383) (lf 7453367392674450538516) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 981883680853491723) (lf 855771897110446112) (lf 188423)) (node (lf 3288719399) (lf 1026937269984591900) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 8043744288718243676218) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 1103503967650562116) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465157) (lf 1026940568519524363) (lf 936853188446388286) (lf 29139004465157)) (node (lf 135801968320663) (lf 9150485875051465343020) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510256201) (lf 1026930672914759752) (lf 6510256201) (lf 6510256201)) (node (lf 3195157) (lf 936849886690279432) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 1116992773347541046) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117047) (lf 7822320306140008218676) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709890896033) (lf 9150566961834990714964) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522881) (lf 765688909446594572) (lf 3522881) (lf 3522881))) (node (node (lf 125906229436549) (lf 819749693805658140) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 9371846809433940754486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15168258218) (lf 1103472078591655956) (lf 15168258218) (lf 15168258218)) (node (lf 3408249) (lf 828753600967917590) (lf 3408249) (lf 3408249)))) (node (node (node (lf 352267) (lf 1116992771199516683) (lf 7010555471708161441828) (lf 352267)) (node (lf 1369129474381414416) (lf 1144037459110920220) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6107586627) (lf 9372062984415078187066) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640414) (lf 828743704423596040) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954862087049461892) (lf 102264782405660) (lf 882809987549134910) (lf 954862087049461892)) (node (lf 12953526453) (lf 8265105209906579554348) (lf 12953526453) (lf 12953526453)) (node (lf 1558295504352788506) (lf 9371909869724328706120) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391773) (lf 936823496263729160) (lf 3391773) (lf 3391773))) (node (node (lf 999903581619568790) (lf 963875883574804544) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 106115557171361) (lf 8043735278220454035508) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 8486511197877514797142) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 891789699013197836) (lf 3178833) (lf 3178833))) (node (node (lf 12416508069) (lf 1116991671687872540) (lf 12416508069) (lf 12416508069)) (node (lf 5436416071) (lf 8412679167994082541622) (lf 5436416071) (lf 5436416071)) (node (lf 17181819088) (lf 1103490770423824406) (lf 17181819088) (lf 17181819088)) (node (lf 98966247473159) (lf 6125039693076896153626) (lf 98966247473159) (lf 98966247473159))))) (node (node (node (node (lf 1335429) (lf 119852807454731) (lf 8191210137324945391642) (lf 1335429)) (node (lf 12550758563) (lf 1116994970222805020) (lf 12550758563) (lf 12550758563)) (node (lf 114362699792580) (lf 8265006138411358617658) (lf 114362699792580) (lf 114362699792580)) (node (lf 1728691) (lf 1103489671851704356) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 1144019866924613643) (lf 101166210678822) (lf 647215)) (node (lf 12550824083) (lf 8264961094718503436332) (lf 12550824083) (lf 12550824083)) (node (lf 1098995421161226388) (lf 8265096213702441074752) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248821441) (lf 7453205256490795139080) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094462613) (lf 981879286968041516) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911211163) (lf 7379517383576880857140) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 1144030862041055308) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326251) (lf 6272586616372495335436) (lf 3326251) (lf 3326251))) (node (node (lf 11476967587) (lf 126454038577228) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 9371972909123995729972) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 9150612004428334268512) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244383) (lf 828752501322055700) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630814725) (lf 1008900880973791243) (lf 7674638256163890004000) (lf 4630814725)) (node (lf 97318390292621) (lf 1144024264971190300) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996941) (lf 1008908577555447866) (lf 5167996941) (lf 5167996941)) (node (lf 7986667575) (lf 134701986414640) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 1008922871206674439) (lf 882806693846089776) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 7896071249239915102252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 8486511185782886891584) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 7453250292487068925960) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 1116991673835913268) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244527) (lf 9371783757939645825076) (lf 35738356244527) (lf 35738356244527)) (node (lf 17114587355) (lf 1144039658134208588) (lf 17114587355) (lf 17114587355)) (node (lf 3473719) (lf 738667311682322444) (lf 3473719) (lf 3473719))) (node (node (lf 12148056227) (lf 1026940572009267290) (lf 12148056227) (lf 12148056227)) (node (lf 125907571875973) (lf 7822284278442500816950) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 1103478674856214536) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342697) (lf 7010456384819777716246) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1188959098322862084) (lf 1026919677798285323) (lf 7674737335355692335136) (lf 1188959098322862084)) (node (lf 4228243499) (lf 1008923970718318620) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 9150548933142830039098) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315284664) (lf 134705073422430) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981059645083369476) (lf 1026943867054456843) (lf 909834889216999492) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 981879282807177260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449786155080) (lf 7896161336625625464904) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3162391) (lf 7305766411889671651336) (lf 3162391) (lf 3162391))) (node (node (lf 1279038238836817932) (lf 102264782553146) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325179) (lf 8412616116499787612212) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564941984) (lf 9150593983432754987092) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227973) (lf 855785093665898508) (lf 3227973) (lf 3227973))) (node (node (lf 56628540203047) (lf 1008900880973791260) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 1008906378532192310) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 134702523645972) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 7453250300183650320406) (lf 3539321) (lf 3539321)))) (node (node (node (lf 24740957921293) (lf 102259682131979) (lf 792723701350400036) (lf 24740957921293)) (node (lf 1581233) (lf 1144050653250650140) (lf 1581233) (lf 1581233)) (node (lf 14295916691) (lf 8043681241621995257920) (lf 14295916691) (lf 14295916691)) (node (lf 14093884494345342271550) (lf 6272568599774962565128) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1252047976952643590) (lf 116558433779740) (lf 909831585313407038) (lf 1252047976952643590)) (node (lf 136901614280857) (lf 8265123224305089069100) (lf 136901614280857) (lf 136901614280857)) (node (lf 121510733373595) (lf 9371927884122838220872) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178785) (lf 5903624713299868942348) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 1035933477612863552) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 9150539922645040398388) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047258211) (lf 9150611998930776129622) (lf 7047258211) (lf 7047258211)) (node (lf 3342673) (lf 1071933684510949388) (lf 3342673) (lf 3342673))) (node (node (lf 12416508041) (lf 900819985864507420) (lf 12416508041) (lf 12416508041)) (node (lf 4899528713) (lf 8265123229802647207990) (lf 4899528713) (lf 4899528713)) (node (lf 17181573296) (lf 1103478676064174106) (lf 17181573296) (lf 17181573296)) (node (lf 105563317338123) (lf 7010483408616565243930) (lf 105563317338123) (lf 105563317338123)))))) (node (node (node (node (node (lf 286725) (lf 139648178307083) (lf 828752501724708890) (lf 286725)) (node (lf 101166882275492) (lf 1008906378532012060) (lf 101166882275492) (lf 101166882275492)) (node (lf 7047028805) (lf 8486511180285328752694) (lf 7047028805) (lf 7047028805)) (node (lf 679987) (lf 1103473178908606496) (lf 679987) (lf 679987))) (node (node (lf 11543879812) (lf 1116994970222805003) (lf 7453340379872779288612) (lf 11543879812)) (node (lf 3959873587) (lf 8043591158634331406380) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 9371846814931498893376) (lf 14698569875) (lf 14698569875)) (node (lf 1153061708849987774) (lf 7674521149379438624776) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 118207768879251) (lf 126454038577180) (lf 891820485338775620) (lf 118207768879251)) (node (lf 1531963) (lf 8486511174787770613804) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 8486529204579442917448) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309861) (lf 828743704692031500) (lf 3309861) (lf 3309861))) (node (node (lf 1297089473536073744) (lf 963880281621315656) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 5033730115) (lf 9150548929844295155764) (lf 5033730115) (lf 5033730115)) (node (lf 6778560549) (lf 8412724223781565628506) (lf 6778560549) (lf 6778560549)) (node (lf 3539285) (lf 6125012668180596998164) (lf 3539285) (lf 3539285)))) (node (node (node (lf 106663500726404) (lf 139646432673803) (lf 828752502127362080) (lf 106663500726404)) (node (lf 3288703019) (lf 1008911876090232860) (lf 3288703019) (lf 3288703019)) (node (lf 1663051) (lf 7822320309438543102010) (lf 1663051) (lf 1663051)) (node (lf 2007221) (lf 134702523793446) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 963880277192015883) (lf 7231916403891613597738) (lf 5435957261)) (node (lf 169328347856916) (lf 7379535393577343860780) (lf 169328347856916) (lf 169328347856916)) (node (lf 7986733143) (lf 8043744292016778559552) (lf 7986733143) (lf 7986733143)) (node (lf 3260675) (lf 6493992579054663139336) (lf 3260675) (lf 3260675))) (node (node (lf 101715631349909) (lf 819754098428919860) (lf 101715631349909) (lf 101715631349909)) (node (lf 846779546229620890) (lf 8412535051706494795828) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364418639) (lf 1144031961552699468) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260721) (lf 7453178237092054122508) (lf 3260721) (lf 3260721))) (node (node (lf 15235080355) (lf 1026937273474383956) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 837769591349788726) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 9150621013826612281444) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408225) (lf 855785094202769428) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 819754091852234763) (lf 909828290536620064) (lf 10000375941)) (node (lf 97318390243469) (lf 125351037075484) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 7896161328929044070458) (lf 5436465223) (lf 5436465223)) (node (lf 17114783975) (lf 134705074077790) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 1144030862041055243) (lf 7674701315354766327856) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 9371810775139363586092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553853078) (lf 9371972915721065496640) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162383) (lf 7305703361494888349704) (lf 3162383) (lf 3162383))) (node (node (lf 14698111123) (lf 100065759297590) (lf 14698111123) (lf 14698111123)) (node (lf 34638576148527) (lf 8043645206227906461748) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338081) (lf 8265105231896812109908) (lf 6510338081) (lf 6510338081)) (node (lf 3506491) (lf 7453232280287582666764) (lf 3506491) (lf 3506491))) (node (node (lf 11611185285) (lf 1117015863091724384) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 900819986133090358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040878283) (lf 1103503963624030216) (lf 16040878283) (lf 16040878283)) (node (lf 3482023) (lf 6272631657866327261206) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10268778629) (lf 864791188308672523) (lf 6494019616045590200356) (lf 10268778629)) (node (lf 1450033) (lf 1008926169741606940) (lf 1450033) (lf 1450033)) (node (lf 15034097864) (lf 8412724206189379584058) (lf 15034097864) (lf 15034097864)) (node (lf 2105565) (lf 6272523563778688778248) (lf 2105565) (lf 2105565))) (node (node (lf 117108257235077) (lf 1117018059967332359) (lf 108864000032838) (lf 117108257235077)) (node (lf 101717107974297) (lf 1144008871808434220) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549304248956256328) (lf 9150539933640156676168) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3326231) (lf 7453367386077380771848) (lf 3326231) (lf 3326231))) (node (node (lf 1826977) (lf 1026922979823222842) (lf 1826977) (lf 1826977)) (node (lf 175926223028272) (lf 981883680853688372) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 9371981933915436531796) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 101164465848332) (lf 3260743) (lf 3260743))) (node (node (lf 88859811120685952352403462) (lf 864790088797028380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126458200129735) (lf 7896161326730020814902) (lf 126458200129735) (lf 126458200129735)) (node (lf 2089199) (lf 1103469879702585366) (lf 2089199) (lf 2089199)) (node (lf 3383707) (lf 792716004769005590) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 100059182235659) (lf 828753601236353050) (lf 286731)) (node (lf 101166882259080) (lf 864793387331960860) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436416009) (lf 9150611981338590085174) (lf 5436416009) (lf 5436416009)) (node (lf 2007251) (lf 1103489671583268896) (lf 2007251) (lf 2007251))) (node (node (lf 11543879812) (lf 954868679756480523) (lf 828759099599880230) (lf 11543879812)) (node (lf 12550840499) (lf 9371756731943835041836) (lf 12550840499) (lf 12550840499)) (node (lf 5704818709) (lf 1008911876090331200) (lf 5704818709) (lf 5704818709)) (node (lf 17249067233) (lf 6493947543058389352456) (lf 17249067233) (lf 17249067233))) (node (node (lf 12282159251) (lf 819749700382408748) (lf 936857581124190278) (lf 12282159251)) (node (lf 1414164371814629402) (lf 9150611975841031946284) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853205) (lf 9372062992111659581512) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 7453151215494289850380) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454617) (lf 1035937875659374664) (lf 123708011454617) (lf 123708011454617)) (node (lf 13356277955) (lf 9371927873127721943092) (lf 13356277955) (lf 13356277955)) (node (lf 134155788370084) (lf 8486529214475047567450) (lf 134155788370084) (lf 134155788370084)) (node (lf 3342681) (lf 6051252713483388846100) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483101701) (lf 864785690750451723) (lf 828755800662294560) (lf 2483101701)) (node (lf 26941055082509) (lf 109956263641116) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 8412616119798322495546) (lf 14698504387) (lf 14698504387)) (node (lf 8121147479) (lf 134701315325990) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 119852807847947) (lf 999900283755282474) (lf 3288604689)) (node (lf 99517816152213) (lf 8264979109117012951084) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 9150548936441364922432) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 7674584199774221926408) (lf 3383707) (lf 3383707))) (node (node (lf 720660063086346376) (lf 98966247669812) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685107373) (lf 7379535397975390371892) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862875) (lf 1144034160575987788) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424565) (lf 7010483400919983849484) (lf 3424565) (lf 3424565))) (node (node (lf 55528894275619) (lf 981902376712224854) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 8264979114614571089974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846534) (lf 1103458883646619656) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391845) (lf 101165002719252) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 98961147199499) (lf 7453340377673756033056) (lf 13221666949)) (node (lf 846771849111306380) (lf 963886874261880860) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989323) (lf 8486457139288823463994) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 1103503967247908926) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1144031961552699403) (lf 8191291214212866113584) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 8043681230626878980140) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510272585) (lf 963880277192048712) (lf 6510272585) (lf 6510272585)) (node (lf 3293455) (lf 855785093397463048) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 1008906382290452534) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 9150449850652492824628) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212113) (lf 9371909876321398472788) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408193) (lf 828755799320117260) (lf 3408193) (lf 3408193))) (node (node (lf 15369281669) (lf 1144039659879252068) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 8265042165009354391606) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973761226) (lf 134702523580428) (lf 15973761226) (lf 15973761226)) (node (lf 3539315) (lf 7453223278585886048278) (lf 3539315) (lf 3539315)))) (node (node (node (lf 109961364447364) (lf 981884780365135883) (lf 7674611236765148987428) (lf 109961364447364)) (node (lf 1369121227842879504) (lf 1026943867054456860) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5704933443) (lf 8486529196882861523002) (lf 5704933443) (lf 5704933443)) (node (lf 1810621) (lf 630578721601978376) (lf 1810621) (lf 1810621))) (node (node (lf 954846693886673028) (lf 94568200896540) (lf 130854232637544) (lf 954846693886673028)) (node (lf 12416639129) (lf 8412670155297269645356) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224275530) (lf 8412679177889687191624) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277083) (lf 7674737322161552801800) (lf 3277083) (lf 3277083))) (node (node (lf 1564823) (lf 900825488791502912) (lf 1564823) (lf 1564823)) (node (lf 106115691421881) (lf 1116991671688069172) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 9150566962934502342742) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 855760901994168332) (lf 3195211) (lf 3195211))) (node (node (lf 127005875298467) (lf 981883680853491740) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 9150539923744552026166) (lf 4899528773) (lf 4899528773)) (node (lf 17248936113) (lf 134702523662358) (lf 17248936113) (lf 17248936113)) (node (lf 3539327) (lf 855766399552307222) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548899) (lf 116553869918219) (lf 891813891624452122) (lf 548899)) (node (lf 102815948431523) (lf 963872580610506780) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 864793388137316410) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023603) (lf 1103473179177041956) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 1008911876090232843) (lf 909828290939273254) (lf 385035)) (node (lf 12282388643) (lf 819749695282135084) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 1144019866924712000) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018049) (lf 6272613635771236352008) (lf 17249018049) (lf 17249018049))) (node (node (lf 963870386017198226) (lf 94568201158700) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 103916399648939) (lf 9372062976718496792620) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690034775) (lf 1026937269984591948) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 8781316788803793485836) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 117657945423948) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 9371954894725486215220) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616163) (lf 9371981937213971415130) (lf 61029942616163) (lf 61029942616163)) (node (lf 3490139) (lf 7305631310497920057364) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 954857684640038923) (lf 828759099197227040) (lf 4630618117)) (node (lf 11068262641749675245580) (lf 1026930672914726940) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 954865381221695546) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800631) (lf 1103486374122078256) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 136347495530507) (lf 855777394668585002) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 7379562415175108132908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 9150566950839874437184) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 6494019600652427411464) (lf 3260681) (lf 3260681))) (node (node (lf 828750302635262088) (lf 1008905282778824756) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 864795044787683500) (lf 8264979113515059462196) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 17114603743) (lf 1144037459110920268) (lf 17114603743) (lf 17114603743)) (node (lf 3359031) (lf 828752500785184780) (lf 3359031) (lf 3359031))) (node (node (lf 10773132750418740527108) (lf 1117010365533585494) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182403) (lf 9371783759039157452854) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720617126) (lf 1103469878763061256) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3228009) (lf 7674728321559367811092) (lf 3228009) (lf 3228009)))) (node (node (node (lf 319495) (lf 1008905279020367879) (lf 7305793446681575456800) (lf 319495)) (node (lf 4228259887) (lf 1035944469373550620) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 8265105217603160948794) (lf 7449862223) (lf 7449862223)) (node (lf 8121147497) (lf 134703328591940) (lf 8121147497) (lf 8121147497))) (node (node (lf 46732801187861) (lf 1117012562409111563) (lf 999903583229689918) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 9371846803936382615596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967253) (lf 1035937872303718472) (lf 8120967253) (lf 8120967253)) (node (lf 3227925) (lf 101164197412872) (lf 3227925) (lf 3227925))) (node (node (lf 10477894764999764770828) (lf 1144014371111813174) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17114341567) (lf 7896107282434980642868) (lf 17114341567) (lf 17114341567)) (node (lf 141302345375905) (lf 9371927890719907987540) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 7010555458514021908492) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 900814488306286620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 954863182198439990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 827469) (lf 1103473178103300116) (lf 827469) (lf 827469)) (node (lf 3424633) (lf 6494019608349008805910) (lf 3424633) (lf 3424633)))) (node (node (node (lf 614411) (lf 1144014369366392843) (lf 7231916400593078714404) (lf 614411)) (node (lf 12953460909) (lf 1035953265466703900) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 900825483691229248) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640382) (lf 7010429355525432049672) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954862087250813060) (lf 105563317338140) (lf 7674737351848366751806) (lf 954862087250813060)) (node (lf 106115288703129) (lf 8412679162496524402732) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765570287405265141786) (lf 8265123239698251857992) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440925) (lf 999873891047030792) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 981890282084319296) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 8265096207105371308084) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859779) (lf 9150593984532266614870) (lf 1859779) (lf 1859779)) (node (lf 3211601) (lf 8781541968785162420236) (lf 3211601) (lf 3211601))) (node (node (lf 11208532105) (lf 1144013269854748700) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 8486466144289054965814) (lf 57729796874311) (lf 57729796874311)) (node (lf 17181819056) (lf 1103503964563554326) (lf 17181819056) (lf 17181819056)) (node (lf 98966247473163) (lf 6272613645666841002010) (lf 98966247473163) (lf 98966247473163))))) (node (node (node (node (lf 1597573) (lf 123151744991243) (lf 855768598575562778) (lf 1597573)) (node (lf 102266125508770) (lf 1144016568389681180) (lf 102266125508770) (lf 102266125508770)) (node (lf 936859236700815496) (lf 8412580091001303466042) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108019663920054450) (lf 1103492970386636836) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9961593105863934033926) (lf 109956263641095) (lf 1071957877524906022) (lf 9961593105863934033926)) (node (lf 6863008549520194945170) (lf 8412535047308448284716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002017000365523092) (lf 8412670166292385923136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 7674566185375712411656) (lf 3187075) (lf 3187075))) (node (node (lf 88520954929289) (lf 1008900884732313644) (lf 88520954929289) (lf 88520954929289)) (node (lf 102816351084699) (lf 819754093328646196) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701903) (lf 1008923970718318668) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457325) (lf 828747003226963980) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 136349643374668) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 9371981916323250487348) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 9371972933313251541088) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277151) (lf 7010501419716539875348) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 1026915279751708683) (lf 792721502327144480) (lf 9463472261)) (node (lf 103915460059301) (lf 116553870311452) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 1026922976333365306) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114800375) (lf 134702926594110) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570224147) (lf 1008922871206674443) (lf 936849889374634032) (lf 5570224147)) (node (lf 9002857885867424645268) (lf 8043645201829859950636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951430) (lf 9150593972437638709312) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195149) (lf 7674611221371986198536) (lf 3195149) (lf 3195149))) (node (node (lf 10404224881745549475850) (lf 1144013271600185396) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 69823350956091) (lf 7379562419573154644020) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587351) (lf 1117019159478976588) (lf 17114587351) (lf 17114587351)) (node (lf 3522871) (lf 6272640659568023879692) (lf 3522871) (lf 3522871))) (node (node (lf 15369281699) (lf 1117012564556841050) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 7896071254737473241142) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 134702523547656) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244399) (lf 693636812966674454) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9740205138888510980100) (lf 1116991671687872523) (lf 891800694129475616) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 1026938369496236060) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 9371909862027747311674) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058410315284664) (lf 5460866824533992112136) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516071190675) (lf 1117015860944044039) (lf 936856486981271620) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 1008900880974053420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054145634376) (lf 8043735289215570313288) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3211543) (lf 7674701293364533772296) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305586188) (lf 954865385785163834) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 17114325175) (lf 9150485879449511854132) (lf 17114325175) (lf 17114325175)) (node (lf 9445746397716005126304) (lf 9371954912317672259668) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260741) (lf 882806691430170636) (lf 3260741) (lf 3260741))) (node (node (lf 10846928735012479320070) (lf 1026915279751708700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023044291) (lf 1026920777310109750) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438291535) (lf 1103486372243030036) (lf 69826438291535) (lf 69826438291535)) (node (lf 3187075) (lf 7674611229068567592982) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217805837) (lf 954865381221548043) (lf 855785095276511268) (lf 42334217805837)) (node (lf 1466419) (lf 7379508371979579588652) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 8265042170506912530496) (lf 14698602707) (lf 14698602707)) (node (lf 141304358953199) (lf 6493929528659879837704) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1252047979033059334) (lf 117657945423900) (lf 8191291221909447508030) (lf 1252047979033059334)) (node (lf 12953526425) (lf 8412697176895033917484) (lf 12953526425) (lf 12953526425)) (node (lf 122610245066955) (lf 8412724213885960978504) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 6051198665889813790732) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293649) (lf 1116998270905679936) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933327044768) (lf 9371900851529957670964) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806309) (lf 9371972927815693402198) (lf 6778806309) (lf 6778806309)) (node (lf 3375445) (lf 5682272796012252938260) (lf 3375445) (lf 3375445))) (node (node (lf 12416589989) (lf 100060658843676) (lf 12416589989) (lf 12416589989)) (node (lf 57729259986953) (lf 8412697182392592056374) (lf 57729259986953) (lf 57729259986953)) (node (lf 974947) (lf 134702523695130) (lf 974947) (lf 974947)) (node (lf 10201169931) (lf 7231844337501482516506) (lf 10201169931) (lf 10201169931)))))) (node (node (node (node (node (lf 548869) (lf 94560953008139) (lf 7231862351899992031258) (lf 548869)) (node (lf 96768164659336) (lf 1026920777309929500) (lf 96768164659336) (lf 96768164659336)) (node (lf 4899512329) (lf 9150593966940080570422) (lf 4899512329) (lf 4899512329)) (node (lf 1666396739890462770) (lf 1103478676466827296) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1155204) (lf 1144016568389681163) (lf 7674701308757696561188) (lf 1155204)) (node (lf 3691405347) (lf 8264952087519248678956) (lf 3691405347) (lf 3691405347)) (node (lf 8043744303020015894674) (lf 954868679756578880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153061708313116862) (lf 675614717875765256) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 12282175639) (lf 136349643374620) (lf 909834883848290372) (lf 12282175639)) (node (lf 34638576050203) (lf 9150593961442522431532) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 9150611991234194735176) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162407) (lf 7010429357724455305228) (lf 3162407) (lf 3162407))) (node (node (lf 12953329817) (lf 981894680130830408) (lf 12953329817) (lf 12953329817)) (node (lf 5033746499) (lf 8265123228703135580212) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 8486511200076538052698) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178841) (lf 828747003763834900) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1089541) (lf 810742494416699403) (lf 7453223284083444187168) (lf 1089541)) (node (lf 24741897609229) (lf 1026926274868150300) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081294923) (lf 7896107285733515526202) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023543) (lf 1103486373450989606) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 1144024264971190283) (lf 7674638261661448142890) (lf 2214731785)) (node (lf 1387137825643986964) (lf 837764093791649836) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376054807) (lf 8265105220901695832128) (lf 6376054807) (lf 6376054807)) (node (lf 3318163) (lf 7010501413119470108680) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 837768496938434612) (lf 101715094446217) (lf 101715094446217)) (node (lf 855786745484361882) (lf 9150404814656219037748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913153249393756520526) (lf 1008926169741606988) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3309873) (lf 693631315408535564) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 1035944472729141332) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 7822257256844736544822) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 9371981942711529554020) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 891813891221798932) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 837768490630152203) (lf 936849888300892192) (lf 11074117765)) (node (lf 846773498580123812) (lf 126450682920988) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6376005711) (lf 8043735281518988918842) (lf 6376005711) (lf 6376005711)) (node (lf 17114783959) (lf 16443179112) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013723795) (lf 1008923970718318603) (lf 855780693203468336) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 900814488574951468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510272597) (lf 9371981922920320254016) (lf 6510272597) (lf 6510272597)) (node (lf 3211535) (lf 7453277314084833198088) (lf 3211535) (lf 3211535))) (node (node (lf 14698373275) (lf 954863186761908278) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705591) (lf 8265006135112823734324) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 8412679184486756958292) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 747674510937079820) (lf 3522875) (lf 3522875))) (node (node (lf 15369347237) (lf 1144037460855996512) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276495052932) (lf 7822320307239519846454) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040878251) (lf 134699302060040) (lf 16040878251) (lf 16040878251)) (node (lf 3359091) (lf 6493992586751244533782) (lf 3359091) (lf 3359091)))) (node (node (node (lf 110511187370117) (lf 900819985864507403) (lf 7010528450110397169700) (lf 110511187370117)) (node (lf 35737416622125) (lf 1026940568519524380) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 8486511182484352008250) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 6493884492663606050824) (lf 2105533) (lf 2105533))) (node (node (lf 117110136316053) (lf 1117018059967332363) (lf 1071965575314260038) (lf 117110136316053)) (node (lf 12953526455) (lf 7896161321232462676012) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 9371900862525073948744) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 7674728314962298044424) (lf 3162395) (lf 3162395))) (node (node (lf 1269911) (lf 1035930179077980218) (lf 1269911) (lf 1269911)) (node (lf 175926223028256) (lf 1008905279020564532) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 9372062998708729348180) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 7305766414088694906892) (lf 3293511) (lf 3293511))) (node (node (lf 12282290339) (lf 900818886352863260) (lf 12282290339) (lf 12282290339)) (node (lf 126458200121538) (lf 8043735279319965663286) (lf 126458200121538) (lf 126458200121538)) (node (lf 17114718439) (lf 1103472078725873686) (lf 17114718439) (lf 17114718439)) (node (lf 3408255) (lf 101165136936982) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548875) (lf 102258473926667) (lf 7010510430214329516058) (lf 548875)) (node (lf 1400875) (lf 900822184887795740) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 9371972910223507357750) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007219) (lf 1103492970118201376) (lf 2007219) (lf 2007219))) (node (node (lf 139275) (lf 963875879145439243) (lf 855785095410728998) (lf 139275)) (node (lf 12148170915) (lf 6863008545114027376684) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 1026926274868248640) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249067201) (lf 828747002958528520) (lf 17249067201) (lf 17249067201))) (node (node (lf 14429642899) (lf 837764098891923500) (lf 999907975907491910) (lf 14429642899)) (node (lf 1414164371814563866) (lf 9371972904725949218860) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305045) (lf 963886874261880908) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 7674512144379207122956) (lf 3309863) (lf 3309863))) (node (node (lf 123158188531864) (lf 1117002668952191048) (lf 123158188531864) (lf 123158188531864)) (node (lf 13624713411) (lf 8412724202890844700724) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 9150612001129799385178) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359067) (lf 6125039689778361270292) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 900814488306286603) (lf 7231889376796291186720) (lf 4630585349)) (node (lf 3288703013) (lf 954873077803057180) (lf 3288703013) (lf 3288703013)) (node (lf 14631395522) (lf 8486403096093294919738) (lf 14631395522) (lf 14631395522)) (node (lf 8121147447) (lf 1103486373719425066) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 123151745384459) (lf 101166479114282) (lf 5436088337)) (node (lf 103916265447573) (lf 8412553061706957799468) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 9371909865326282195008) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 828753600028393480) (lf 3178761) (lf 3178761))) (node (node (lf 828750302635278484) (lf 954862087250280500) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953559221) (lf 837768491838160948) (lf 12953559221) (lf 12953559221)) (node (lf 15101321435) (lf 1026943867054456908) (lf 15101321435) (lf 15101321435)) (node (lf 3473717) (lf 7231844329804901122060) (lf 3473717) (lf 3473717))) (node (node (lf 29140078338053) (lf 1008923974476496982) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115941660810297348) (lf 8412553067204515938358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846502) (lf 1103463281693196296) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359079) (lf 7231979442191768993812) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221798021) (lf 954862082686615563) (lf 7674701306558673305632) (lf 13221798021)) (node (lf 846773498580074636) (lf 981901273039798300) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731147) (lf 9150539925943575281722) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 134702925938750) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 1008926169741606919) (lf 882809992917844030) (lf 1220629)) (node (lf 101717107859607) (lf 8265042159511796252716) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967255) (lf 981894675969966152) (lf 8120967255) (lf 8120967255)) (node (lf 3326223) (lf 882806691161735176) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 1026920780799967286) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117051) (lf 9371810779537410097204) (lf 140200686117051) (lf 140200686117051)) (node (lf 141302345490641) (lf 8265123246295321624660) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440961) (lf 7010528436916257636364) (lf 3440961) (lf 3440961))) (node (node (lf 125906229502117) (lf 1144040759390879846) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 8412616117599299239990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15973761194) (lf 1103464382010146836) (lf 15973761194) (lf 15973761194)) (node (lf 3252619) (lf 7674584207470803320854) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106507) (lf 1008906378532012043) (lf 765702103586127908) (lf 106507)) (node (lf 11215908654132681342992) (lf 1035951066443415580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 9150611983537613340730) (lf 6107619411) (lf 6107619411)) (node (lf 140753864720572) (lf 5682263782215928414216) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 954862087250813074) (lf 98966247473180) (lf 7305793463174249873470) (lf 954862087250813074)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 8486466154184659615816) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326235) (lf 8191246156226359771144) (lf 3326235) (lf 3326235))) (node (node (lf 1826967) (lf 105563317436480) (lf 1826967) (lf 1826967)) (node (lf 141300197744825) (lf 1144013269854945332) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892579) (lf 9371927891819419615318) (lf 1892579) (lf 1892579)) (node (lf 3244363) (lf 7453376395475658784780) (lf 3244363) (lf 3244363))) (node (node (lf 126456052375714) (lf 1008905279020367900) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729259987013) (lf 9371900852629469298742) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040730801) (lf 1103486372377247766) (lf 16040730801) (lf 16040730801)) (node (lf 10200776715) (lf 891795196571336726) (lf 10200776715) (lf 10200776715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 117653515763723) (lf 101165405372442) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 1008908577555300380) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614601) (lf 7822284280641524072506) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859795) (lf 134702523777060) (lf 1859795) (lf 1859795))) (node (node (lf 647179) (lf 1026926274868150283) (lf 936849888703545382) (lf 647179)) (node (lf 12282388627) (lf 7822239236948668891180) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 7896161332227578953792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105569) (lf 7231844327605877866504) (lf 2105569) (lf 2105569))) (node (node (lf 88520954929301) (lf 954857689203769388) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916399583387) (lf 6863008549512073887796) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034767) (lf 1035944469373550668) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260715) (lf 6051207673089068548108) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 123155503644748) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 8486529193584326639668) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 9372063002007264231514) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539291) (lf 6272631656766815633428) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483200005) (lf 963864884028997643) (lf 7231916398394055458848) (lf 2483200005)) (node (lf 97318390292645) (lf 1035937872303685660) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996997) (lf 963872580610654266) (lf 5167996997) (lf 5167996997)) (node (lf 7986798679) (lf 1103489672657010736) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 139646433067019) (lf 8191291210914331230250) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 864785691555921964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 9371927879724791709760) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 7010528434717234380808) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1026919681288339508) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8412553066105004310580) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 1035953265466703948) (lf 140202699612375) (lf 140202699612375)) (node (lf 3408183) (lf 7010501415318493364236) (lf 3408183) (lf 3408183))) (node (node (lf 10773348923200854310916) (lf 1144031963297857622) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377215173) (lf 7379562420672666271798) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 1103472077786349576) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260777) (lf 882786897804951572) (lf 3260777) (lf 3260777)))) (node (node (node (lf 581639) (lf 1008905279020367883) (lf 7453367399271520305184) (lf 581639)) (node (lf 7449485359) (lf 1117009263874179100) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 8412679170193105797178) (lf 1712209) (lf 1712209)) (node (lf 206716307161192) (lf 134703462809670) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801122309) (lf 1144034160575987723) (lf 104465953521726) (lf 46732801122309)) (node (lf 9076653869361651925158) (lf 954857684640301100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120868937) (lf 1117002666804346952) (lf 8120868937) (lf 8120868937)) (node (lf 3277077) (lf 1071957875511640072) (lf 3277077) (lf 3277077))) (node (node (lf 1279039888305635348) (lf 864793393237590074) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325111) (lf 8043681235024925491252) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214564942032) (lf 8412724220483030745172) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178821) (lf 7674638245168773726220) (lf 3178821) (lf 3178821))) (node (node (lf 1368103) (lf 94563100622876) (lf 1368103) (lf 1368103)) (node (lf 118210990497987) (lf 963870381587398710) (lf 118210990497987) (lf 118210990497987)) (node (lf 827437) (lf 1103475377126588436) (lf 827437) (lf 827437)) (node (lf 3449251) (lf 7010528442413815775254) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 864793387331960843) (lf 7453277329477995986980) (lf 1155085)) (node (lf 1450157) (lf 1117018059967332380) (lf 1450157) (lf 1450157)) (node (lf 14698586323) (lf 7822320312737077985344) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563509310) (lf 666607518621007880) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 109961363914780) (lf 8191246185913173721150) (lf 1237015)) (node (lf 12416622745) (lf 8486466138791496826924) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350219) (lf 8412697192288196706376) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490077) (lf 5534689831825006821388) (lf 3490077) (lf 3490077))) (node (node (lf 35736342732817) (lf 1008911879848591424) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595545776) (lf 8412670159695316156468) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859747) (lf 9371954913417183887446) (lf 1859747) (lf 1859747)) (node (lf 3244369) (lf 909804097522712588) (lf 3244369) (lf 3244369))) (node (node (lf 12416589991) (lf 837769590141796380) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453641) (lf 9150548930943806783542) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973613744) (lf 134700241584150) (lf 15973613744) (lf 15973613744)) (node (lf 100065759117323) (lf 6493974574551758274586) (lf 100065759117323) (lf 100065759117323))))) (node (node (node (node (lf 1335443) (lf 125351036682247) (lf 882790196339834906) (lf 1335443)) (node (lf 1417261) (lf 900825483422728220) (lf 1417261) (lf 1417261)) (node (lf 110514207752328) (lf 9150449853951027707962) (lf 110514207752328) (lf 110514207752328)) (node (lf 2040053) (lf 1103503965503078436) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 109956263641099) (lf 882796793409601574) (lf 1140957193)) (node (lf 1482805) (lf 9150404810258172526636) (lf 1482805) (lf 1482805)) (node (lf 1098999269653250196) (lf 8486457142587358347328) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195139) (lf 8191075019440519381000) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349911) (lf 1026915283241828396) (lf 101715631349911) (lf 101715631349911)) (node (lf 855787295844221098) (lf 7822239241346715402292) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909938767) (lf 1026938369496236108) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178801) (lf 7010456379322219577356) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 139648178307148) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 9372062981116543303732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 9150621011627589025888) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 828753600833699860) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 1035922479140667403) (lf 855785095008075808) (lf 10000343173)) (node (lf 95119232770189) (lf 117653516156956) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448781) (lf 1035930175722324026) (lf 5436448781) (lf 5436448781)) (node (lf 16712130791) (lf 134703329247300) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1026937269984591879) (lf 999900284157935664) (lf 10134659219)) (node (lf 1499191) (lf 8265006130714777223212) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 9371954901322555981888) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244301) (lf 765686710423339016) (lf 3244301) (lf 3244301))) (node (node (lf 10404368996933625331722) (lf 837769596450062390) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 35738356211759) (lf 864790089602433076) (lf 35738356211759) (lf 35738356211759)) (node (lf 1144037465621479638) (lf 1144040757645852748) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3359035) (lf 828753600296828940) (lf 3359035) (lf 3359035))) (node (node (lf 125905692565667) (lf 1144034162321113178) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276696404162) (lf 8265006136212335362102) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1621353597059760200) (lf 1103486371437723656) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3285391) (lf 6051252714582900473878) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 1144013269854748683) (lf 936836690403262496) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 1035945568885194780) (lf 4228243495) (lf 4228243495)) (node (lf 12396576851988690042896) (lf 8412697184591615311930) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905708437688) (lf 5682227753418909384712) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117108257235091) (lf 1117015860944044043) (lf 107764488405060) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 1026915279751970860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956272724) (lf 8265096218100487585864) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3227927) (lf 8191210127429340741640) (lf 3227927) (lf 3227927))) (node (node (lf 1319067) (lf 963872585039921210) (lf 1319067) (lf 1319067)) (node (lf 1144019871287689398) (lf 9371846808334429126708) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1153045214564843680) (lf 8486529211176512684116) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342661) (lf 909828289194442764) (lf 3342661) (lf 3342661))) (node (node (lf 10847144907794593103878) (lf 1116987273641295900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117661167575234) (lf 1035927976699068470) (lf 117661167575234) (lf 117661167575234)) (node (lf 69826438291503) (lf 1103489670777962516) (lf 69826438291503) (lf 69826438291503)) (node (lf 3219847) (lf 765694407004733462) (lf 3219847) (lf 3219847)))) (node (node (node (lf 80999653353768227677749252) (lf 963872580610506763) (lf 101166076461092) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 810742496027377708) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 8412616123096857378880) (lf 14430134467) (lf 14430134467)) (node (lf 140204310388927) (lf 7010438362724686807048) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10256777044238822162438) (lf 119856968712220) (lf 936853183077679166) (lf 10256777044238822162438)) (node (lf 16711688377) (lf 9150566939844758159404) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 8486511190180933402696) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 6124985642184786214924) (lf 3244321) (lf 3244321))) (node (node (lf 1297071879269613584) (lf 1144019868669952064) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 9445602263833815416992) (lf 8265105214304626065460) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047258181) (lf 9150621006130030886998) (lf 7047258181) (lf 7047258181)) (node (lf 3391829) (lf 5903633724897170210836) (lf 3391829) (lf 3391829))) (node (node (lf 11879620745) (lf 954863182198259740) (lf 11879620745) (lf 11879620745)) (node (lf 5436416069) (lf 9150566945342316298294) (lf 5436416069) (lf 5436416069)) (node (lf 974931) (lf 1103486372645683226) (lf 974931) (lf 974931)) (node (lf 123155503644683) (lf 7305631313796454940698) (lf 123155503644683) (lf 123155503644683)))))))
set_option maxRecDepth 524288 in
private def p39538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x842397c57500491c7639787c50e3947ee34b85fa8cb3190432c426f84aa02b4137471980aa0b04923426f86c609ba36dc0a900a20c1c12a92470db61f74357805100e648043cf871923f6084a93cc5e50e2f1a2c34346ed8e2e1bb21bec6650cda0dda1bac37d0cce0dd23b8c7490ee11b9e3ee86e6a4ef02d407c527580420f1a939c023078d49c608180cca2530f6c26146cb808644a20efc05503bd0276365809ca3f3015416091f8a41f483c04146d78f7e1b5a0bfc36302fd49be23185faa37b1d8435746c5813a46f4362523da47a06128fdc00500b547e68fc809c8edb1f7c3b6405f80a2027436287dd0d5e017c00291d88ec702748fd80fa8d93027436286c90fba1f3c357876300ba001c1e7526d88ae17ea935c40308b9499e0389266a4d30d8c50f470f85821c3a933c0bb0582488a34ec0a908a2166c34e46cf8d9e0272932c09d0d8a1f74357805ea4c7014407d5261867205fa92fc547226d497635987768d3b0ff4028869ca4b71b1404e51d9a3b2077a3e4c7e10f92181a92ac05124a949663598722a4af029c031c05100c54956016805aa4a701448f9525186c609c28f4c54708c11c3e02892010f3e1c3c0ee8011000a47a2900c0510d6e1b8c90051f9a3f2078a927c6df0dd549360b682d68eb71f3c3ad47698e921da2907d20f013944de04e8461226e1b12925c051013e01fc02e92498d661afa923c0bb01f14916237851509dd490e28a8d9ca4830cf41b2523f8fce1d063f08740a47b1b7c37f47178f7e1c5a91dc77b0e921b0a122c24523d548e63ea874ea46f18a432b51a58fce1e463f087908e7f469439f47d58fae1f52366c6cd01391dfe3f0877ea2c70a0415247138e26458c135523586ca46b68d6873ea467470415152318c66146c33b522f85020a8a916c27b06f548ae13d8376a4530a141a3830c8fc71f943f191c48da71b4c3ef86b0a4430a04186873f0fca1f4432b471585024882363c211013a1b1c38a52278fba1c4a385c7cf0e15489637f86b38f9e1aca911c053013a47ec07f522185464654186521f8fca1cfa90ec2a30e43470432b46bd8e421af290dc7150e431c841365159807e456290cd1c30cad485e056871ea42b1f7c35e46ad8d5a1f8c33b520384ae1c7a384c07300aa065c90182110e12484e3ef8714a3f347e4385521180aa480a907c6c50fba1aea906c0a3045a09b28fbc03d01091a8e364809c8d3b027436286c90d3a1a8c357876323ee017a905c09d07a21b24904c7cf0ec5481e387879f0ecd4816353826ca407065c0ef471f813a1b1434e871f04d9480602d800301f147fe35e87218fbe1c828fed1fb01391c9e393809c8dbf1f3c36f51fb8dbe47e63e786c88e4f1b2c8aa80f88d4f1a9c39351f7800e0f428fac7dd0db547ce02d91d7813a475c35751f18f7e1bb28f2c41307851c1e8f28706a3df1f7438346e98fbe1ba23b0c7dd0ec11b1e3ef86c6a3db1bec0c051eb808e0212370c6e10f7e1c328f4c0f900b6479e36d91e58fba1aba8f1c6fd23c31f7c36951df882e12f28eec27b06fd476e353870ea3b31c3c04e86a70d99475e3ee86c4a3ab0114042511f8c52447a39ec68b0bce1a0a355c6ab0e7946568ca873ea3a7188c32e51d18346069430e51cf84f6468e34c85fa8f1f468c356873f0f1e473618691cb8c0a13ba8e4c10b05b5471e09c8156a38b18a433b5185a30a1cfa8e1c2a523831f4c395c7e10e5546ee31291ba8d531f54354874f06c946fe1328364a37b1a743b9845ea3770a2c15b51b98d2246de321918285d7190c30f869505d6197232dc61f0d22196a8dac64f2367187c3488658a363181415251afa2a200928d6c6ad0e9546ae3a88366a35311ac27751a78c6a19da8d2c6ad23471d2c1b351a186ce0b1c8cfc74b0e6b1f9439a519d8c3e0a3417d82b6a33705ec1b3519988de13ba396c72d06ce1aa43a751978fc646563f28728a32709fc152519180d610828c7c623051a039c15b47cb8f96181a8c6c6f50f031f5c3c0518b8f1e1f9437851898f2a1ea43a251878fca1e3a8c2c7e50fa1460e30f8658a3031aa439c82c6a2ff1bd48bec7d70e59162e310858aa2f718d41a082c4a2f3006401083c0a2ef066c11e821ca2eb0d3c19051738cca19b4287818f22e3058c1bb516f855a030c075516d872a10ba8b5c62505e60cbc15a5169822e459e05f80ea8cc31a4c330515da2ba3bcc1fc8eeca2cb09b438391638fba1c7a8b0c32d0649457e198866ea2bb102c1f98ef0a2b70f8432583dea2b3048c03651578eca45563df86e0a2a70cac14682b4a2a306740cf861c897f192c1f084bea29f18f4320853ea29b196431f864107cd121e0628486a297184430b84c0a2931a54330465f8c7e197a8a3c02107220e4c07982ad0c39451628c854aa287049415880f4a283045c89fc0bf01d944f6561832d183d44ee30f8660a273187c31e865ca26f1f743b944c5898a184c25f45558aaa154c337454f8a9e153433751358c4a072c2c85133898212fc325912ea2630e3c217512f882644b61c683e0a257105c1f05129883201b2893c41707bd074e0e981c1004944960d0821c8f5b1f843d651238c36184c17681eb05b544862d59114a23f195c33a87d1223b1f943f1511b88f211ec01251198c020a8a88bc28506720c2a88ac1a103dd444e28a846f09d9) (ReplayFast.packedGroup 6 0x4e5e259839707cd4e5605480ab20f14e4e11d8088a72318c433a538f846e4e360cd821c86130c243e4538b9eca00c47d65389808201b29c3c6970be91f8e3f187d0a70b11fc25a83990c394e0e1eb8024a70310d42188f08a5b74b6c1e7537fa34a13ba9bec4e305971e3435c42c385861804165537b89d610a238dc7490e354de602580f0a6ef16ac0f753758d2619ba947c039251d4dce054805a8da7101c24686d300b94dc605a80bb1df11b4e36980d8a6df1d341b3476380a61d8a9b6c0b502a2493e09e924f01f54dae0278024a6d31a34340536784a206541108210a6cb114c2cb83d0a3fb47f407e5363a2fa1d3a9b0c34b05260c7a9afc2fb056d4d763d387eaa6b709d41bf514985fe45229acc1c305694d5e07382f5056d4d56287866ea6a7143c24b53518c86196a07ac47d0a0503be07a801901dd4cce999932ea69f125c471c6170b1522ce1ca83e0907f22cc2ec85d5107e238c1e4c1c725e10efe1df801d07914d3630f86910cdd4d2e1c783c0a69306ac9785347a30618442c653458a1a11dc24c44f58a4213d29a1c47709394d0619e830ea67f193c16c533d8d3209ec2fa533b84f60dd299cc3b7266f11d424d53358d36155a999c69708c64cc60b28556a65f1a5c2318560a65b09fc1a082c6a657185c2c6858b009e0e441e053298a1e4c9e23a8498a64b0cbc337532385160ae2990c74322fa458a98fc64f02160b6298ec21922c14c6e34b866ea63315a42e653178c9e042c26053158ad24c4e1db858aa623199c2f9530f8a3213c2986c06b08454c2e3028310a3bb1a648ee53098d3219ba983c56d0ad60092982c4770a014c0e310866ea6030cb433752ff8bca1a0297ed23906cd4bee06a815aa5f3179434152f7a43e1bc297ac2190b9d4bce3ca84f0a5e315a42c652ef84320c7a976c28106214bae13a8376a5d301c403792e782f60562972c46b09e51d9e02a87672412476c351800d03bd113e03a844f0ed54b8e02480869eaf02ac04f80a91ead4b860a9807ea5bf00bc054840900b94b762b785cc8fbf10e401a87dea5b746f402e455f807a021a2acc55f0cca156296cc2c101f14b5e23e850b0a56140296ac38d096e0f7a902d2050dc51cbe25380fe8b5315dc39745a58042030c06283e70b4a16a430e52d387320e5c30e52d187fa166c03087078e0e077a38cc2c10e321b840ee52cf88ea125a903c7b50f2613b20f0d20703c14b3614582b4a597191c34685310d0949269248080a593046c07552c78bda19ba962c5690b154b0e2f285d08be317c433752c183021c0400b52bf81da03d406182b4a57b152422e52bb87060f3a95cc7490e214ade02783c0a56b060404092150df94ace12985990bc14ac62b485d2a40f481c1ea52af8daa1afa956d1e101b14aae9128180a4b71acc36a86df24b60172954c28106154a9e917919506154a9621e80809edf3dbc2cd8f76a5470a8c395874d06c94a862a48180a53f03ec8aa801686df0dbc337529d871a0f0294dc02307854a662088062a52f199c2fd529584a616648b2d16503bd4a4e8fa86d0a3db1dac8f65291803e0752947c48d01b14a3607d924f027d4a2e2e985690aee0752944c38d07cd4a1e8a881d4a50b189430f8302a5071a9439452818c8e1a0293fc32506bd451e1289146a4d70e341e25267a40a1ada389c07304420654389525b81b2132407d514d84a24532928c75306cd492e1c983910c39488602d91e724f944e63449138a4371a3432385310d01483e39a8728a3d302a48ecc251044245360ca9147a43608428a1c69122751f9605186bd00fd0b7638581dc85ab0b5430a82dc8fc3481c1e8471384a21c4a3efc06f241d1f7602a91d88faf18bc91047cf809a451a34ec2530d3912fe25f84c08f9b02ac93547cb888e47a23e3c25524a11f1612f92668f8701bc92547c18c3e4532384c2590e111efe025914280b7014402d406180a2018202ec05100b904f6038813c83bb01540ee408380de020a108c073042104fe038813e828301c40a043d380ae0f4a1e8c05707a101fe037807e885701d421543cf80ae0f3a1eac05707a9078602a81e083cb01540f241e380aa078a07fc05301fd03ee02980fa81fb014c07e442980ea10a2040c06f0101084e03982128cb3187c32c47b58fae1f2a3d8c7d70f611ce63eb87388de71f8437946a18f9e1a823d4c7cf0f691b563e786d48ed71f7492d47558fba1daa3a9c7550ea51d1e3aa87468e671d5439946f98eaa1be23d3c7a90f4d1e563d487948f071ea43c146f78f521bda3d9c7c50f651a963f286a48f5f1f943d747498e921f0a3ddc7490f751e863a487a08f1b1d243c6477b8e921dea3afc7490ebd1e7e3cf87c08f731e7c3dc47058f3e1c123cec7bf0f391e263df87888e031efc380469f8fbe1a7a3acc7df0eb11c0e3ef87028c0f1f3430346a58f8e181a00bc6a5002d1a8635080168d3f1a7c00b527d817603e602980f8a4f718fc8c151d38c82474a8cec32b2339463e195918e8cc3187c330465f8c3e197a8b7c04b22dd452630f91488b1b18842c642b98c4a0ae215dc6250575126631184988b2318842c8458f8c42163a24fc623093d126e311849a892f188c24b449d8c46127215bc625056d0af631282bc856b189415a465d8c3e1972923c63f2365454e3129152a4030e541ef47138e26)) (q (ReplayFast.packedGroup 6 0xd0458d50bda17a40d42a390beaa2303544844cdb899e136466d550f89021872a3ad475091d543628c87e2aa17464ca84d36306d5541e05886c4aa0b0dac91c8656aa0719942fd5501a5da465491754ff83361632a7ec33d18dd53ee13a824ea9f31d348cd54f783a2163aa7ac7d5246d53ce2dd8d98a3fb014c8fe54f181aa2402a77c33d0e2953b60e38590a9d7134c26a8a38a9d3134c26a8d06a9cf071c2c654e5a2fe0aa2a71c17b02ad538626984c718f1537e035812ca9bb030407954db89a613542638cf0a9b3134c2638984a9af133c4d054d584ee17eaa69d23f0ce9534626a84c71709533e26984d516b9508626a893aa13f104484f53bb8156508279bd3bb1e6d4e6e02a939aa8fb029c0c0471984be1c62041c0b728f900ce0198082a8f70154a3d546d87f651b29f8c62327e106d601681b4a54b029495253af8d1a4eba927c0bb249d4b8601892e089eb11bc27a54cd8d2e49baa65c0af0f951f1e05687c68f8700a43e15481806252029abc32f26ad53261a091a6a4ef014c93b5175865245d2851c68f2145428614690a0a98f1a4c9d454c58d164fd2a61c045010d530644194bf80e201cc97654bd860244eaa5dc6132305428e1a9940ca1430cac18f46c98d92000400792daa13f103420383fb2146427c89790a0a97318642d954b78c360b6aa5ac28d06560c82137c22104dd52ce29b80f4a9631a3434254af809603caa56cd110bb22ba2a55c0d51256135c49d54a991f623dc26b8906a94f143c24c4dab8c6e18b43198daaa8b7159c2d6515da8b64572a52cb5b19c2035451a545b87f6516aa51c19304be0772a50c03f017e0464076549f88ee140aa4ec61d2496526e2b98024a9330e341ef537380564dcaa4bc01d280e0a2c0755495833207ba7cdc219048d39ce7d18e7303fe3e6a89bc255016244daa49c56528ab16dca2a8656a82f167ca0b4e8787f23a1a798c0311e611af635e8082a923178c2d8548f862645daa46c0ad0ec54ab695686dca917184c30d82de8edb1db42155489895e03eaa43d131290b4d141e0548383fa1632a40c15301420202a3fc64f05bd51f6018815101b14ad636a86ea9e63054c95a4ef1806202847984eed9dda10047785451a8a23ba41f58ef2a8f701bc12980a30d9d51461fa9450810708b4041455d8d2e1572a3cc5270f421b92a3bc19303b951d63c294738e660aa2a38c3f9080a3b8a1b9c69b0cde0dcc2ad546f87f61034870546d880e1044882521184b24842a35c20f222d1f8e3f192369da33b441f98ed2a8d308b438f54679de20fb47744ec59d960fe476254658c5e518e3909192a8c30c04075545f844608b4751545d855e19baa2dc40d08224432a2cc64128af1a4c8c14e7787f239daa2ac6a50fa1514e3b2920922aa1a8c00580faa8a30fbc773544f8ace1632a26c6170c22130aa25c25f0e1d512634c93f68b6b1cac15445b18b6a18442d85447805247ca957c3f121b93cc60a992ae9e473c8c7ff81511e613c8e0a9814d1e455116345866ea88718a43394e718582097c8fe4e6f867a4712730c72b0545397e72f8e711cba053c7374e5f9cbe39840a88e889cbf054c0a68e5ea55f020495780d8a88350ec768543f8e5a458aa1ec7590d6150ee1fb840321b150e61809142a54709fc9515437a5060a8aa1ac63d0d12460aa19c1e50dc203faa18c341234e50be1b2942d8ea61fb2a15c1ab04ca081aa14c32b0cdd509e194837aa84b0c0489c54238ace16caa10c6b50eca0fdc1e7800700b9172e2e485cb0b59507e1968320a83b0e0c1f683cea83729742678a6ca833064ca0bc26103bd505601e806ca82700740119411a236126a3b7c75b0edd503e05b8151027d50363248682a81702ec07f540980a61b32a03c47f073a1872a02c04d08420f0a946c0bb029a4a32a01c3bd0096163a9e6c68d275e05849e653fba7f61d129b0c32926c1500649b890327ff03544d253fd921a01f4478495192a216dc4a753fb8f2a13ba9fcc4ef2317462c0ac518d80fa46329fbc3290cdd4fd62f393f38c8a1a029f8c47527df193c30e53ed8d36457a9f5c3e7083d4fa632784c0a76b19241a993b4a7cf45dc95853e58ace162a9a5c58d0b16013c9a553e38c9e12f29f0c29101c20aea9efc51909d94f761d983bb00494f6e17b806b026146360ae918d091d49d600c9274a7b30d041b347078e0e01729ebc5130a954f56035820ca7a742bc7b2822321814f4619b873d8c8a1cf29e7c74306194f3623a85310c8e13029e5c18d06fd4f260358132a78f09ec2fd53c58bb619d29e1c06b07b6107a9e0c5e30be94efe7c88f87029e3c12894c64b22514ef61a3911ea777089c1108f549eff1f4c395922e9e6f3cdc11190729efb3df477b814f1efd4ee63998784a76f03dc16353b58d1e1a129d9c51309dd4ec634893a8a74b0c049d446ab858e1aac32b4f93850a18bc9d84f1f9e3e4e947c981511e593fee8c087e89e3f3c7c7fd46ab8d561f6a9d8c30d23021d0a992c62526494ebe298855aa75b146427753ab8c5e0a14152920f058d46863178285067246829d4c6410cb94e9e3da87e89f1319b41bf4f1f9f12054c78f53a5829a053c78353a38c8e1a129d0c049011108ce39582330551069e0d381a90c394e7e05d8762a73b01d4226876aa737097c35141b5832606d29ccc0e30579) (q (ReplayFast.packedGroup 6 0x26b64d689b90a4226baa6cd4d92c8d5b864df96df8a2a26da364c0570d915b76328861cadb7305c1a38bbaadb30d04b6bc33d17655b5619e830b247e19e2b69ccb50a3232f2b68c7390fd15b3e06180c50c395b36917833d2a6d5b2e140827f17593dfe7bf9236ad93465c3395011a18a0c1c80856c78c563602b11c657246e588ab62c52f0ab153d6a7a9442ad8726ac4c884c9136d5b064b8896d099225cab58d6b113515afe48b84d712255af626b89a0ad7724642688912ad73245c2658918992f31dc2688c969a87350c26b84cb19d1350e6a184d119b95ade150848ead6b132449856b38c9616bab58c98f099226d2b57c3d708415ab6261816f09795aae30984969aff18c46bf56a9871a0f8ab53c20b27120812b52c2f323b95a8e34d9324ad43144ca64569facee0ad2b4ec34106c95a461d49690ad3714c4a6256998fd254eab4bcb61074a2d4ab4ad42d0ce955ce1a095732a755a4e31f9456a6ff18cc290846f26fe19cab48c3a719ad5a3e235846f1a955a362eb8afe8d5b144c356568b899e26c2b44d5952d0f133c6a356858baa2b6ab41c5d516c95a062ea8ae4acff192c30e949b8ae2526ab20c5732c8159f62658d76acf70b9c915c699245559e626784d515cd59de0dd81c9004959d613f86350f6959ce17e91dcace30f6c20d563f8c9e58fab37d599178559b60b894c4acd7461c8d45669899626ba31dc6350c7635da9dcd3b9091d592eb258728a86f09fca1b56678c6611bc290937f0ced59962908d1cacc709fc31d87b4acc30be432d565f8602196ab2ed4c9232e56624d6c5190a3626b2b2dc2f10cb959669b182a4acaf0be489c56558bf607fc20e5653808a03c2b23d64713055926b248988aca311fc0e940c981920452aaec47f2ab9593e23f83d7073d593623f861cac97461c2775649899226bab23c4cd134159169ee858aac8718c4677564183d216cab1fc2ed239158f6174931eac770f6caba563989de58de2898684ac6b19341ed85b2a8ff042ca3f56338036008c1e056318086081a9d6c46b275958be0e68590ac5b135426b8988ac57357426c8ce6ac53301c2698bd0ac4f09fc31782c4ac4b0584899561dac3a326ab11c62b173958866c4846b1ab5533ea678b5d1726134c5bd54cfac42533c26c8b52ac432d6426b8b74ac3b136463b561b97d2135c5e654db938a263c26989a899b75874a6d8cdb2c35587e14c831eac3b5884b0f961cac4335146ad84d119bd587e26584d719d5587668084c91ae9586e6a584cd19c9586614c8320ac2f133c26c8984ac2b262426889aeac27584c87e854920a1584e2a28543209d0a6614c829b004945d68ba960cac230d3c1bc560f81b2478c0c0560d8d1e0d3c34251c3a38648da8d8d1b109dd582e32681eb0ace16bab04c27d054550bea178674ac0f1484a21560587be16cab01c3b727c958060d5921cabff1d341b555fd845e5662a4ec6452939547623a951caa9b1464aa655fb868248c2afccbff196a0d046cb55f78c9a15cc30e55f58a4214646ba55f380d61072af8c29327e154160bd9504abdf102c20283f9220557b62908d70abd7186418f55e989a235c2af3c50d08ee125c9a295e5871e578e02683c2abc3033c8c955df8ada06f42c655dd88ee143424b55db992a01f456255d98c5218ac69f55d78ada06fc2c655d58c9618728d5c6f72355574e0679344aba305ec9ec55cf8a1a11dc02795cd80961272ae5c61f0526190c30e46a98d52195aae4c5db04ca17e2ae3c293064d57160d895c386824a8aaa0d541097957062348d6cab7f09dca6655bd82f6548aaddc4d5180556e634b85f2ab6f01f47b155b5895e3c42ad9c4630ab156c628d86728f5f1ebc3e855af84fe18e435251bf866e46faad6c4d5146556aeacc822f06c956a62b195a783561632ad2c6412365568e23e93e2ab43192c1ed84bcab3f566c577557b8c5655eaacec18d0ab5566e0d8959984fe0a8aacbc5b103e217daacac4cb09aa35c2ac9c1f70be95646194829306960c82ac7c047010d560e13f9582ab1b115438f558b84ca091aac4c4d51409548e1a09522ab0f1be43a9817b065a458418f8137066e4b9c1b4807704ca092aac2c24704960714043558383560a8aac0c20d2aff157c127557d890a052428151758c2a45d2abdc5b70cad55e606a9577a362123aabac64b0b5955ce92887ecaae318a431a8c06aadf0a4c1ab831eaadb18a43188da4aad745840b4831eaad348dc13f9232aacf01dc9735565901e4bec43e5563a5f64bdca5f55618d3209e42fd555f82c21312aaec6470c39556e8b182a504fe2ebaaacc17b138153ee19894faaaaf04e451a55559382554e26c898aaaa3037c012554f8bfe19daaa2d545092d553628d8d6aaa8b0e3caa28024aa970e3c24b554985ce0b52aa3c15f0ab555160608498aa8705d41b353758c3e4dd2aa0c6170b5954fe23f8024aa7b09dc127553b8c6a0d0433a553981aa54c2a9bd195255154d619e9237230a4aa2a99d18925c954c68b191c1a38248daa97c39d071e162aa7fc1a929fd53d6a7a87e8aa5b1204012552b82161312941c27f2506464aa94c6170c2212f2a93d1970ce954961d0858aaa471cb48c9552182f60572a8fc0d50551547632084bcaa370d5c16c5519841608dc10455178c7e16b2a8ac2012a27080c12750bf967a) (ReplayFast.packedGroup 6 0x605619582bab0270f6cb565811820a130ac07c64d03d649322d9c57107ba16cac06c1cb25e1602e2318422b013039c24d58078396577c89a858d05720e4c02680dd00494e9e9d38676b00b186c30a84c0b007247426a89168f33149c09f86e90f3160062b785aeafef19b424c57f5830e0d441ba4695865e5fda191ca252292289434a87d1223a1f4c3958a710c520c8c53697f5142e0ca4c008675066e1a6413d92f106ee072c17389ef2b062812c00c5db26795fd61918a6d144a1a543e9872b25e206ac0e5980086470c8c5125171866209ec34c82f322e25a92191c27b0d32600c53886290d2a1f4488e85f50bb619d419b83230bae276a191c27b0d320cc4bfa837705ce28140af93bd142e0864191580394e2600c53685b72ffa29bac01ca710c521a543e8911d0fa61cac34c827b25e217d40d581cb0bb627bc33a922f05460cdcc018a168d2b1a544ed85d91485600e194827f06ee0b9c5025801a45e27babffc48109855ff634c827b27811a561988275079229b434a8a712af629bc34c93c08d2b0bfc34a97fb86ee0dfe0b1837eaff30b848dd57f785c24b32bfac33104f21a641bd57f3850a4b9c19c86f1243e0c32bf8c04f2e5d5fbe66c8bc518ea59745a84e91815202c4748520f8c6a483abf6c4eb20193fee31a8ffb234d005e1c2803b002d5fae25a84b1034d49960289264afd300ac05b814d014e04fcbb4805cafcf129cb95541d88a25072bf2c4450952507206dc6dd23c2036abf1c44b070e0f3abf0c41325a95f7e05b813eafbb08740d485ccafb71514a3e46d380561b4abecc087003a10babebc5690b9d5f562f285f4af875f0c3a657d38bca173abe8c50d293d58de19b9636af9f15bc97a57c58bb65f12be6d19722c55f2ea16971caf93185430985030cda0c82be3c5cf041e4bb23f0c45303261f82be2c4250b995f0e3a097bcaf8304e492257bf81aa464abdec28106195eee00180faaf730a0435257b78a1a19babdac68b28195ece142833905895ec61078246af5f179498c57ad8d3209e42fa52ef865a4bbaaf5d2f5043257aabd5c33305165ea617282b6a77711149dd56118d1e5842b52c32f2d493e6e1968f9a8067028c01952e181424b82ba9c50b2ea55cc61959730a79b143c9e654538c861a4cb2d4e7180aa39c2393c0530e4d505e02994528fc3167c3f09416af4f100c017805ca5b74eec1fb915524c6004c00192daa73f01c49cf4041808246baa84d50922c557fe11882332bfd5e9613b81c304195e8e2878560af4300fc036535986664d62bcfc46f2f3b04e4277566dacda1cf2bcdc58b2bbe4f72bccc0d522c55e5e199866eaf2b01341e05793a38e45fe8bf9162af23033ca5352fda5fa195abc7c68d0cdd5e363469354ac230ca4b08578bacb25c72bc4c06b021604c2bc3c519234d5e1608883e109855e0e16c81f305bd5c2eb7e970aaf0307f4bb6577f84064572bbec10b262e186c99f577b83ea0b6abbcc6130c2a0332bbbc56b076a162abbacd831a1a13246b35757aeae3282bb9c5910b1a15ac1e05771877a58babb7c1f705bd5db616a81f10b1a5dae30c861105b15da637486b09aff18a46bf576789ae132c679576588d6123abb1c5130ab55d8619e893eaebf193c08584c2ae9315a49a59748a53b513c2b381eb2eb6073494e575d871a5bf2badc64d0b655d66181820aadef0424099561bac3658a254cca990bb22f62afad5f52dee3622b8fd71f19915b1e23f839eac9b193cb264dab9b565b1ababcc83099232b2a93c33d2a4e48babaac4d11b01325e64b84cb09ae31e2ba9c52b01e95d468f180d8ae9f178c2e7574d8c0219daa87c64b2a1d5d2e892973cae935c64978574782d605c419057458cce17d2547c341067a2a3aba1c33d06195d06b7e93eeae7f0ce4594573d8b625acc90053ef88fa4fbab9dc569289e178cb9cd38f0b9d41f685c8f5b045a41f2b9bc04f0b155cd62ec8d2cae6717646a052a5806a4a92b98c28d056d5cbe1c78024ae1f5c3c61584d718915c3e26a970eae5b03ec005876aae5702d407d5729aa5e10bab93c4d512b90e6e1cd842eac37586c26c8bc6aca31884b4786212e165942396c72d05455c960b7812cae47176c2e744e98e821f24274830c9aff36ac6bf572182260b6a996c63526595c7e639833918215c7619e8366ae37465c91757198ad2174c0cd9706ad1f0a2c9f755c1ad1e57046a9571781765232907d599241e4cb25e3cbc7179a13545e8571588ca17eab89c10702e55c4632696fd0c39307eb6c8c1eac2f0cf45d15615ac2e5852b87c4d918495c36650833d189d5c2e327950eae13163430c82b4ae0f08742e95705959e13545644291851e0a4401256fd852a5bf2b81cad3160e134c577570182de04cab7fc2812da95bf614b8024adf7260c26a8988983f307c1a38bc2adf3434c2a4903ea49b493416d56f78a3635b2b7ac33d0cee48fc18756f3a7ba5ba63278481052e1872b73c72b2c1158aeb7496e72c555bc60859317098a11fc1f04d9f820e04b26c9c6792722364c28c8d9eaddf193c8e456ed82160b52a69c33d29a60c3a5d4c33d06822ea2b14d62917d95bae26a8ba6ac3b58746418ca109a632f2b0ed61d09ae135463e56e99a1a359c2698da2adcf135c26a8d02adaf54ecb6b8674adcb135c61356e3867a0c2ab23c33912d5)))) (q (q (ReplayFast.packedGroup 6 0x618e3108623189b135c62656298c3e188cc3183f908221014b1494db16f2625ab14d8a52c51629e021926aac53033c304861f0c461834c4a8065314e62a4c5698ab098204bc6f882ed03f658a471482c102e2392ac56c1291c7d62ae0908e3eb1531884311926ab14f182430684c302423902c52c6690cc662942998556b14b188430486230c1a0efc6e09897023a154426058978cd2198cc49c5330ab5618e30f86230c4a33945ae80d514715bfe2ea8cd6989b16f44d241a1adc2625cc098e1b0cd21824307866b0cc6187c312860d03424cc4b568b79189a0644b7f84c1022605b40b3988324b20c8407a83031c12391471e98332db25b4ab7fcb790c12183c30f8625096e05ac0b882df24b20c0c6f68e251c7a1c646fe52598cd6198c9164c4d96f2182430696ad0c1e19ac3319259096e14e4ba3817105be313292ccb790c121834b5686690c1e19ac33184c1022605b40b3832101ea3136626848d2dfe104c9169258adff182c33185fb04ee45b4b834b798c1218340b2816109810686c098e1b019e1824307860d312606840f78b7902221304718c16b0199386e3108e1b26621354c5185b71381386e3108623134e16dc4d241a18c3e188c4d4848d033206840f386210cc6187c3128e1b082617ec13b81f71242385c49d81b11395386e335861f1c62386c92c827b048e38dc1108920a4b3187c31283031c7d2de6c4983d73026188430586090c1e19ac33186230c4a18340f7802500d2044c260851302ca14e4ba381710a7a14cc99f978328020b9c0fb85fb0bea104c8b685db0ba65c1c107821f16f231342468dc11c6e392c7068e1b04aa02a41b19258989b187c31189a896f3187c30586230c4a16dcc3198a3189a2de4b7f8d64b14713544e158138c121834c0958a18baa34f2c4fc5d51a6162762ea8be0b137175452458998baa2db2bc4c2ed2f116256304860d021262542605897adc21824306989702121302c4bd89300d6033c25b989582ca04b2c49c60d0c125ab2b70c61f0c461894b708b853123352c06a8a60adc31894b7084d731222d5406a8a30b1235b8426a989131264cc44d758938312296ac48c4d50cd24cbc52d588f8bc617cab70c6230c42351c2ea8d0ea66319a43318d4588c64cc49974b338c46189449888fd01aa268252dc6230c4a296c5bf80d51a89285631186251666285406a8c44935b26b4b7089c6b11b15bc2e742f385e648aa8bac16502be45d2c45c339222e0d94ac5c20f2b154a9e14092a6b1131a3c198835325d5621e0b58500842b08548b0529b80364a6ac42c0cf264d5c2eb858024b107191c29e8684b1030814103806b060561fe32285e90b5d61f623e839ab0f7014402980571d0140ee05580a72075496692c9254b0f311d4baf57b78c465edab07c51928851dbe05a960e885719b412543ad870a10ac3b783aca59311d49938497009a4b22c3bc475262d61d6994850f30d7013424b585f868e0a14185574f8ade5d3a78ed86b30be3c72c39c72304d961c606080c50a0561be17192ccb0db178c96e586b82a63c7278cc153029a3c62c34c94711e212347905867a1a2166c847586584be078ac31c97d12f616dc2c58978a85b12a4b955235813e01727fed117067248d27cad42d27b13e3e17f83749e5f0bfc89d4f219e4205440a68f2e9e433c840a98ffc9f173e2c7854f859f0a3bfa7c5cf95029e3e2a7c2cf85029e3e3a78ecf2b029a3c72c30c3ed091a28bac2fc1511ff13cc60508f311f316176016805c8307060c3808724b0b702ec07d585982ea4cbac2bc0bb027d6156287855a9fdf10441fd8feeb0a70e4c1e15851834e087292cd25904d5613e0b5855a9fbf579c2834fd19fca3f7c9b38fd0b09b12a426e584b88265262964c0bf2591612628797250ab5611e03e8920b0770064c1d5845850a0c32c21c6a70f8d610603980711e3560fe37486fcb07b1624c0f47139e063bf43898f00b07700841e1523d8046008414e924a81f348f407c46c38ebe1b0ac1cc6930ac14a8605792a0a2cf00fc8b35419807e03c23eecd991abe13546d24767872a0f9a1e8c59928321c443dd85be802b1d9c1e8800f002a1f72c1bc2512b1960d64b9817b11f960ce4bf89c702f6242295ec3f325790b260298055059160c61988275048d1a862db85a288e31b7c35084712e5560be17e922ab05b142c2968502b057046cc14c0bf022960860858132b03b039c15e58118152499c02e5273809e49cc0ea580ba45e2a9a99cd33915b2607457184cb15ae133c56e850f122a1344563955183124cba99cd81d15c64ce4308864b15c216dc2dd8adf158e162cbcd858d076e2b5c26a8add122a5334035810503fa06240995339b03a2b8c99c8ac70b7a16ec56f8ae127ca513caef81cd09ae136456b891515ba0ed4aa89328a6736074571982115c216dc56f891530162b74c08933909aa2b5ac08c91530220f5cc0e8ae330422b842db8adf2bbe60a456b97712aa160a6c0e8ae330422b842db8adf122a602c26a8adcb01701acaef980b27ba120408298278a661302c12c44308bd6046c0e8ae330422b842db8adf2bbe2454035841f27ba1204c0858218ade6082c11c16f098560861ed85e30b59607e02781d4b03b450c1808914b03718642c6580785ee601ac0cc291004a037415b55b988c656e2c0bc4753025) (q (ReplayFast.packedGroup 6 0x9064928c77286a1a4430a86110c7e190c320846531e2154489d817102d614bc12085d3064e44c42178021003a021c1b882af28c10dc618088fd1cce01b4b618f21201e51b473b42418d2231dca1a846522761844297816b02e215443208643124a144c1208f2f04ca17bc1b885cd085e0c0417c8021003a03ac47e8f1f2d865b041a098f3128e13244a44f2f98ee1a4423282410c8618fc88a816b02e205bc2a898f10c82249479794391e6206ac9788f7d11f93e3648185d511f13df61df8e671e3e3c847be8f8509520b044a44f219e4212341f689829e67160c6704f3198ee50d4232869102d63cbc2a88241287217d42e486430c7e05c42a098f10c8219b4492861f1e6245dc11e94492d865b0447e8f331e3d23f647b88fb099223f2799c341128a17644864f31a5e20efc79842418482022a798cf8f2d865b0479983411e6261a47c64f339e3e3e74840986121053cc61b1907720ea3ccc21c8f30995f0d04b0b4c5d97de314419c8ca297f331745fc8339195d3cbe348892522760c0415780ee924b1a448c19261286a31dc23286910c2214bc0b8863f31e2190432186270c2619b42898497226217342e985db0bde3cbc33684970932013489d82af124a08f497883c300425182492d1150cda125c24c804d010e0abc06783010d96081c0d589252fde24ac1548729223a19cc8a7c5d915a92496a70914f05522492a70d4e1127a24c4496890b125224e44778341079a01f47b354e18552453e394911d0ce6248c2ec899e98ef1a442fd91832276184c0b28c7724c219b4c1c914f02d6141caf381fd25e1498630f866f2f6e143c8a74c778d223cbc63b500f9e3e25641a3894298ef1a4430f98e70cde17ec2f985e32276460c0fb86410c86189c30a926131e2176c1328513286a05c463b850b02d65d1cc7d94e11a162f4c6198a3b19f60ce409c900f203963ee6428c791826287c63d813926fd31de348861f31ce19bc8c186410c86189c308861524c217cc2ed85fb04ca144ca1a914f09ee5d1c2e9938f25e231dac73c6910be617ec8c181652276190432186270c22185430992610bb6099428994350cda0dc4c1c8171229e05ac28385c926960c9c63bd8fb18ee63dca70c67331fe639c3f64c77a9c231dac7fcba32862304ac7ecb5922c630aab21c6332c8563ee66885d519f963e62eb85d5158d596e321965ab1ef33642ea8d08b1eb033401258f3932225b4a188942aeff59dc15c52618d2217cc2f198f12efe17ea09ec0bb0d7e1aec36086df0dce1c0493e926102795dfebbf913ab1e30f9425a9182b1df4d2c1df58ed89ee44c2c75c17b238d575623a95d4b1d3104c2c5535da6ba4512a1bc62f286d639e3a99240b1cb01f406a815cb1c70edc4719352b1c30edc9674f959f2a5322c6fc27703a93e6611382231f31637613b85f4b1b7462427958d984f6533280cc0290b8648d43dd86b8a0270d1c809500fa032166c807578b85025e2a7c5c29322c13ca60a88f289e47053c3964e679e463e2a731d8d91cc6088473358d98446089c75258d7840e513c0f754b98c2a52e2c6ac7bb0e21634e77e85831e1163462858506b19f053c0c058cd84ee0922c65c33125d5632632285e70ade16b2c63c66729a9631601180210539630e0f58277040a081c1769415049e199c9e058c1865a08ecc5fc169064962f6010821905364ac48b08149085d53de1de94f6b177086419698b9810e0932c5bc3330386091ac5ac53725015a5619e96952e3962ce19e97c32e3962ae6e398ab1cb162be2958556b15b198c2fd58ab87ee395ac54c163267d39863d68e610c06161ac09c62f0e425662ac4d58914114d863b08786a37b59b44e14b33a37a5f8a50ac5d51339122e2ea8cca854308649b041a1942a2ccc31186250342187c150848b125e5084c5454a9a33648e4abd448b942a188c0d08b330542035431286212802188cc4842a18c46189431094010c3e23ec48394a911de12342459813120a1594315865729261f4c15087ad0b0d62a649a9331295562561aa92cab12317544c9584f8baa2d9a191c32314e5337e66f80d514655e9e971841eaecf1594ad755518c42187c3128b9901aa29da52dc0ab2f4d2856334866b14b65d9caa88a14aecf0634b394a1594b662a450a4b85949217644ef4a15b122296c334860f0cd6198c50a83210312613a50ac61f0c4a2e14c4886090cc6285497c9766942b188c64b9891312a0bb471e833d142962563118c9703422ea472757678c3e188c6c197671a99624652d86690cc60624b70c1710ab55a5e31086230c4a5a5c5bb4b85970a187c311989094b7068452d96e0b0c718bc97e56e18c46187c66d80cf0cd62de4b398e132c3a18243069895021238ec260836302e2393a52dc1a107d201ac6e3802b00c21abc8fa8a5b02c25cac6fb4a5b80d6068470980cf025a04240b78e5b0a8a296aa74cd6129d2366ab14c4d7315952966ad80d514e12f1e67e94e919c10686b7081a130c662acb1498af0c4a187c31194cf019e1884304866b0c1a04245bc84c1025e59cc289853d05da5874b1594a5178e1604b2e58b18a721402c4ac109312a2de4101812eb15f188431184d70b7a62b626c8d56b157618cb7098a98cd2198cc52c1893125625e2ab81650ac1618eb7081a12c52188cc31861f0c4a24ac4c180d52951) (ReplayFast.packedGroup 6 0x411a2a7c54f12a93a0eb098191923a17644cb40898b56000c1ca88b30ece17141dd81910112006c0f782e302260a2c99f40898b56000c1ca88b30ece17141dd819105223a0c9bb9495003e022415a82b90cda03b4084806b02663aa60b2815f01ea45b2753cc1f2e3d3a9660f8ea5067a23f41a096ea9d4b5b6c26a8c1b977e0d1c60d46a18aca1a82651cca3197e13546644e93962a2c2426a8af0811316ac00187670db617141ca88b3077606448508e83292a0a448b586252b4a176c17b81f7299a62dc8b6987d011214e430e86270976063c0b981371d263a8e2ec89509d3716dc9de4e95868e153a749ce931d2a25bc4cf94d312b53a5679b896f12b60cf44cf4e93952a2b945539339277a2b8a741c62530fa5a3a1ddc58d0b160eeca4a81f31d053a2e2d58767116611d48b695dd268a143429c8415225e0ee4c3885030bf6057c0b380eb03ee04ca554c32d2ad5276e6dd83631b7d06462d580030ece0644109c53922d9064600185ab0ece1b6c45995a507d2176c74594cd0bf6105c897916d30fa39e49bb94950036007c0c881a301e6021c10981670976140c33491d0842709241068e7909421304313821305fa04b40ba815f064e276c55487131cca3a4c748c4d51d222d1a749c5d719393a4626a80d5144939966508a2901aa2d32554caa92e665a54ab98bb29553399426a8aa9172a5a5459a4e659cca31746b28d631e6e16dc85a4e65ad2a55cc5d34aa989aa5b2c55480d5054a1cc439586f70e9a63941b388fd1a692aa6ac4957314e5276e7318aa91cca3a4426a8a8701aa276a748cb0d1d1b17545714e659cca135454f8a8b2a462c52554caf12d2a2aa2732ca871536548c5844e6395722afc26a8ac284270924181836104261c4c4a8d8031241084e12489172802084c746895128be39924a8c0a926e61abc35b91f50d4e5cac13882551fad084e12489171cc63cdc015825b00c21abc91391f504265cac7e88e77068e25444a94e779cee26aa746d0652152160c85247138e263e84780822d1f2d1c4e7cc8e631e0602a43894e8b8b56000c3b381f71d16044cc02933e9d1707e400185ab116617bc21181f126ee3a1600d94e09d07044c73ed6fd267d39ee0848130922f245c47680d5121539e608993e88db71a2cc4140038b56000c1f383718732174a07fcf1f01fe3c747c840ff86c63c747d14027a7023ed200bc0171f7210e47874017887a10c478640038b56005c33385ed0bd6174c30b86190c220e640d283e103de0afc089933f2f0607ec1238e910006009c74580ff20d63f348429077098205ac36d900881ff0fa4250802d00ba3a4c357922723ea03fc9b380fd1fb503fe81c81652295009e75d8e8306e23aaa001c3e90732184430c8617094201d4001802701fe014c1b88eb51d7a3adc22180b104aa130489b922302ca05ac2a480bb1d110dc6250819506e239f4a0586dd24264d9c760825b08bf0c1c109437182d6452a07fc3711cf5009e03a802d004e02ac221805d24ca1ae43bd845f086a03fc12882551e9e4e8485840ff81fe4e84852825b218503fe7a5825b1ea9009e01380a91eae432481d91d50092057cc7a4027805a017407f91d9004e096c86240ff8d6e1a9c35791f51d0a429c8598fdd02ca05ac3e3940b1fe9009e016805d0d5e489c0ca8e8d23b2084c0b5901080070fa42508e79272a009c0018fcf20da421c83c84c102d61b6c805400380ea110c0014027804e419412a9066804f094412d90728007014404e926522aa009c0018029011203fc78b4e7980ea3a947518e791d5a3aa41288053088602c438f93a11cc53a461d084229d1b014402e91d90d5e4334862825b27393a1603a90a7216e42cc054844d04aa499273ece8d1d2247621b8ce7d06e23a12745c0a90156432a1b8c0b123b1005e25085ab2562174c30b86190c220e640d283e103de0fa415f8113267e5e0c0fb82ed05ce07ec2fd912f098205940b58327002e3a2c1b890271d5600bc74a437180760dc475d8ec71d7e3a6a1b8ce9320620dc482690010db640e2749c0a700ba1abc91391f501fa3f8c9b38fda9d1742247728ea720ad005e74580171d263a9c81791e9206d3a9e01680a700ba1abc91391f501fa3f849b38fd89d2741d483490811f961b6c8034017805e005c7498e9520463fc41b880a924413a56053805d0d5e1adc8fa86a701fa3f1c3e38fc89d2741948108fc5200602b49104017805e005c74980a700ba1abc35b91f50d4e03f47ea87c71fad3a4ea889032802f06547498371002e47a47fb4e93814e47640318eb90d5e160c8fa80fd1fc93a2e74a8e8b1d2654447658ebf1d413a4e7618ebf1d2d3a2e7528e931d163a9c1b1830712ad54462c18eb8802f01d402980bb2816455400b4ebf815a476275cc43713313a5675f8ea31d723a5475b8eb50b060d8c4bc54e1804606942c683c6a6cb0e0c9b25461895203f2930c4450a920fcc230523b809e0f1a3bac04501e51db63b68774a1070134079500f84c2017a7e0c1930e313efe055840d08c2497402e4f9da476117a7c7c5e330013df63b194171e63004c1e74f2f83121562790c39b085e631430e4c778aa611924a0c1890ab5153ebb089408483187c63b82410a9e119273bd5111279249613b81ab1f3509063488241230523f619e834117590dc67e091e91f7d))) (q (ReplayFast.packedGroup 6 0x3f94383d1e700c50b3e1678f0d00ea024c359c26b1dfe3c14788841100c61abc35991f527363c1c0b681691dee129c9b880fa859f09ac77f8093059e0fa42098f09005e1c1c78a870f04a617bc781470f84d63bfc02a91f300e23be40b381690e1d1c1e1308706859f0e541358eff1166456c2c982cf1e1200bc204805d0d5e47bc9088f010ade17242d742cfa40222cc23293290ade63ba049c0931d863c547828f1108a211347858f0d059e0fa42f188b2859f3b0c78a80931e0a3c442288f0b059e3e5e35780629e0b09ac77f816f02e23bdca258f069d87024c04d826b1dfe1154788816f02e21c3e3878f0683c7026c1358eff0b3611440f18f1102de05c477b851f85823c1a167d1ef23ea026c1358eff059e164c90881df03c63c04008851f1dee0b0478381711fa23c4228fc16f1e22113422fc5c91e190b3e8fa9227012609ac77f845f1e0e0b3c788816f28963bda22fc16d02d205c477b93711e22498c22684a10ece3c32167c093013609ac77f844d1e1a1c3c0b38ef90b923c040cb845e84d73f5c13580ad015209be77d8fcb1cb909ae7f18f0503f607cc72e8efd00a23b0c7ea86b71e221a9c7cb8f0704aa4e74786826b1dee058477d836304de3f8478085c91e2909ae78281fb1f2e3c1c12a8e5d1d861adc3538fd51e221acc02882cf03e63bf47f186e723ea3f147ec8f151df6057c28f937104d652241108f0b22423c027cbcfe323ea0b3c0b681691fca3bdc9b88f0b1f8a03ec78a8f9726ed147e0b0815f02c63ee477b8ef926e23c1c19f833901f601c40a0851f0d453f960b6816902e23bdc9b894891e213f8e3578ec31fc53f8612b82709d873c4c7eb80a925310b3e76182ce9fb7016c03080ab08120ff47878f09225e3c2a167cefd059e3f5a7dcc16102be3f6a167cfb91cba00b415f80a900b61abc8fa8fdd1e0a0b3c77b92211fc13f760b681691fb73f6c77b4fd582e205947ee4fc59f8a058c7ea8efa9fc73ee472e4fc59f723f140388fe19df2057c7eecfd91df53f1672e8f0704c63f6477d815f02ca3be478884551fba00b477e81f11f8a02a47814fdd82ca3c4422a826300a647cc0548fd79fae3c0a7eacfb902e23c4422a81691df239740538fd51f9d3f6e93e8ef89fb339740538f071fae3c0c3e387231d861acc92a8efc9faf07dc7824fc580e23f149294fd59cba024413182571e0e3c0c0b6816902e23bdc9b88f1103e23bf4016805b0d5e47d47e8c4a724c53f3e253939e9f2f3f3c2d58f971e153f3e250802307ce12a47854fcd8b560f9a7e2c02d1f893f2e3978fb983f63c12397ceff02c63c1c0b0825f02ca057c77b8f1105824dc439786e323b651dc7dc41e580a60b047e586a324461c2c00881e49f97002c00694329f931dec9304fc7888e497a0d4c01b004606a4bf5971107cd3f1678281f31df91c36386915501fa03ec160937102d23c1a7dccecb1df93e8e3bb87730dbe5cb27d0c395224d3e66925936a9f2f05c4ada4f57802207727a5cf031e6f080c7824f178b36077a38dc25d04221c6c2f04ee5820e0b62383c5990e0e403a765c2011e091c1e000800d0e0d1c3e3878ef69d8f4ae40ef4ec383e63c1275ed3212f79060e1b181829d7719241b8c68b06b24be2044d4db2df658b426c89a2800716ac00183e70ece0dc2001cebb000605c40b195a52b66022275dc5ab11660dc41f040898112185c23e916d0ba53ae603484229d6b0ad48dd804b01d9022600181711cf202226c9c6750c52364a756ce8b1d57247c2ec89989d53175cb404e8b8bae1ebe2ea89148e2711d426040898bca0222350c277316d12c665c84d519390eeeabd87af0d4102262d59377034a068c00f801b292a000c0b4817102c6174c97880890bde105c897916d2bba03d43368087064a091c1af83612ce65a9407589510e26175ca004089800605a49bb81a3011206942d585d3003e006ca4a81630bf607dc13b827b03f20d7c8a98e8b01e6021473d8213059b3c749df421391f6240426a89068113199c34c927e800716ac001839511661d9cad286db0b8a0eec04486630cca199c34c86970bda17ac1098113272e12ec8e89376842716ac2e28767042612c432782cd1d3761f430e4e95a9fa330a548cc9d067a312a258c5ab042607cc1238767072a176c9bb801b2c3e3a542588173026e2a44562ca8f158a175c582cc0f198a0ce46384ac58bae2a8e5508bc1068e3072550c341067a2eba548d61315222a8cab88aa09547175c6ce4aa18cea1f9c3f487410faa2a849148c6518d255ec6334aa19806301cabd8c0495232a6c5568b09160e2c0c74d8b04951f2a3c5488aa3068e2b12547ca8f15420ce455944b1896212d48e84e959d521d9a741c0b1228d084e2d587671d52084a4bfc97f0a9d084e2d588b30ece3a0c10985ab292a25540358247082a4b3c8169025206a08844a84e838b561d9c45983951d5610549678ead26ee525400d806b2c3e091c741497fac8e25fa741d83323ee45b429c8e831d2a41f44a84ead80d239f2755c5ab0ece2554109c213267d3a5619e8363217a258a741c9110bb225ba109c21330092556a4a820c811316ac00187670db61714044862308ea3a2c8b6968f214257749a2850d2f6e14e4281912f01ce4c9419982af02be155c74189553066153c74a834112ad25560c890490a86) (q (ReplayFast.packedGroup 6 0x3fde30c8297052a59127fac69131b93fc61aa86da9fcb16dc315921c9fc74fa49f1811127053f868e28fdd8fce3f6e3a0879123993f66c43814a9faf4b4c1ef4fd58036007c0764fd196a20ea45a94939920a269c06a89389f9f17948514fcb88a2151425183cf26c213727e4c339068e32127e2c58300c250f41d74fb9880e5f6c912805e9efb4a848f1928e8da702dc3694f59889a4dea7a5c1e72ddd3cee062953e9e0b0bb47824f378d2e0ccc17a818d26b53c5617b850f01ce3c4e24c847b8c3611e423d977e9e230cb410c956a9e1f1a448e94f0d86625eda785c665278d3c26242848303a53c1e31282910c393c1632581eb23925bb4085861b1e0705c42604f018c8e1a2c3414bbd97522ef257ec5d90baa2bf277fcd2b0bb22bfa77ed5f51b45093610c832d04993bee34b93549df34bc402792c49def0714a9e45cbb0da5d3c8b685ca9d975e6caef930727ba58ba761d599232e54ea738c1070526546a72ec5e32f9d3656197869500965fe2172c28b05ca038c15c48e385160b9498f47c588ea4c9cc3c849701ca037c1ee96fd2939019603287c50c56361c471873c92ff083c18548e38c5e1f145fd835d00c91f1603287c50c4e1a3429a868080cb18b4315862f0c52189c6b78c011b2a26fc08581eb22460bb426196ef05aa0f74b7e806502c604ca2d6c6670cda62922b8c57107ba16b23e5c28b05ca5bba3e2c62b0c5217942f18d94860f435c8578307202d1dc61ed94228edb0ccc0e1986e8e5f008400e80ea844f628c4d34221844e3d6479d82211ea51c9e33683788e3b1c644e289a9098e26d238cc7192cd2268a38cc4d529ad1c464c9899709aa2672387c6130c360b62386c06f04a2088c38f4707a632614c2e64235846a1c7415147058c4a5e5a377c8e309351bb630893128d8334742ea8d708d67175461d454f885a1732294c6d501b1149616384a7234d147ec2f922904221bb409f445f84ae149438f44598baa3672214c5d716110f4e10c85d285a3071ca274015815a0052167c54f12fe0d041a38956800f111c052843509d604fc37791f10ee21b0421480070101089e16790a9044e41ea167c22d044641ba137c32f2ff109ae146981483cb151c29441e38e0a1ada00ac2570d45003e22283f3095200540078f7c802b0fcc25480148347068c16881ee83bb1c1c07d40f98582077204ec6810c221732049c543088e3efa02fc0a700b90056a0b83ce800309ac77f80151e1e078c00080f91cba3f2c77d80931e2205bc0b8816b1dee3c1c77c937104be0b04038872708b2017a049c0151e1e03e472e8fcb1df6151c22381e304d63bfc02a80931dee05b40b38f071df2097c038809d0e02117a049c0151e1e111c00083e903c6024c785826b1dfe07940b48f0704be0b04167859307ca22cc2508f0d00ea47f20f2c0f91cba09ac77f81e504a63d2a0f2cef9002a3c3c22381e31f9d03e60008015081a3c3a000c0151e1e078c00084471e2203e47828e5c81f309ac77f80151e1e00042238f1102e23c1c0b78ef70582059477d816b26e2078c2a4805f87a603e2000c0151e1e078c02f8efb00023c1c0b6816902e23bdc9b88f11094e03ec372877b0f95000600a8f0f03c600041378e5d03ca017c77d826b1dfe015412f809d0e020b3c77b816f1e22151c22fc18507a70d8c7a542cf84d63bfc00a8f0f03c6079412f91f883cb005478781e304d63bfc03880951df2059c0b4816b1dee3c1c78884a703c909be02f8efb002a3c3c0f18f051e22018c35c877b2995017e00a8f0f03c600041358eff0e5e057c0b18e5d1df23c1c038825f00bd078e05580af04dd00062c980931e160054787826b1dfe000472e8fcb1df60b3c20a8f131e1216642a48f1503c6024c785826b1dfe01541e987670942117c04e879d22da139c29c85271e21117e1358eff04b2172478043d3802a3c3c7868017070a1db422e42cf81263c2c00a8f0f04d63bfc1f083e5116600741c6839709423c3403680752702042477b8e711e0e05a40b88ef90a123c442758cce800300041358eff04be076c78387071fb9000678986b300021c3a0f1c07300ea117c780409383c6005478780931dee058477d816f1e22151c2ac83f3094626240848cea83c7005478780931dee059c77c807104d63bfc02a81611df602bc0b68f0704be05bc78883e91f8d024e00a8f0f088a09ac77f84a901263bec397815f02c6397477c8f0701561f12049c0151e1e02bc0498fc90dc9024e1358eff28c23f9428f4015802a3c0c0498f371cb9005678980931cba3f2c77d826b1dfe094c05682cf07d2105c20c8f0b1e12166c1c1801503c611443888f110ed205bc1e984a91ded1b8e16094a2859f024c72e8f131d960b3c37186cb31a616444c546e384d63bfc0498e5d1e263b2c77e819304ca08147e58efb015a094c02a81211dee1b8c39187c71e0e05a40b88ef91e2201c425386a30e1a078c22681df1e163c342c988b28dc709ac77f82530dbe1c2c0ee81df0582164c2cd8f071e1605a41f29371094203ea167cf130126397416786e3289e44bc1fc8f0a8dc7010c1fc8f0b071a0f0a167cf13080a3c22049cf1304d63bfc04980a71df605840af81631dee3be478382c11f721c643719155000a476c35a8fdb0b266192049c09304d63bfc1678f0b0b360ff400a825f1e0e) (ReplayFast.packedGroup 6 0x471c09c81750ab6144c27785ff24313086610923722792e8613e827f05024fc45d0501386620cb4809944d2a2330742ea8c14a0270cc41968239167a4f3499480cf0cd60ccca2c89e51fc251e48ed91630e52487c8099511183f32d466481392f7a307ca55d6e927e203aca5596fcaa232cf49e69329019e0cc4196823913ca3f8480991630e661f6c394921f289a56fca88551bb0b2471aa88d4e10b7a16ec4bc8cb319823c1409c8aa32f79538663d8c7f027255ec9768c8129b7083cba7544d9fc2539a809c3312026539c51350138baa28827f0d4db16792d161f0944c93cb0ccc19889e504722d141968b2b0272199c3358b3d28b22d349e68b4f28f24ca48ed94db1fc203ac06096e906060d7c8098b189fc34f345a791db20f6144c7f08347163261e4bae93f0a9b751e499491db066619b41c994db22d202fc99793070785536e3088475304d52ae1c69878a8bf19aca278567076a5b3c89b510382c2156a59ec331167a16b44b84b3d8a6619b4333855b0aae08e4199832d066219aca708b3d01de517c0b08163098a60148a5895728b2118ca6d813929563e1c327964d05be07ac1f04f8786063e1a59ed10306620cb419982390a66538433686670ab605d410f951129b62cf489e8b4d1cca471c37a917d2f312cf626b8c13167a4e6e09c80d52735544629986670cda53f62318556a9c319b4333855728b2538465a54d982725362a70c4d708c631eaa6ec20f2e45536e51484d7143d5366b259162a7f704e423593faa817502c37f53fba7f66112a6bc1391fc1532e8b6839b0985531e06a8c4ea96f2cec7ca8c51962e27dc06a8ba696772cec50e80d518a12fbe5948a0b01aa2fbaa59c1b9038a0092a05c6df30b527e6a0589f9145552768bc908293f30d1c4fc549791e6249aa49c5ab08c60f82a3cc47526a546c60ab86f50de245f48c391b0a8ef05d4bb152c1815a0c2c0ca92c0a8d3144c9d1545f8cda199caa3493b9352241c06a893aa8bb5cfc59d5451819e5e22a23d1d128fd48fe737923f25b551061328248a87b5d34ba154338c560eeaa11c0a72895507619c9844a8170cf419c8a0aa78f05ecb8e53bf986a135461d53bd8c320a5cb2253a99a6a135468d539f971e27c40bd8b48a73b11548cb539ba2fe41b29cbc5db1fe94e561d094eca707314426a8c7291e723cc06a895ca703144c07b8ffaa0170ce4142900b29914c9623e8537264a52ca9bdc5db26e709942fa537184fe0d04996943106ce45ec152936bae5602b41299204a6cf11f4c58425b84be096c8455365a4c24c9a9adc44102b912fe23e80f502ce12fa9aac61509854d46be68e6ea60b0534b8e4b05a25e5132551caa3160908e629c8238a5ef199c32c4e9ba9c64bdc96d4239a60a11f433680f50a02059c262914b300a13049f483951d36192c9a882390b9208e40b384c502be000c13b84c506660cc4c63912b025a5d6211cc1672296199c2e782390be94d4633680f502ce452c23e980506624fa42628501072a13048ad864b1d360ccca6e804b003601140f793510b9e08e4c4053518b926332992c64702ce1302982c66d08fa125c29c866d08fa03d40b39133318d4be6ba9852b2a8d4bae2f298b4a5b70cf4bde52b99896319426a8c6e8dc36114185985b0dc248427eccfd90a0d4a76c3683e6a533032c0a5527f868e48c2931d5f51b2d498606f80e5004941ee287907a9f7300bc7dc40f984be03e2007c0af001d497e0579260a4b718ccad852558c46575283bc69b20ed3c3634c8f0ca4a70bc49a852358602197a913c68b25f115c63258570a447153423251678232459a8fec2e7311147e62b7987e833f067cc1e51f3805248d22d9c64b0b6547c6251941ca3d30534bef51e785d25fd26bfc6711afd36ae3298daaa3cb143498251e380de61028edc47530e947663279496a3a702d492d51cd8c56524a8e4c6252d1d36ae3148daaa07340e4b58519f852a57da8cbd4792e5525564aa820aa2d7104c2325137809646ba891c0a1319d440e18094c69e2f094c78b50e1830e0dd2866c2d325a5432e09397a09eaf1b7c3858f5725b143260519468a18b0fbc9b24eed8c2652da771cee307f65142771cee3080e3bb2771d103081a3b8a861d44121c142f61c691e4a16f0d7c86b50b38c2646ca858c739058942a628d90a0a14f0bf4b0850a38bce428a852c42325121082850c17b1f29422607283b90935421e1d88496a10b192c1ed9540a1030c04330507d8c56195a83dc47520664d4a83cd29d27c941de287959c9df7188c77d507582720cf47f04183815a060a839c3310d324baa837c2b301dd41b606a8156a0d7365c09c8a7aa0d301bc028809f288d419e32584c2a0cb17a496e4e9b8c3e190474d5057818e0a72826d4c3049d40ee198922b02c6477281cd03709a25af281bc9830996261281ad4d92c92268a363c0730d8d40ce2ab96250ab540c6320965e854f0a04153502f86be40fa248c61f0c261244a2e865ca05b1484bce502788ea4c9c24b804d07860e34b56502585165942811d19f0589408619b984492ff0cdc4bf50178efe5adc3e450118a8a0d9a361c03507561b0c04045fd8ac617f49e285cea01f1d4cb8e500b9ff61f9c3f6872b0e821d4c8b1971d251a5d0a804c2f12751401e19e9230a00716a42e9418383061f1a800c44525b5))))) (q (q (q (ReplayFast.packedGroup 6 0x25c428f8ca30a621f5c19b98828a630cc4b368c9f0b6e327413b806b038e575cc6b451fadb60c22274ca2509aa288a184c51929ad097633698848427179489885cc82af0ce4142862f019e026c25083330cda087c99382110e82445cc228157050a18bc19c82110e82611405b91170e56194c0a6821304ba0b1c39c874f06ca02b4128826d0e461c9436a8701030213544f580d9006e566212ec14d02ea02dc039872b019e014c07b972b251a04b436e91e10e0601ac94794cf2b3200dc0ca81b70d3e03642be8473202d084619c82850c5e1cdc3a682c5058e0d9c9b5836482af0d9c8d0874f30b61ce436e82c5242609640cb821081af2dd428c8b72813708e425083330cda199c10f854113ca516429880d702ae0ce412e80cf26522184184892b14161cac3a09599222e61140ca80b713ee13a480587990136147a274c33914161d04c2280b70e56566488b8195006e18bc1428b1b167a3e542ca84e8967b19b433381750ab6036428986d11ff647d4b954b1b8672282c39595990e82445c0ca862f0cda199c235848d202e16540ba855b0a263afca1845958c5e0ce4b4a98631f2a11542ca871a962f19b433385570ac2144ca49492b8cce19b429885ad2a7d0c2619c866d0cce24ac18489f5171a2df409c93fb308a144c3a0855b0e9a550a184c62f067215045058741222e611410789f713d627b426b846b13ce0c242b1857b13e2162c95883b3085d27de3178139029a5a547ca939d2341218606793290b5a24ea12ec0d713ca055c19c82850cce19b41968b3d0a62516411c84a1066621844fb82a50e521cac88e8735243e1d3488b9845297e41ac31a978b2dae5324996924108aa0974b8b49f7973e2e2c4f9813924521d143a386f70fda3f84a3b94c890c3035c4f281570472199c336853128b21284199821f101624ac43089f7312605d4809851329f9282e33686670e9a1f9c1b394771cdd27de19c89f5171a04e4c2287450dee546a495c62f0672618c32b81750fa61f442ad8741223a144cc228e6f13ea04e45c64861843e12844f280d702ae202c430862f06720a14333866d0a620ccc49585bd13c627dc73785130ab605d4b8e91a10e9a1d3c501c7410e721b8416249f797360b445ce49e3850a1f9c3f487410e720b1437082c69257087c25089e501ae055c40583330b5a24aa430c3330b6e16ec1e48b5a90170ce414293ab054a1ca43958735243e1d34b13984506ce0d9412980bb015a481407d41578cce19b40ab847528f214cc819415793ca035c333866d065a0ccca2c8331167a14c40ab89e30472202c43085ad01dd278e6398b392a46464c0ba87290ab64474b504861a8b20ccc19681570cce19b41988b3d0a620d7c7d285ad0605202e317834128ba3174631827f08d6464c90c87290e621a943c185630af6123ca928aa282af0cb44f286670cda14c4a2c80d709420ccc10f80cf26522cec1a086350716055c33a87e70fd21fb439587390ea60d9c0ba855b265e144c9b88cb682af199c2ed81570a264dcca18438b9672531c50d4157865a19b433385570666118c65b894111e5035ea2c8b3d13ca08e4199832d01ae055c067932918a1055e4f28333167a0cb411c945901ae2c5c5d986670cda14c45da86290a66156c0ba8157071619d42ed98dc871708e41968b3d06662794a2c80d71756199c3368531176a2c5c4fb8bb30a660e2c291855b02ea155c405836b0e9a1d3c39587d5055248dc0d5858115421644a27858d225e54a2405c32d17662ed440587db246e118c65785bb0b7a2ec41688aa090170cb45da8333162e27dc37c873302ba0aa419688610686218c864438b8ab605d40ab838b2885055e3f6815724a10e2e2ad81750bb60e2c3a6937306d50e2e379872b0f220574152860509da10ec5d241578fce1fa4395877f0faa0a9415492370c0a06ac2c08aa10b22513c1d08bb1091e16ec5d398e11745035e333866d0a62055c19e8a0b0a260e2c06b935114122ffc09c953d25b5035e19e838b0a82033c99480d687172c844f194d7164d035e06b80d5275e2fb40a6923e81af0a0419e8a03101a202c50489ff0c5239bc23580d101ae1f9c3f487ed0f6a1cac3a087910ea60a8c276971d24820e2c9604a0b8cce19b42ab855b02ea282c067932916364ebc50489ff09ae118c4fd53af81aa2f9c600c13931652c6e06793290cda199c2ab8b27163e135c2318b1a94170cf4bc58b2113c62c9c09c91c70c521bc488e9187243e19d418693410bb6181410784f3084a1742298c6470a61055e6008a0b1652550409c91630e521cc48c386f702ae056c0ba855b0a2613c421d8be28a6314c43428163275d5506067932917dd54fe06793291ced50f63cb87950e8e1faca1e553d8e8a1d1c3ca87ed2a9e13baa49c1751f29513609c8d5301aa2e2a91cc367247248daa20c20f2881404e19e978b06ce1d343a586f3223a47147f0cb8b238e27ca65bcb3109ae2cb2610c021003a03ca60fd30729552e8608880cc967b2cf4327866d0cce14cc08985570ab64fa4c0284c502c611fc16f94932b252cf633686670a66044c2ad980531512796198832d167a27947f08ba10cce19ac33683330472516499480cf28f24f348ed821f20260a943948733243e1f6c6108cb7183e28a265bc2a50e661f6c39886f70e52461c91b8a2b196e) (q (ReplayFast.packedGroup 6 0x507496d815b066e300c6ce864f0d0a144c278843b1a5d1e2e2ea80d702f2055c04d91630e661f6cabd8d3101ae055c0bc91630e52487c2ea809b0472290c0d481391a4d06a6a6d92ec82f305e404d832d035230ac3d585bb0b7a319c1688c64835306a40bc809b065a19b4c70878b18c91eae196809b02f21eac359c6b318c900ce01991ff24191eae0d4847501ae0cb404d81790472055c199866d0cd64c9c24b83bd0ad2084ca558c6b2d96470a0d4c09b065a05e411c878b18ca4efcb9481a88f170cb435941a98baa27946324179865a05e404d84d50ca606a43bec3c9257106a62ea8c3482f30cb4198866d02f206a22cac475264e61e4930838d092d06a626c8c1331c254420bcc32d0cda05e426c8a0f31c228442ea8a1882f309dc3369327065a0ccc26c859501be11d424b804d02f6035c0ab866b02f2466c3a6874f0de61cac3ea815d23260a9415480770c0206ac32b82490b0206a45d18c1f185906a623a98e10762556c9309877035261e22cac95931c2078e4ad85d512c905e619b84750cda125c993832d01ae055c199866b0fe605e40ae80770676191c0f183bb995e30ca19dc0df06660cb4335923d226e49840d3824883c719b49938475092e037c0268239076249848988217200505e637a917d0faa464c15282a917461804c7086570b02556a06bc09b06660cb433680d7166a135459884d9165a638459785d5166d035e2ca809b04720ccc0ab80d7170e04e40bc8b7508d6078c378877d02b6123c2208b6683c70ccc11c809b02ae0cc42ca833b01ae2d1c0bc8b8716ea11ac09c9187243e4b94277941d0a262c8c1dd87d30de6078a1ddc78b262e54ac24083ba8f17194ca6743bb87b62e44abd8ecb171d078e0ad843b16cd05e62ca809b04720ccc06b8b8702720cc45a3833b02ae1284336866b043e122423a932701be125c0728179036a05dc0f187370e9a1f4c1b283bb29562c8c3178285058a195c1298a1309ba09b4353878a87774c1ca4d8b8f2af62e420f1c7410f2261141868b230c0a4ecc98b41b5a356471a0bcc33706721fcc59140d784720ccc33680d702f206d426c8b56836b63845b285d5171105e611c833301ae026c50540d78676165404d823906660cc40ab866701ae05ec0bc84d5168105e63338331065a0ccc0ab809b0b2a0cec11c80d70a8a05ec0bc81390cda19ac10f8475264e037c24b814b0f560cdc3f98b19068e2d3c323923d24c244dc8e883bb09864b248b39005201a3a3c26c81b503c661721ddc66b08ea191c1988333067619b49938497066e1fcc196923d24c2199c3428683163208e406f814b079605bcaeb8b490776179c5a543bb8c5e16dc1dd82c11f791fce07284750c9e61e4a55838d0c32511c93047ab88ea19b419d8497264e039419883330b2a04e433594d7169e191c3d584c3071a49848e887f316325bf4b1f47f386620ccc2ca813902ae61143a286f70f2a056c278843b167d1eae07b810b1f262c6206bc139238e1bc437c86f7230e487c3d5875109aa035c5a087f30a261464c3b8b4f1632191c81086848fe713c42a58433167d035e9e3836706d60cdc19c80d70a261fca06bc0d730ee4e8c59440d7963e14c406b47f384ca49b42a5433b8b2a026c11c83330662055c1968667124e1fcc3fa8933126a24a409c817b29c61bc437c86f7230e1eac3a893c706ce0dac49e83370676191c342851309e2152c26c84330886541a50bc425062227be10792c293d717942f949e788ea4c9c9679089076252ac93096fd034a5bba2cac09b066619b44f784d909aa279c4f598e10b29284e2de85bb171e0b445c844e982c6620a0abc25d01360ccc274865302ae533a506d29902d24c7a0abca0d066613a412e8157125d2836199809b09d2055c49a86532841055ea28815694172e1c26a8b7281af2df419e80d729ad055e12e809b066613a40ab8b2309aa2c7a4ffd6fd004a15dc9f849f78baa2d422cac9f10baa27a2274c0cf0cda4c9c04d833109d2055c06786530b2a2eec4b897892c3927969f392f091e7109410792b08b2b0cc4274809b06663a42274c8f30472026c067815709d21654336932701aa27940bd833313ee2f9c9d781390a3e2fba4fbc8f3019e1654336932701aa0f24bc4989127fd27964d1978917d124ae19e923891e7033c33693270b2a055c47984d513fe5e2447d48f38136033c33693270b2a055c5028a512f1253c2430c66b2bae4f942b396f28e4b16f42dd8a6d05a229ba2cac66d019e165499384e902ae194c04d82392c36042c3928cdf09ae353c528813911e6218434f48f38cda033c993809b09d2194c19b833d0db658aa430c17505da04ba392c653013619b40679327047213a426a84d9145e33740bd8139316658ac28fc51f0d3f5f0c1b34595819e194c04d866d264e0222298c64f0d09147e19b86da89d319b419683330136055c067932718a25c3c28f8b312f1223ca0abc09b06660cb40ab84e90a3f135450b80d5166913a6336832d02ae033c2749327142513a6336832d0666055c06784e9264e525a274c66d06620cb4199815709d20afc067809b0472199c9938c49188e05ecb87810929be058cc4194b70a322cea274c0cf141a2cac06a9327182d055e04d82390662055c15f80cf0ca60ccc196866d0cce4c9cb0e84e91d22326c64c8b410272) (ReplayFast.packedGroup 6 0x5e411c8b8b02720cc45a6809b172605ec3c78b39169a0cdc19e873d173d097619880d725ee087c12e913d02f208e465a8139013632f41a28cc90bc6623496e820f084a4bb48c4930e868b0cc406b92f7043e097489e8179047232d409c864b0cce1cf419b97bd0e8a17a434092dd0a261094979425d8136035c97b81790c960cb4336825d075a11d428b8c6902f60d145d991932a161cc413286f712d2057499380770676125a1a2d2f701ae0cb428b83ad068a25a23c5c56f24a9145e1d6825d0136035c11c92f702f20cc428b817b0f165e2c3e2478b82f20cc411c809b01ae4bdc12e83ad0a2e1c968bf98ea8a2f362409c848f180e0d14392448fa3264654a0e43ad84ba026c06b823925ee05e4196878b0fbd00ee23591a925ca123c2698517086e161401d83ac8fbf25a432587de8f17097404d80d704724bdc0bc864b065a1f7c6348c61189e05ec430874d06ce1e2c9c18f052db12186235872b0efe0aa424783a10b0a4f94637478b82f61e2a3efc66722c61ca4398872b230e487c37b874d071604e46c4817b278e1f166cb91630e561d343c5d3d106cd0e2ebde92db29c60cdc6d18d892c4258e212ec09b01ae08e497b817906660cb433680cf01aa1cfc0bd825d07165134c59869f27a2359a39fd3271ab51c968b181390e521cc490f86f725b6471cb3698328cab0ce439f941c82f3035c11c866702f21964534417981ae026c33381790caa46dc53846558cce035c0bc86550cb22184c4d8a768cab491c06b8179120e0d14a758a56868b19b433581a988ea467c2ca417981ae05e497b890682f3026c06b8179246a29c20bcc66706620cb406b81790b26128491a8a1b14120ce4b368a7b0c6a278cbc341798cb228a206bc09b06620d140d480d709b2289206bc34509b2035a0abc4750ca9035e0d4834502f2035c0ab809b04720ccc1968331196204e439285bb0b7a32ec1688cb88e4b0fa414086530cda19ac392878b2c3a25dc3e28bbf0c5e48623c5c65312ee191c1f4961d08ea4c9c24b80df029644b426192c922ce40541fd8e8e8e4b54c465f4655892e44b4c3c41a9868a035c0bc828102ae026c11c866722c61ca48c3921f0e4a136432a9531243217fc313862b0351195611c815701ae05e41a2872509b2458c394921f297e1cac3a6911d043e1284405809b0cda16ec2de84d70caa1f7cb36878b26a25e2c96d833d248219d40bb81392552094422a88cf0e3d1f7e6cc8d59180a270caeb85948f1730244e38f051b4106a60328139061a13bc19b85130d0a06a46d04725868a026c39284d909ae2942392c0d702ae05e41a2821f0942202c140809b0cda19ac3c58725140a54c490c8a730c5629bc3e289008f1713641a2c0d702f2055c11c84a1066619b4335821f068a1e2c405892712521f7cc7092cf264e24cc3f98f8c926727f42ea8a068fe711d498b81710fe51f7e23a89fb0fbe23da494c47522c61cac3a687310f4e1bdc336866b02f6466c9e398eb02ba0cdc4948bcb264e125c3f98986925319b433398e112662ff432789289267175436d8d2c925336446948685087e4f5a493c0d702ae05e43c591630e621bdc1a28239124e63ac494492782ae035c1a2878b047213540bc89270792294a494c66709aa458c395874d0e621e9c527817b23364f1ca8483371aaa099432386850a26152c22b9296924f458c395874d0e621bdc2ea8a3d23364f1cc7583370db635523c5c34501ae05e40ab823906621e2c8b184d50e521ccc90f87db1252249c64c8a23193a04e4abd92ed29b6327a494d1630e661f6c394921f29c2287a493c0d702ae05e411c866d259e4c9c1d891630e661f6c39886f70e52461c19889290baa249c930896e9253289c6598c8f0272471c0ad8545087613c2493c5d52af6324410b974e91272f042ea8bb88fbf61e42ca8497071a467c1f047ab80d660823c5c23906620d1406b81790502055c199866d0cd6458c394921f0f1611d4c708a1f18f604e4186896d264e037c0729307092e52ac5db82131f911e2e26a8c9922c61cc437b8729243e461c26a8a230272471c97688f30f071514278434581ae05e41408157013608e4198866d043e1e2c3d58c7d1962289444998e10272326c2358927177e458c9cd87290e62461c90f86f70f064b94277830d02b6123c226834501421f7a493c3310472026c658866d31c2326c235817901ae055c4308cbb0c560a048b187290d4a158ca7347ab8f16026c06b817902ae08e4250821f0f56249c09c8cf5101626e45fd810b10c2539ca768b05318d249e06b815702f2458c39887830f16026c11c866d14662994c708a5108d64e5424747ab81ae055c0bc91630e52487c8c3878b0502026c3368667061a507496d8337124e1eac5198a0514e66384327868514a2144c8d4492781ae055c0bc91630e52487c140830d066e50743c5809b047233d45fd95d713724ef43fac10b05da4cfa3d5c0d702ae05e48b18729243e0a04186833725b64bb439886f7230e1e2c04d866d0cce056c3fa98e10f5610ec97284f128d235723fac20f1a06191c342851309e2109495847ab81ae055c0bc91630e52487c140830d066e4b6c8c3809b0cda199cc708d13275211ac32396388f17035c0bc828102ae026c11c83310cce1e2c65c8a6d1b0a04e48b187290e62461c90f86f7061a))) (q (ReplayFast.packedGroup 6 0x1864308916102d61a028d4ccdb286a46a291ac5e5243546a68d489ef242763e4782920d8432332a905c5d5130146a64f791a923ff0d6c96551d1851a0bdc9ac51c38b524bd24f7d43513de122c670501f8bca5eb24f7c9ef203e175466b84d519a146ae2f2868b24f21a0430981690a0527be78289eea353341c8cac4cb19d93c162f2852d1e0a49e43098169305946262ea8c74a2ff1754611513d8c320a3c883c21d2fa543262eb89d4a0db175c569506b8c8e4bfa819ccdb1fd7191c34585e51fd61b6a811c5e50d161824810cfeb244d407e68384d519f9405e14091cca02b1f4cabd501383d647e2805d7dd073661424f7d43513dd332e9618e9b2fa527be8058ccb199e308c7f08cd719a611ac66a9013178a192431585650d1617942eb8ac7281a1a0419b851313de0a043b68b5093df1ed49038743084a27bc18550138c5615941429454a0171754805409d8bca1a2c04e85cd02e21844913500b8bb22b44802c2770e7d3ffe324940d1fd705c43404fe1b19245b48324fdba216441c275901e9f7b05c4be84f93877a500c24e408d811a4e84022849c808f02349d080470b213d4617b915299cb3394b488d069e4b16a430e4f2181ba5a7a782c52d26d13a6e2ba842e9d23179499e4e8f85fa0dd2746c1cf049d3a2630d93549b27188cbc64d4f8c36529a6a2c50b2635345e286934299bf515c30994a699bb0cdc1864cb789ce10ba58fcb1f1fd532862db9812993f1a5c3824c7d8c360ada628c50f0aad2c66287932e863b187418e985085eb039c9ab861b0932199417a94a7065e314458c8c7c993361442e94c7d84f65c5263dc5d51a652abe61e85d9155d31ce55285d91845318e2ea85d7154d2c66844981907622c62628c28f26ad307e14282811645305e1db91830cca4d3a602c5db1d852fbe348934697cf0d7436d4bd185021cac91795a90f912f2eb3c8af309962baa5dfc17127e60d7a5ddc6630be92ed633185f29767198c33485569763363c28c8d9a975761f49004ba380fa00025cec04300d92e1e64b8cad099232825bec06f00ea3c925b9c61d09fb13f41cd4b4f94f629a42908a609697366c6bd8b41898e358259ec1392ccd2cee196831e9663143c24f4b2ba2361272594d64d2e152c7e25384a921ed114e02b845324152c6e930849a875f123401c83ae9633446cc044b058c3a120e242848295cf44a423f952c8907120c0124a738d1a52c40b1855a944b47a4bb487de944715dc10b85ce943f1664384424b865a08641254a1b829212140664a13a2965aca507c4a730b5283666a8d17074e34da505c0a924ce4b7a502c66d06ff0dfc1be49fbabda36724f3c5750aee498218cd4cb085e042c2ba94070b9e0c6479049e589ae135456740f5828a14e407a49e389a2135c57349a980860f1a4c7c47d098124f622495069267088c384492982ca1a12493c4a92fc5218634282ce8fbf00ac053805a8f4b58544c7477d80e601bc7a8473f8d165f52298c2192fad13a625184a71fd10a96152838b9a720a9e2ec8b0c854b175c746425d8bae175499c42398cce63720bcc66d0cce351206bc1ab245d026e14b927080774bdc06b803b013629dc0e392f701ae00ec04d92f114ed026e97b80d7313600ee04d80d704724bdc3d2825d06660cb401d8c690cda19ac0bc8d5b054a033c39f42a59b1204e42478c0710c227120bccd890272199c24480d52f32123c3948731180e461c90f86f70c9e0e2a01dc23925ee035c01d81790792363a0bcc0d704724bdc3f9803b807605e4244813925ee035c04d832d188217543be403b84ba05e406a84890f4a05ec06b823925ee0cb4333906d0dea1bc437b917d0f02461c3a8919306ce0cdc15291a9275a144c01d8bb30a624e0a01dc03b054d0a96bcc8c6082f31e940bd80d704724bdc19681791aa6313c09c82a4861b18c428c8676854b0cb411c80d725ee26a43d28c4f054a0bb4506825d0cce62cc7fc84e91acd0a9632a8bec82f31e9406b823925ee09740bc8333065a19b415287df061a638499380cf119e04e4247989d1819233e6c787f38baa34aa186c17b061a04e45ff93270672033ca1f430d88ea05ec99380cf1d36123c608895317a2191c06f8497029644b4261816122ce0c323efc2a50f4a035c11c92f704ba05e4199866d0cd61f7c4de98850e491f7e17687de854b0cb497b80d7054a25a219dcc6f0baa3102152c32d25ee035c23a825d066619b43359327092e0a9413f87f317650a963369327019e11d424b832d25ee035c3d2817b04ba0ccc3358861054a2ecc39895bd2a161bdc639826502ba191c03b833a90c311d499387f3092d1f7e4f381568f8b408c1b347a58792035c97b83310f1f330c2fcc5d51925145e08784c2875b04e49cd97990a8a59ac394436982f604e432a43458272507212ed2f704b90c367ff83fb1d1109760bc80d70666199c11c809b06622d341968b3913e62e4c0bd8b8b027209745c58b93061a3f6c3a687a50fce0da42a5826508ae17e42ed85e51b262e7a186c337067a1b6c5cf425d86660cc404d85130cce035c11c8b8b172614645cf86470d0a0cdc4f98b4d02f64dbc199832d167227cc09c87410f220c341878605041e13cc21292c282f3035c04d823906664bdc12e8b93171605e42898519298a2e7a0bcc33301ae4bdc196825d1672) (q (ReplayFast.packedGroup 6 0x3f7e285852f0ab53f7626589a49ebf0ec49304f37a45e4d8c9204e8f83da5d6a675c06b05ca2edc0818024999f07acb1a4caf8c2e279c8448131020616a25dbc1e703760822172c1c905c92cb61ed987895a30cb4af54acdaa765724b4e4a3b88fe59fa501c0c101d927be13f960092b30d34b0f494185fa2eda3cdc257242d1c962ed81ab1d851b6e1a397870a3204e47ee469f89164582179c2f302c65a92245c69f203e28bc2458a030e4a1e6c4a08a3b12b2175c56685d50db525661a38309247925061a38cfd1ebe0c2417a8cf716b63f249a287292bc11e6e6168c2b12b20bd459685d7154a3c341988c291282146413f97870fc648b43f3472594061a7c80f8a2f09161a6439289ef0f3628ee78698f88f371a6451d83470c5e2b4428986770f361f9a568d077130d28ee1a394d70a42144c2ea907b199927be1a389ef195e262a4f7c9ef19ee599ca6b8ced0a2641ea392c7251859280e34f8a3511ee0bf481d90c88e4b143c31186990bae457c552448b945e407c34f8725178e122c26a923c8e4b49b481987250916280c395879b2f7e175428596a316a1280e1a3862f0fa61f9c91b86750bb65eb412e479b8e8248a42ea8139199d1c9667084cb131633b48b8922919a61d0c8be97bf0bb22d6c79b8ad0865f175c56a42f3865e0bca384c18d1d1d1b86295898e8d3f084c1dd869f203e28bc3849033257218bc3cd8a030dc205ec4c487250a26535c33b8cf50fce4d1439580cf01ce63f2392c6e102f60a143178a3b24521d0c3a387410e721fb4392852519d528ee09b81392fa233d2370c2850c5e0d9c91c8f9523421f143a685b7094e1b82501c2850c5e28cc80b84cf0a8a1f8c33b8ffb0b6e1f9c50187e88f3728d467e817b14751c2680f8213077640cc95c82850a1e1a5c2a0862f1fbe41b43cd81750ab6144c3f186770b6e1f9c3f487410e72617c16285d70e1141b614285410c5e405c0ba855b0a261f8c33b94310b6e1f9c3f480ad0e821ce40c0985f058a45fc37f5017850a18bc91c8f952d2a46843e285b70a26176c07b84a703ae28dc5098a309fbf143c34b8a35147605d42ad851302d6535c67b84771fbd28ee32a901713dd28be10998f6913f1a5cc2a469f84260eec80f8a3b0d3e5c3c66d961d178e1284836889f02f648f244fd5ad145d1a7e10983bb206649b434f9189091615043cd81770c5e132c2ea85d7113e227466691a924521d0c3a387410e721fb43a697b32a7639bc1b282532b1946a609b81392ea6333a3cdc2850c5e0d9c91c8f952d2a468432a87c50e9a16dc22a84a702721d04293985f0f3645fe38592108d3f49b4317821319c231fc2658ced19a617648b892290e861d143a387410faa1ce437b87ed0e9a084434f97b32a7639bc1b2815b0b3216fc22a87bb28f545c609b975313dd41b6142862f06ce48e48d087c50e9a16dc370c7410dc140ce8bf8c2c9477407c3178213186634246738a3b190a58ac2658cf3206650743a187d50e7255ecbd98d0b03ae192c7c75033826e04e4ba98cfaa03f2f3c2ea8bc48e4b0a1431787370fa61f9cbd982c72af619d40eb80f70e4a33fa7e4c347223a487c8d385131f92611280bcf950caa144c7e4c1372fa132be286847720ee05ac7ef4c138a1e4fb25e9c74104212ede34d93ca93df555c67b47258bb6284a34fc657246e18bc5e9452da06628ba1ddc3bb176e0eec7e48c1287770eec19c8caf17a5084ea1a82128a3f489c93c861502d60c82109c2131a0e405c83642138a3e084c4f7852d0baa1a7cc7c86db9e1a333a34fc52d31f2139c109852d0baa27bc3458a2d066247f477d8725184633445e291710b6e04e45a887d7066e133c92a86db130914b6296869ea02f407c1094941866e60ba296c9ef0c46143cbc7852d1315084e8b0851f04251a7e7f591a88a5b19b41b4c68b06d1147e28f868131f1147e66985d90d022b421b4c5351281084e95c929913de084c28f85d516a2308c93385d519a217941b4850d264a133c666436999a205ec3458369199e503409c869e8a3f084c2ea929913de14b45a88c230a3e1c962ea8fe119a9147e14085b70c56405c90c84672f21084e94c8b5b258630b434589ef146a084c67e817b235200ec28f97b7019e1c9467b451f93de4d1467b81390a3d084e4f7868b146a30b428793cd19da14b467b813908de084c06791630e521cc48c386f709de51dc8e3421393de143ca53849f0c2e084a94cd2992573462463f5299a57249b494c92c113de63e4073868b0e0a5eac28683698baa333c6688c2306d22f12960d2b924da4a6467e8c2d02f64b04961cad10bb2334a960c9ef01ce1a2c19997b719ee04e4bd58655179d4ae6905898aa5331a2c4f7850f0e0a3c54c7c898aa51b099439f518ba31613ca938c5d7159549b651a92678baa28b2805d00b1995495617e98caa1d30864ac350dd88de5d9a86dc4752cfd3d8688d84989ebf341caa98cfc8a5b143c3468477305a14b4aa34f5d9ec23d7c21a84311eb93d7e86d843d1ebd3d867b090e908724372916c72b0b020a8a34fc3370d3d45d6af391e48d1f2e74104434f869e0ca434791752459484e7ea82baa35333f42678ceca06728e42658a3093df50d44f791a919c2484c81952518a6a53128d4d4351fd646a291ec5d519a14586b7f8d068d03179434592f50432) (ReplayFast.packedGroup 6 0x2ca4964cbcb0bb24ade95b8d13099e343a95bc4d509963472682cd0509aa59f2936cb35067a2d1a65dc905197546569ee82dda60e162a002c26d000a0b743914b0b876e2c2a8b8c10706ae0b52540cb610bb22a02541c2a316c61764541514f820e0b52836cc45099e3122682cd5d099e35320f6c1ed1a0a068caef865301125854bbb977122363c540125037abbe0b8c14581cb226a163415c856b202e5e525c1d32b0ae2130c2c5838d17053c563279784920b24140bd89c29a0b068caef82ed1a0a5ddcbb8911b24c25bf401281031e2a033278ed14f19b13c560af812e9d5733442ec8ace9b5727542ec8a2c9a0b068c32981ed2656336c085975f0ae20f841c6858a9707162c95b858c94bf074c52f4b3b817e03ac0258a5e96175ddc2c586170ada2c6a52fc5910b1a0ef498349a7a06e16ec4d345b38c424c1c7cc858a8b574bc40d145718ad62d120f6c1a30c9a4f94a278567009e15c40f69079034515c60d193e5289e013c2b386210ae107b6bbb960503da49b22b8c5712eee11d4b88457187824cac2d985ab0ae1068e3ee81a28e3319241ae85350d09068e38c906d03462cec83b900f14be262c2dd8b0a94bf11d48ed932928f260ec1e180eb0726472238cd06d1676068c38c907705da3c547558dab19c24d0c5c1850f0c461a5c52f8277260217d42ed8b0b0b7628d45ad8c2d067a549cb4a8675035605d43f3820d0ab61cac2af816b1e3a458a585cd0509a235e252fca5f0b764b0a52fca5f161541b62de85b71676068c83b8a37201f143c9994eab8a1e407c0ab4bb7961e176469d4b3b976e068c59d90771d5633847eecfdd13613ffe52285d913b93d8e57685d91a293aae0d18b3b2b7e2edc80f8eaa9ebf2b042ec8c8e99ef240c4cc807d123d269e4d384cb13653386231919125124c325dbc1a3167656fc12e4b3b96762edc2dd8ce1232a2cec5db85bb20ee068c4c585332de12ede83b8b3b1a0a135c6af4b83998216ec63f4b3b8b7a41dc2db8a378baa33524fdc5bd29e5263623497b88347068c3eec68b0bca3ffa0d1c98d1676270438c898d167632e453687dd0b7633f451b907705da41b45db806b171e34bc5c1829313f633dc0f38cf90a7e068c7af810702613d7e697815f29864c747b1807d1605068e03582ed0c4604cc09a810301ca068a67cd3451ebe577267bc20b04ee176458149fb8a2627ec6c284770a1a051c2814b8394da3674632833d1706471491f93510fda05348074b838a2627ec6408d849677263459d89cd131a2cec3ee85bb1a1228dc83684cf1af92cee5c1898d2d162e0c67b8cf9146e26344cc8b3b126e1db42ec891e9677240c4cc864f05260a7c8b892c90bb2247c10c8b3b2b0e0cdc3f691c4a59311d42898519098226ec28692c8a2e30d5c1498d7382264cfa6a4c2771f3533e651b8cf717062634481817b12ca266419e8309137617649a2891f019e1db4bc5893699ef2e0c4c6871912f132be2ec8ac0970741dc67b8a3705262e0c17687dd0b7626342678ced00d6347c2ec8caf15e933de67c8cf7146e1f742dd898d099e506c62b8ced02f60cf45db8309170235acae9978a99ef28dc3ee85bb131a41dc8369877185a055c51a85130a1a41d467b4cf9946e1f742dd898d0e3231fc8368cf8995f09dc1258219195e5e9c3b385d299f3133c6544a37931a33e451b8d710996355a69bc5d91a5d33fe8b88d7c99f3263451b968899c7176468f4cab8b522ca251bc7dd0b7626343298bc7146e31664e084d513492e0e311906d30ee61e49c283e08fbb26343ee90771b3227242678d7920da136468247dd931a41dc32987dc94bf176469b498d931a16dc83b85d51335263683b898d14be16dcc4f84cf14df17546904a5f85da193c738498d931a16dc83b8a3714be368483b85b7099e360252fc719131a0bb40358a370b6e41dc6558a5f1ae6132c6ac8bb71722319c5378b8320ea4d44ae98d869707144c2908c811b0d297e2db9077099e135462c8d49067a2edc5c1828114be05ec2c0872c995732ec2678caa976f039c5db83b128253206be88c2f82ce057c0994a3780d60bb4c10816302ca5df24c6d0770b6e16f4685898d20ee16dc2de8cff146e0a4c26784d519de338c327862330f24b4c1f04a37a0ee16f42db8cff185e16f42db90770e3232042678cef09aa338c0ab98770a1a144c51b907519f14da613294cca6c7086419b8b3aa6af142c33747198e320d2e194834b2cf51c661a88719269f0b9c13d818b06e91c661a8934f267a1a64173827b31960df41ba815f02ca0584aa4976b0e1e079c89280030a065c1c9f19131092e1c629aac4d516054d3e13d91e6a687342498fc5bb1b4d4bfe4fd8d84a5ef058416a52f3b09e2e3a965c4770a1a4b067ec80c10a0d245e0d88916a5731a5c62852998c4611dc30e526d8c46446cb8842d785ae048416f5267ad0e355a92ac045049d48f69089544a02f03a480b523382d6141a916cced099633822d5c5ab0226419a908d86b093147f633285f4a353476c1e19478a2ff013cb1851718996358a8afc16d026543364db84cf138d432614081ab246541de0f5864d1f1d41b6176806b30ee0594c1050338182052a0d1c1e7034600941d890cd083d407e176806b03126082675c52b2b452ede176806b176e0b94675802501ba4f6a80bc0e10049)))) (q (q (ReplayFast.packedGroup 6 0x261c4c88519131151c605d81dca18717c42b04007816e001a774c38d22b53b9e7748411080a102c7734fb3a8da51c48614ef39de653cc1f8840321e93bce8788ed907ee43ba51dc56f01b7543c51d8024804f02d406d972a802f005c0138fb29dd33ba420383ff1de53ba6774840d22115786b5f8920abab04bca0a55bb8d325feaadbc61b08f2405c15d54f39db60fac76e4981a9e60e3cac948f792262604adb88f6a8df348c6a085211a551e96a3787a4ab270a44ac9546fac2a51ba63ecc7d093556d629f89ad21d5439eada85990b36439aadad0930b2e4272ad8c42d0a2156be66b95ad8bb22b4aad4c5a90b9d0f1602683c4ab47008400e80eca57f4afc15e55958bb22602a33c02b00520002957c0a70309430ea3694669da74e2403680e905793b3e8618ecf255e3b4aa37c9c5099a26d2768d46f1da1564e80b82b6a877033c8ce4ecfa8760fac767513f856a0adc025913eaa47548c15e46e18c9e042c3705307a60e5bf49f85589ab123272ac6c4d1136156262658ca8a37b46f44e35305a5b64c148b1557f8052024a9cac46326193d46add8bea988b4e54a9d4b7183963d425a9cb5309ae13445b84b5396aa132c5a94c25984a1344622522d88de56ba5bfcb7f16e2133c5ba51eda3da48b200ac471002907b6bbb81ecaae3601c0e5981aaad705d4aacc5132b65555e4b884d512ed554e34b9476aa9f26542688980aa9b06fc2c74c9f8a16327aaa4c3b5052149b69368b94aa8f18549fe83d705211c0ea009192836f1c0c0db554586663beaaa1c9032ab225e2aa0c3e3072e125a790c28d1e4115c62b385708917194c24552f98a164be20f2c44703c93a160cc8e84a57b02bc95e5001814e4002a9fc5331e5d4bae34592ea9a13084c6844b7d80e22df2292c6330a4911c605e8470aa7b0c0409751d980424762813c641204d3f160168fc48e1b028c3864eb585163ad27d1c0531f4524f612b893ca3a700ac8e952bd888a4af24f2c9e52e0554b60f48208aa53188c28795258d2e4c024f2d70513ca13645755523809a4afaa8dd24b2a2301341e3550b874e0e944c954eba9d64d4aa84c4d71355541e1d383a5186953f6146973101c2436a673d4fd19e6132c67354fd89a2135c6a654f38392013415e54f1a02e59dc15e54eb87720ec480b94e1a236529aa6dc1c704ea0832a6bc0590411531eb4589c0a98b01ac98696af078d3c8617b832b1e425cc2a5bc285062152c64a684d5128d2dfe26a84cb16fd52ae19882751281526e316862f17e5524e09a80bf026551ee4e6894f068225e2a34c3e72ca951761299810a8ab0d7c0c781728b5f16c42d7984b2d554bfe1dc804b093d421e24c908724c14a06aa692fe8a7b14f49405451971e13545bb4c0b8c5e18ac6054b3b84ee0ccc59d86a0a89b157c1034b3ba22a070c59d4507828e141a14dc29b0902043c0a180cc9fe70424ba384c49f0b16dc4d84f2983fe108a78ccf851e323ca47f95267ab2a499a5fac62b17e9089e11385b718b1511e6b284d51b41286e14d8a1aa88701ac17e943f84f62552a10c3b907620a42a03c64b302d500e23a96aca7ff325419c8c42a7fb186cb5653f382e205b426253eda7fa2512909c28f24254f6e2898f94a7ab0bf49ea47718c961dc25fac62d0c5e2fd29ebc1050ae128361d18a0ca2eb144c8ba53d1877a0ed401253cba5964d129ded3290e5e46a29d9c3b5051e405a9d7c3f91db54eae299907aa1b7188c86d53a3a82a081a0c8c4d903214e762ec8bdaa72b4decb4e53839a6e2c0a9a7c6290ce94b4e394873522f547b626884d71a8d40de410881f23d9407eb3b826a9ddb135c4d247198d161c62095c7dd02553b960b28374967755fc103435d86ba3b92326c42f25610e4632786210ad24bc4962934329ce577c1b797f11f320e441498c988b5706f4012436fabbe0734012436d8516039cbd441eda23616aa0d1c36d06dd04ae0d1980d034607b409594cd1d963fdc3268b3b31c64bc40fe81f1021a3bb416a816901de033259dd01f19c11936765864d289e07ac0fe934e8257068c1e4812a8b574984a53412b834604acbbb81ed0a1e1a5c31095df17065dc481b911b2dfa009459d85ab25e206ac98d8335021a0d5c0a180cd25a6033c93097810bea176c2e498d1270626442dd9754a7074e0c2dd84d113654e0e52f82a9130e1ca488e960726d72b2c2ec8ccca5a7571c83cc3351df52cee31085672e21297e53e89a78bb22d422d5d7770a1e11d499491db02ae3c5452f80ea8257068c1e48653034607b483c85ab039a40dcaef89a716764b14ba49179293a0a4c1ab85b302560b4e1769038825704ac08382d32d4d04ae16a81f50255269e0d181cd206e07c40ff81fd16764dac2c5949d25a604ae09589a6a6d718643089307269f043416d4b3b82262cea969c653020e40e25c1c351269d04ae0c4812a9677193c5c141eda5a607b40d18ecb0032577c88d83b726d6040c89a8b3b09354dae96981ed03463fdc76580212c060edc00c95df22364c4c30885912f063c0c9b5535180d60bb410652d3a5a6194c9a8871ca6e3176468d536b8b224fac100858b0b224fac308977aa6a307b40d18ecb2687008400c95df0c4215a4b8552d383da068c03582ed25a609dc0e3820c9573321c2ec8ab8a5a7068c0f68ff71d96006431095df0ad2) (q (ReplayFast.packedGroup 6 0x431a8e8c3330656178cba790c72e8a4e3c14782b8a27f0a44333866d06560ccc88694070ade178cba7988f224a16ba886c29106560ccca79510981ce441609a81610261430e0a28502a16343e41f690f28923199c24893529fe70ef4aa44f219e420d1c1a08c149e432e9419e8bb89dc717544e54cbf8906140a32dc3d70989100679485fa87d70fac32d90ef080243d21f5d0f907d643fa5fccc6b197e0ce46044ba997522fe2386c4510e192ef631a867521621fa25d4cbbd068e2ea460c4bc7978e58a4a744b719a1634342db8d08930316ec2de8d5e923b07c42fa48ed9dc62aca156d5ef130244241f9910485230a44a1c8291055a3c84146862516e223b41eb8397123923b65b8829100d60ab4790828d0c4a107c1c7924b30da23b43284b7185220ab45b8918f23a23d8e5598eb909ae0a92779cfb315653ae67b18ad78baa175c56b4ab3b1f24b0a4c0c3ff07da4432476c3d71fe5121e47689811ac10ab615681c321850ab61568661227e0a4424382ad15663ae47798463298a3382779c2ad05221a7c7798ab3054a135c7b14ef385e61a7c14882ad15660efc1af8ac50bae58048674eb9855a53cc6a7c5e32b7131f62ba970698bb18949ab4ba798ba5b6c19e8341174d2ace0738d4e890f07249cc42bd8c225c1a156c291055a0af40dd81c930310ab62438625055a2aca15ec2bd056a0374071828f00492ace2ba80230d225c1cad8866e890f121c1568291156601ac0e481bb0c4a60642ba80212e0e5cbc2168395083a14442f8866f041617ac89285ce95670bcc24381cb039206ec156835f05222b1463e91eb03960efca79869f03765c1c45984651de607fc2fb85c913ca57bc85a4a1d943a310c03e8ab298fb15d4c0c448785220ad4147848700d64bda243c2b50c320ab42c68487054926061d183a71a7123b61d283a71a31121e2c6869f13ca136426b85d71aad0ab614880e7303a06ec15b86190c2a186c312898118f90a4614882ad11da121c146935922a60724b9895a301da072c34b84631d72623c93a9468890f0a4447686612b7e121c89fc1cb2e11121e156829111da118c34b86252636623c2fd850b1d72194424381ff2149121e31282bd056a568c24386192bd53ae675c81c90376118c34b93b30bf60f1c7944eb988c6548c75c92be91db450c47681cb03860ab4878c9512bea175c62c4c9984ba3262863c21d2e9d23b61568291056a484ca9188ed257d32661af818f218d23b603486190c2a083410481ef11da598438e48ed87b655d42f7841c855b0a4464c81bb03920ab488d94ea855b32640e481bb052218948a190f103fe0ab415b80e111da25ec80b911b0762125c33291fd0bf65d1c20b84c5284123b61488c9905e606ec0e4914321e207fc15682b7227e326414881bb0392450c87881ff055a0adc07094f108ea070c179835f03fe47dc0c781cb07620f5caee84972d5a47f430896c70b920b3c47690b504ba431eaa1903ea16b42d486382231ed90ab630d82ad18fa126420c9502a1e343c415b8625202e446c1d88d83123a107aa10c5a90bc65b7289fc0e1022a0d7c0c790170762577429f903302e543c6156942118f9326664c90c384ee56024bec9c502f625f264cc2b5051e186c14894eb22a60bcc14882b50c36186430a828f057a03a431295471da626064c08c989da760a4aee90331da50a46b01829087d70fac879465b87ea0fbc87845a79a4a2f5c1a08c888523450c148828d2e6225eca7e95a32e8e430c81c43c58baa2512148d7a50cb60f1415b861505221556349865c85230f1415e82b703920a440dd94fd276640e21e2d4fd078a072ca918590878b53f4ad183c52286196c31295970aaa169a861c6252185169eacb869f29fa568c32d8625227e169c2a69039218760148a584c52d3e543c1f045a78d2e18948618fb307c2169c1ef513fa9fa3f5489f82ad25ed565e773869e9a9f353c15b54fd8cb6143c312931aa597579c965465b8cb6580cbd2465ba286196c04454f3ae9e15bcc3685e32e954ff61f08fb2a76700842ba80ed056e5cc430a9707072a4ff232dd6030cb54346aaa89ca9fb3435c47bd0d107ea434a32dd1430cb607240dd95930aea446c3128fd9051a187447b865130da178c1ca84652b2d23de8a181c90aea06eca7e88f703de10b4bdb85cd0bda082a7ecd1431fb123deb98828d23aa5d1c0e5846527660e541c688f729e6136415254f3abee51562ea8996a7675d1c4bd84c49fb3196c0dd81c92b26072c34f8575043a174ca79846513023b8a767c0210a1a10b47ec497b82ce05b41904905920a25ea32dc2b50c2a3b3c32d8088a5ef0874ba78f0f83de0822767c2b5057a3b3c9d985909d9f0ad415e80c322a60a3c80b92f702960bcc76798291da714fca2a4ecf8c4a0ad430d86190c2a454c64c916d1e1e1a7c15a828f0c4a186c30c861522a632644c08ed308ca3b3aafac5d713954bde21692caa487490c6c85263924217644ce4efda5ee0dd26c1c3b107ae107a22cc4591a6934f62ea8d409247176469e491d87b20e64b6e490dabea3bf493185151b0523b648688ed121e247448d86db1245580e9c4806d007e0af2b00c3a5074e2b5aafbcf5d1a5d57b6a3c924b235157ae2178c9886ff1a641bf45a78c4a083402582ad0376036c2d3820aa9e75d3c45948f791ee) (ReplayFast.packedGroup 6 0x179415786531e5a0a3c07180230aee306e21785cc81c70abc79691530396179460d82b901c6037410e95a8851f072c7828cdb051e1cfa796c3d91e1e072a65ec6a1197a184463e878f2fa53c3e34585e5271a360ebe98611204132f635082bd885e0af260dc619220d2fe6bfb91ba95bb06247ef4ac5803203140888f151fc6284e0b8933e91bb2c140f3924c85ef41b426584d518a90abe17182f707b20abc17181cb0c4a179435086112fa617343c7c21d004610ba157c2e303961a2cbdb82af2689147e286932485ef0b8c0e582f70ca618941ec851f0e3a179432392eb20151a862f2900a8a3f0b8c0e585e50ca60bdc90d95b920710f6619581cb06b6147a19dc1fd0e7d072ec0681a505ee0be40e58a151395072e19d81cb034a0bdc17c83d92a8a56fc34f8eed09ae62421ecc1a505ee3ab219dc1a505e6072c17b82cf07b21a84107821f034a0be417981cb06761e3c6d18c69180e237465e88df0c6a445c7fe87430e8e1d0439c87ed0e9a5ecc8d3953b06ce098422a92168f1f0cec0d282f7138e0bcc0d282f707b21a84107833b12ee1e3c31489c1129a445c14287430e8e1f5439c87ed2af65ecc16391c52a7614944e181d701ee144c2ed8a13135d1e3e0e581a505ee258a19dc1a505f2072c56283d90d42083c17982f70f1e274419d89530c6a2fe488b4ac587b21a8410781a505f2072c17b84d909aa133c34f8add1836433456289aa983718a45fc81e3222e0f144a74bf98e8e1d043f6874d202219da56ec1a505ee0bccaab8973158b501c59d48fd97f223f460d47078bc615bcb1d465b8baa153e2eb8adc87b3069417981cb05ee2b141af808b1d16063caa18cf71e590c7e13290b08537579c9e541cb92fa072a135cd9b181a36a46618a771b1e146485041cbb01a153c146832b034a0bdc17c831f0b8e1c1c77d81cb04d6434455985d70baa136456e426b834a0be415241cb86560a3418f821b07b2069417c86250cb609ac0e48201223618743288d830536072a383c1a505f20a940d282f71d161c1c1358f0f034a07f4a6682f718b11c1e78781a505ee568c38394cd08c6080ca888422a18f2bf46944f0f834a0be417b82a52d7e175c7768ab292f7131481c454fb01a153c0d282f705f256e44bd82b1037607240fe91fd1ec243c24bdc54f04d63c3c32dc3d9034a0cac146897b05f2196a858cea90baa175c80f969d1529407e2ea85d7156d3c3e2a795b90e0f069417c82f721e1153ec0681a50e0e0f6417b832b0a9e1a5c77d85f5077e07f413595a307c23bca383c201219609aa2a7c1a505ee0cac146897b05f23c3c15881bb039207f48fe854f01122cac89887068a9f072450d96770b52153a787c32b04d63c3c9f080e92b5216a410d85cd202e0e54232915d15653c3e0d282f905ee0222742c5a925310f660d2986d0bc63a14787828d065607f40f991fd0b620f6421797472afa59da787c5e31d0a0694ba7821b04d63c3c248901707b216c40fd841e9e1f178c74295b9034a0bdc2b7963b05f21c72742c1a505f20bdc19586250bc661b42b7973d03ee47f498d974f043607cc044826b06564f8407495b72e5e125a65dd71d2d2a1d342ed874128d65f5a506c5d5133d25f61468f108cb70a34195862501c203a42d49747063e086c88d90170c3a196c328431fb17e0c7a248c3b1202d0fae2de958c8557480496e429192fa241a0e5d017203d06960d283eb00d60a440e5944f09210a4614883eb034a01ac65d8955066650e4884832b051e0acc0dd81c905564e3c74286511e1e260493a8a0c9e1f173c2e895a90c2e15d40808f13085d26062f7898108393a160358e7a851f01ac1478f0f0412037407191151d0a56a42f78003083932ee14883eb034a01ac199832b218e06eca9643eb834a55c4179829106560fac330869f066632ec1df8ac506be443486783e521621a3c1fc90eea19f0a440d285ad07d542de2648a5687d7450c1f54491abbe3c3a1f5d0b705224434195833309220bcc65d869f158a0efc1af83eaa16f0a4465d82f3034a0cac1af83330566038cbb983bf0d3e53cc56283eba16e11941f550b791660f847ccc02318f93c4e0a280cc997706940738cbb05210f8e0ff9714834b06941f184918396163430c82b887c712441f14ed3afe231f2147c2b9051e3c3a1f1c3e3227e2e7476983bf2c66072c7874ed38522069465dc66d1e2528363128f9905710f8e1f1913509230a44199832b0cda0bcc999849093031d9c1f3802307325c1a1f1d13522860f8c89f82f305220cac199869f158a0d7c85b90cf0d1f121c4c085bb14190f8e0d282910cda127a0d2c29105664bc414883e30666199c347913f05e60cac1af866d26662b140d286cb082a17ec0fc90d7031e5be4c338cbb207d0696148913f0d1e0acc1048f0f041a44540d28ed30842000c988468fa2860a4489f82b307c6013434795df00da3c3a347c3e3009a01b41f1829106561a7c159913f1e1e08343478023222a06941f0915d1da717bc2e743e3852219b4769933305220f8c7ea82b3227e5e847874ed385220acc179832b066616442484c9981ea10ba248c35f158a435c5628c9887c70a441598591227e0cac33680e91da64ccc24894790d3e01b4787802307c63eca769c29106560bcc33692cf1da544fe14891d1052244fc199832b1faa))) (q (ReplayFast.packedGroup 6 0x1f2e5b384d916a11e3e336824e8edb62ec024824c8d57086c18b98f48c9b13544e345e7aa1226422d4ca4b0bb22782283c69b26ad12762ea85d71529124654e85d917b9121e2858502883b346403e8aee85c70b8c57a44018baa2b621e1cc69189e131c62d439f8c5e0a143554399873229342378a4e86bb0d744b140e181c234ca1ccc46b08d229621aec4cf12bd0b8e2eb8ce28397366c53b817b198503862638d2281bb0374070828d03960b8cc07432b9ab60ea469941cb86ba072a070c32b01c203721aed66d01b90cae06e82e303960bcc39e868b0bce2efa17cc6450ade4fd45b9906485cb19241ae42b3973a081a10ec1f505a906963338adc81bb087415981a52372087415981a50eda037216dc48719c90aee74a8da88567087415980e326b10ae660e8c6502f62862159d65701b90abe30b857507861272110c64d071e4ac210ec22104390a2e10b98b884430b8c59d421d85f2037606e980d0549070e2e78e9b0ba103a60128f3b017e130206ec0dd0666070c07481c984ee41320ddd8bb008a0932074c0dd0eda072c19981c30576038e30a82b681bb603415780dd01c359b483b81a481bb037407481c90376038c157821d05160ae488d80e106565cc477d956f2c2a06ec80b85750c4a1244110820b092e19948fe85fb0b92105c1cf422183fe0acc3328401083e17bc11042b38be24b1c20e82218ece1732070c0e90376072415c80e3055e087414580dd01c208844f182b31df65852070c0e3055e03a410e828b01ba0384a668e8b298d038615c82af01c603a410e828b039206ec0ff938f05ca0384ad4849113010ae615780e301d2087414580dd0ca640e415780e301d2087414582b92e62037432987cb037607fc16d951124ea5fc42ba85cd0bde429216dc1ff083e108c9f58767073217bc2e6428b839206ec14586250c9e2ca416d8575022259da15cc0e9037607243c780dd0ca6237481c81ff083e23b49f5421d81ba03a40e481bb0572038c095828b055e087488d85a906563becac9857527e256d4286842d0a0d16a607481bb0572072410e911b01c60abc06e812b051618942d48b290aea238a4f1d1bb0cda2caa471d01717f116a689281f1039206ec47185a90cda0acc59583c330763b4a2d4d1bb1df616a2471d11b299a2fe42d4c0e107b256d210ec0e903e2038c06e81c903760a2c15786530c4a0874195973111ba2ca42d480c1176d237681c87cba99a1c7210ec0e90f960acc31281c901c60a2c0dd821d165215d430b82af051659dc08880cd02d24cfa3e5c62501d20724071828b03760874594857501ba0abc8dd828b158a3ad210ec0e9037607243c781f513c6107c77940dd81c6037407481c903760abc10e80e705cb446c5fc4221878660ecb978c7c81bb0a2c471810b05ca037424081690199087607182af11ba45c415788dd01d206ec0e4878f04421f2c10e42218442037407481c9271a56a246ec22101d20acc07182af03ea23741458c2f176f0d5c19048dd81d207d411080dd056607240dd86250f1e44944f18ef32b523384af985eb11b9278e1f388ed8ece31f246ec66f07b21442110c0e3055e0884083812f02c60b523e5c06b1302082a3c7d2751da60f1a110c2af01d207d4882421d8ca63d8a074c0e3055e4c8c1458221043a03a407085a927e1087607182210c9e1e3cc37828b055e454c9918fd52b46087446e87cb11da278c30b8fd5043a35cc0b8800327c5278e21785d091db4724c3e970691bb0a2c92647cb8cda11f423d8d728443038c15793230442038407482f305721e3c2d4828b30de19b48a9812b11ba008c0f3924d0c2623b460d85db092e0f0c99994c7219a447c80f85d50f9523b623d82d502de059cbe848dd81c60abc991822101c203a42d4986f0cda454c88d80252a965c1a3e5c33d12b50af67548bb684431e3c071986f0cda0abc8a993231faa568c10e9511044200fc10482bd1fbe173c2e8842f0c2e11ecbb5816702de140a15ec66707ce1f2c4764221855e038c991915305161e3c7ea821d2b464754c37812b0c4a03b446e82bd085e08842e842bd817e568c7ea89e3057a0b6a655c42f2e0d278ead195110cda199c98885a50f9632f246ec0e3055e4c8c3c780ed017e03148a98fd5043a4754c37866d0256237411085cf08f65daa110c5ef04425ae246ec0e330de19b415793230f1e03b4c3880bf11ba05c416a48dd81c60abc991878f30de568c1f395110cce194c81c87cb883a07e42fd478f81c60abc99180dd0f1e0b96172828b0c4a1f2c0f38caa8f1f0abc8a9862501c60a2c991986f0cda0b9407380dd0f1e199c4f1802303ce15dc46e842f1e5a173246ed511085e4a7478788dc93c70abc8a980e3264661bc33682e501ce037433389e29fbf17bc10649e3843a56a40129003071e0e544f14f2d8bde081246ed5f30aae2372787c171229d278e8ea812b1e1e17bc110935113c62aca787d5f3197b625c46ec65319b51e3e2d488dd0c264b04216802503ce453c23dc16902e2140a1ecc025085a400a15cc7dd01c50ade2f282b58d164082147c5d713ad038e1ec81cb1e1e038c0e585e5055e18948a9913d05720ad433682b701d20384ad485a90b9a0a3c3c742b79faa32f4147c53b2355038e0e582af051e038c8c780e708f644f4bfb82b6851f3fac0e540e38396) (q (ReplayFast.packedGroup 6 0x480a22fc015025648dc3ed87530fa61cac3a085d506aa3ce434187d1223a175c97895bf04ee0efcc6189172022278c17690bb08be3092808c015025648dc3ed87530fa61cac3a085d506aa3ce434182772b7e1f4488e85d70b0a278c17690712016117e19e892b260a39bc88f8177109a212c22f8b62a017541c6114f39990e2cfca9c8c148d07175c80f868314fd284691b87db0ea61f4c3958a21142227a4920971d2a6a48bc056914c999f15bcb8842f98d160be255bc56f199d0be631197b70d41038e34580dd163a038c5d282f905023f945ef453d841e5b8a00ac0150baa2adc2db85bd1e7234fc2f2868b2cda14f46174d3f9a6a34fc66c8707099e349279cc5bd0b6e0d5406e92f10ca62f5c79c8fc904fe175c99c82771a921a7c7ef81d722f6400e39b872b0b0256627e4cb6716d62d44267870716c53ce62de85b7191a324463a87071a1f133c6444bd797b62f7c5e28707099e2f5a55bc0150baa03742eb8fc9156e343c79c862f0cae1f6c3a985d70e7e099413b836b0cb605ec4eb4d0f9a1e4ea255bc355156e401464a4fc986aa037400a85d51e023ce431786570fa61cacacc87db0ea61f4439a911d28c609fc2eb857d0f923f241a094c92a764cb4b4e986304ae12ac05692052e553f261aa8a21203e323426a8d49190e30547908fc90612322a79cc3550bae2f6c5dc89fd152a05ec13b8d49174a24ac39f8be29e032cfc58e8b6713d205ecc31833706822dbc2f28f011e1f133c5b14d0f86aa39f40dd8e9497eb27f406a8bd4954f57745b2476f815a1dba00ac35525e200542db85bd0baa0e644188d4f2cda3362418cd3f063e33521ccc5bd0b6e1a5c06e83991a9e5d3c9e0848b18ea2f145a8821904ca571499c439981ba32445b58bdf19aa56fcadc93390bb606c4761431f8bca56e200ac355073235242ea8015063e59b474a431f81ba175c24e83eb1d522b8413f85e51e0a486c8e68adb08de2b6200ac69701ba19c491b87db0ea6005418f93c0802b48dc3ed87530fa21cd488e86290ce2407c85885d7093a0fac1a094c9302620cc4188ae104fe54ec996946330c611540d981ad002a47321ccc35501ba2a9c2ea8e7d0bca3c1490d95b91fc24bc42458bf501ba0d5432b87d30fa21cac3a083451e1e48bc8b1857d019e5ee423394a707325e642688d0e9e1f2e9461f8c3921ba30da1a2cb3f163a27a4597834516c939f65b78be3192a292c621862f04fe0ce4c3187d7029a4862553c3550d2e1754790911f0bb6637491b87db0ea61f4c3a0872b01ba0fac2eb8ab713ae1a0e9828aa68a9f19142f492dd06321a0a1aac35525e2153c73e8d2f04f64bc426c899927aa334a73ecf0f06aa4bc42a78e7d0bb22acc26c8b028a9f153c787d03b19d70b9cbfe8f0e8a9f4bc42a784d919d639f6756827b27a933ae9788ab28a9f17541aa854e99430374bfe8b6a98fb0b9c81d4c4d85fa40ea4a4c5d9153924c60d8807d1e71245e96b88b319d50d561aa827b23ce09ec34d926f25e20d5434a893105ce245c56e850f0c9e476c9938475277a4cbc8b4872f098205c473e491786aa0b9c095869525e203bc48b94011f59245e1aa869512620b9c095894901de41fc48b8fac92930d54498869507d524c6173869b06a2632a1f5c5d706e7175453f4355a5e20d540c6c69b04f6063434d827b03165334329837302e20d342ad869f0a1e31321b9c27b03165334329925912620dd4336832906e61a7c29983ea8e13178cbd6435586aa178c38449318d36062c1bd470984f61a6c2fa435584f60d54c1894fb2b7e52ac88a93a286ab09eca668c7d04f60374978821309a2625449883550e1124c64988919129226c465089b29eaf12649088497307603aa5b8c65316e216f498f47ab85da1eaa767c4771d9d3a361608f56997b1a5c65e4c1786663a32376c6ed182d16beb5985ae9e0711d47814fe3a8be4f927efc0dd310111c602984709fab0374943431b86363ef2502c66514093f1e0578fc69f8b159c9eb4b8787d22e1a7abc25f1ead3cee2048fc49e1f60c488a8d3784f65134a7d4c7da5e24cf42ed8f3b1a6e3ab4a2186531e1e31f4b15982f268a0ca49654f3b84f61a6478a818d8e1225040c6866d2dc13c569788eac9a6f0af469b94f49e1f176c13d911f066e3c3a63ec337057a31f48ba87e29a6f34dc78a90c70a322c0a78ac65b0baa146456d4d378bae431c28c8d369e1f0bf48704ca183623282779cc4b0996315a0ddc21931761db40dd801d1a2e3b4c30c8aa89da710bc1e94eb5853e5004a9889649827188c6094e9b866e176c5684e958bae2b92745c463311d27765768a8913ba5efc54e4d73951217645b449f593ea01f45b74ce5aab62e6a671c69b2b39338686385d72d0932f6231850b315d31f675c8c5b09aa196c6974c5b8baa3ae42ec9354984b309426596e4985f34842678d30963711d458d4ac58a1e055c5624bf9936e13444c84a51a60a29425dfce6f28ee5c725dbc649244d2dce1cd85cc8ee307ac3b84b3b85ce41ca595c3bd076a4c1a56ed6bb0bb2553a526ca4d099e13646794a4d949a340a527c475264e48445274ac5a652476c23a8a4f8e5e3c5407545378a6e4ed2526c4d11aed278e4c984cb132927865dc8b1d174a54d45f1498181aa4ee4bdf48ed9a36617c61a48e38bca5f5a46ec3372551) (ReplayFast.packedGroup 6 0x2acc4cfd55909d924f6370810b0c9e04ac978801515122e2491a884b17362cdc4959075067a05d4289911f2b66176ca6592dd2de121e6095801525e227c47ff803b10961c64258ca1914f20cf431495352b161aa20dac3430942005497885d9036a316c12694511ea212c46ab8d49189606de40580d381a605ec13f862f067246843e2872d2e56064c0db86dc8963128426a80d510163524632424d94da135452941b5849a148c43c803b002a4bc43298d49096206d4aad87290e56487c3a6899f311624f4625499f8ca62fac49ec4d72b7e1a7a0dacb77164a2cdc19c893d17124fec0da851302ea56cc26b8b5a927b1a5c97c44b1894224f406a8beb189612c46a88feb027224546b1493d964a128459b84b117123fac09c8b9b122b2f4c914487989420054978865313ba2a245768a9d0e521cac34b80d5223a1d344058f63155e118c8ff8acd161d148e00a92f11ffe1a5c13b95bf278228d42dd8a74896306846a2424d802a4bc4258852310f2135c06a9465153a2f3c6a78cbd1816093490c8281175d21e600a92f11d722fac01d862f0cae1f4c3ed87410ea6622c6a48c4a8a4700549788b25151218bc01d86570fa61f6c3a087533116352459b44b1802a4bc45038fff0c5e00ec32b87d30fb61d043a9988b1a92286222fc01525e20d54329940101de12c409583030a464bc400a8355280203bc32984b102560c0c6ed83430bb2247c01d8d45049a117c7f589cc849b0934c5d8619003a3b4a258d2f1002a316425892f1002a3c5442589371d6a1c644e6457d92562e6a291c18f2a863e42258c0ef25e20054a0083550ca60c0c7d6445f8ce22a841af8fa486870374258831906aa4bc400a8a2708be32e41a181bb0afa04ac29187d9807611d428693452bba4d9c90880df05165cba291cbc10a4630722bec35525e2005418c83430376117c65c84b1144e15f4c3c987702d61a0c06f80e513fe13641eb8c7e8d0761e423a9337268a026c1c6913113fe61b41dc83e08afb30745a48bc10c5e518c06793450a4732cc7f586db198912c69788355002a25e222fc3190c46143c1a1803b26350d0e1aa92f1002a32ba18cc35525e2005464e84b109ae176463f95bf15810be63118477233e33e200ac0dd00290a3e0bd832d0c5248dc91c95050fa60cdc13286f3283e093c09b9566802b117c17c85d7002a0a4c1aa85d5068604ac97881bb184a0a3c80f865b122a05ec91c83370632133c56c43198f1661e4a3f8ae10796075ca1942f98a460d542ea834308be00542be82f906321a0c28687d90c9221e449e86491fc2489c6658337041e4aa43a187410faa1d34abd919b1a6124f661d8fe1244e30fc19b94a890f330546458fe1244e04e464883372f7a4614abd47d9992a310c69a8d2d02f6133cbc9899f1a4a033cc3c9877266e45b40b28d9f071a61b420a83e08d0700543ee83550baa117c3118683188634d40bd87d91a5a133cbc998851a491f662ea8c4308be005409587d90c5a5764692870731851f6614095d324311a0e6468c95288a00ec68743198c46290c52586490bca489c47c84cf147e4bac18c809c85f30cd4754864905f115f61aa85d50686005459f89e916de2d9c34585e502f6503419b83670e9e1f54b36957b16d5148e2eb834308be175400a812b06aa48dc50887d30fa21f643ed872b0e8244743d387530d06148c2be866d0a1a21e49828c8b027209dcbd892ec90f318a460a887910f630ec61c817b2a0a583c8a284d9127915f609592370fb61d4c3e987910e821cac4f1857d260a54c46468c8b019e5f049938c8893c704ac2be95d32a6115f6095862925e2305461d950504ca15f435ec4cf186d15f601d8247042e16540f145239a362cfa1a1c34308be175400a92f10a4606ec6124523802a278c287862302560d5429186bd0cae1f4c3e8872b0afa1c64621457d8afa458a35ec62d26361c6401d8d248a470cd46c98e948687117c2ea801502560d542eb85231e720a4c0dd83eb203e0d0c0ba8b19158e134456c878b15890d0e91b87db0ea61f4488e87d30e561bcc91c836b06861af42879327268a529c24f8ad920162b6a79cc5d508be148c00a812b246e1f6c3a987d1223a1f4c3a0872b0a1e188c1aa86831e721a5c98d803b177e30dc26895bf18451af606782a902ba06cc05186bca017185c89896070bb6173279cd2370fa61cac3e88629167e3054a98857da45e033c2be97b908ce529a291c5d7002a04ac1aa8a1103760a3a22fc0dd0a46117c2ea80150fba4ea2291c45f0baa0054095835525e218a491b87d30bae1cac3bf8523246e1f6c3a987d30e821cac5088f391a364c149df4d1b96ce4f1c597484b8526093222fc5d5002a4bc422f884a849b093497798c11f35309675d82bc9097175c42595bf184a135c38c8d1a984b084c66c49e38e322dba425c2bd1d72132c2f2921b15b1117e2ea801502564bc431492370bae1f4c395877f08be148e149884b0a45245e97791bf1f35212e4258d491d72161606a82a90b0a55da425cd4907d5148e1aa8a2113ae4bbc7cd833704ca1aa222fc015025648dc3ed87530fa61d0439585d70baa0d5450886831e72117c91b87d30efe1cac2eb95bf0a462cbc61a900b2af1148e91b87db0ea61f4488e87d30e821cac19e892b260a39bc920911f02ee21344258b650a46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3c56f822f04622664176808b1e6906de06992f1002a0d546478a45034a34bc5ee81b71a763fac119c4cf1a3d06de26a8d152b7a42840678519268a34a20d2c0dd01a64bc400a8b69034a034c97880151a7648d468f8999099634542878368834b0d54978801501a6323c522823917ba04ac91b87d30fa211043798791223a30f40db8d1f099634544258adf034a08cc0ae81751632134466941a59df64bc40678999034a529c69484670c2e1484b0397c509d906de978823917ba04ac91b8441187a0a4c3ed87530fa61cac31481b705520c2448b8ade861304ac11786a9066e1fd44cc423984720d0406780d5036e345468f93451a521484b33814d1f2908e68c987290e5644743a68697188906de06780d5265234520dac6b100c105e630b8b7281a703740bc85d901a606d411c81b7002a4bc461281bb24cd06de9788355002a04ac14981b7246e1f6c3a98917002a4bc42474239a5e200540698179036a0d5409581b7061208e4a0d831924ce10dc3ee862d0cae1f4c3959163019e1e446ce97c1268a364218cc01525e21f746be4239802a4bc411c4309a46e1f4488e83090472110421b430994da29748038a18836f0c2465441b582f24bc40da884b184a05e409592370fa244743e98791036a034c2ec801525e2212c57a83191df6247c0d28afd08de1484b0384ed0bb60d0a0dad2f1002a05e40da81b701a604ac00a92f1096213bc38c8b9b1afa0a0431692190cae033c3e99345294e1d043c88d9108ce185c09c84f30622109410785d289df1c6453c44b1802a4bc438c8cfe836f1c6463841b58c5205e409586570fb61d4c3e8911d01a617640da81b70a1e12c434b8bbe89634bc400a8c5709a2403c6164343884a173430b89e7294d06de31481790256195c3ed87530fa2447406985d9036a150400a92f11de60cf44958e6f2482447c056825708aa40dc2208b8109962dda0dac12b002a0d549788a2719522b045a487191096331460e82810c5a486432b84cb019e1f4c64e8791268a529c6598467205905e606e81b50bb2034c00a92f1068605e40db81bb091f2c0c2678af4836f4bc400a941b091e10dc11c8211036e133c9c190051b39123e3388aa1042208e413f8437036e117c394874b23264f64067814d268a4a0491f445fa23a1cd429241b7836e35c221bcc65073f133c62b42399702133c5c7421197e6133c601417986864bc400a81b501a6176410881bb15ea3bec0bc84d1156508461cf821125e20d5483c8efb200a05e45b885e3047108461cf92f106aa41e400a8211086d11063e987db0e561d043a9930484233bec34b8b1708c6122c2dd84d1042235e221bcbf31df613440bc8bce873f4bc400a949b073e195c3e987410f2210dc220835525e20054a4d86570fa61d04395907908be0ce488b941d30c6083c0ba814d1632339414d8cca88bf143c59b8c7118ae556c2f284d1019e288c68494e10772127a220cb2517e6303c5d78f0505022ff42378139142e13ca21bc50f25e22a8491c95530fc50e7e2a0848925e200544f88a071ffe148c0dd86573026519450c87db006e0ce41cf875330c61dbc1b24343a5e20054069926725e2005406985d9063256fc8f64319802a4bc475c84cb15e906d61aa92f101a60054a4d85d9144e32a44498ac1063206ec06e85d9158206d4184c4cf197106d677d8697036a05e424585bb1982084613b93c0836b2d2460e865728ca1f4c0678791294e4d142338cb3027213bc3eb8513066e49e455140d381ba0d0c2208437036a17640698be704210ae63388c250d4108461a181b508824bc400a84370bb2034c108830903760ae46ce8c7102f6117cbc98d910fb2273222fc0cf139a61dc0b58682857306ec01d812b002a4bc41aa8629246e1f4c3ed86f30e561d043a9930518ca0ae4a828265049e01dc973815d12ca04dc0678682861304ac2ec8b03057a05ec4959239155e0cdc14987f51d590846095801525e23ffc01d81bb17ce12c2069c2111fd6128400a835525e2117c0dd8aa301a6303c6ce81b718e1034e0dd84a1002a4bc4184848f214256f428c80cf01a64d1462f448f8376005497884a118ca27043ec8d85027224542474309837600549788c03175e0c244a787d917f9117e58182bd153a56f485080cf0a324d148634211802a4bc423a84a114da281c7ff827f007606ec50c8feb12061364405821114f228d43a096e32112083cc5c4441802a0d549788437273e0d0c0da85d9151206ec59b844102562f9c2be4441a5e200540dd8b3706aa4e7c4f88b250caa04e449b87d9171110de0da92f106aa00541a185d9086e110432786231df600ec19a8293201e57b2220d329019e0054978844123261ca488e93cd0d2e3bec83d803b0a2653245874441849a2a7221bca89049b00ec77d41b5a5e200541a181b5086e316c12694510882117c5f38d6288bf13545f38d9c888304ac91b87d30fb61cac3a08753260a110462584d518c909369788015049911061498916886f06d42ec834308be21e449e86e10bb200549788343246a10dc6b18b0f1b22135c06a884b08d6342463894d92ad64e6a21bc12b002a4bc431492370fa61f6c379872b0e821dfc3c88753260a10dc75c884b189510de095801525e2135c06a92192aee1814220843702ba05d44ee884b18be267c61649dd95fa) (ReplayFast.packedGroup 6 0x2fc336866523fa0dec2e482cf1e3e1702553c4c502e65de432887bf228507c60f8819903de5fc49e0866521852a8697881bd0ad24b1489898ef08ee17c4be8850d24792a764e8834712d1032e30e915101965fc254aca8f14a72e9c47e8ea509aa5cca2f8d2c5226213fc978804f31da0e3c2b484fd148e18842bc816502de14bc29c916b08ca0fa420c93130be2294c2f185eb0b924c0c0438a95292a2a7432991b3227618541938aa10b823c7c180906e95434524499cba9174e131c47e45c1926639a47b38f411eaa3d3c7b6859b0b82065cc6a8f1692672a8476d8ec11dc23ac475b859b12652a863e1901921692a7632891512fe25b3c096871c952b4c0ca7381e72b8e037419a4a53a58a4bc4027838f0ad2173cba296190d57539c9c645f1a58a4bc402785690c4217bc2f885cf22ee0a6435594832e0241ba523d279258a14ec8984a458156029c827496d8cda544a3f2c96d250235f23ebc42f013908c611887e48cb7196c9c143ef8fae0fbc2048e989487066c06e81d4947f17943458a3f1b0614ec93c835b271a005251fc09d01ba10bc011801d2a5e075400a4a1797da131c5fb4a11a63a18641e9453d8c0614f42fe49ff8fda401a4f7c519027219cc3f387410f22472c18849eb836203745934953a962254a4f1c7d30fa21e4488e818c93c3339cbba45c187fa17024eec44308621f324c8d1f50ec212bc2288f312911261e69d8bdd0682323a4b6d281248525364e3894d068225da274c4e9163d250ec1a89ae922b15144d747d7a0aa0ff474b454f9322250cab9896c86fb4dfc4c3406980d20df4173903b0fad0df6034837d27124bc21bec06905ce2454a6d81e785ce1f5a034c06931b22452034c2eb0e3a09ec03482e706a23bf2034c2e7122a0df44ee854f06a20b9c1ba816100d2079c88d89dd0e5e05940af850320e65644173976b03ce32aa4eec2e704f627722a7c0691ec2079c2a7849893bb45cc4cf437d84f60df22a7c6130a9d0df61a8837c933f19947c4437d85ce082c175871d05ce41cc1be4655a1ae430476a90e521d63d9412a845120d10df6173899f0e1e079c1be86550419267e173816106e924561a882e72676062c48a493d803e00640ea4917a126114484c4915a3721e92476c12b223d224e19b907290f336a415d8b3d18dd1b1e449887926a509660cb82590d8d224e2b6954c90f3185ca7b911a90971cbca094249a9660922418ccf70001122e14b848a8feb143c2ca47d992422674077893b01162e8c48347d79d960064aef933d04f60d2c3e5835106ea0df40b292c50442051465f4683abbe18842b486832bbe4bc49a197192fe24b123e5c5c70b925c1a3c9c27b0d325c521a9c27b06a63b949da476f839a06f4bbb92612236026c1b741578352055a341c2930d051a8623b850d0ad24a647678f932df91a0e2c5858d009e2ca232ac1d5303e5732326cb0715f2131c577459f84324bbcac383370fda48c218cc33d0a320c6409c943c8afb0a04319813908de4dfcbe085db0f261e5c3da87470ac65f1a2bdcaef01aa277a2a7c61b249914961d38b608a470a4c977451f8aea2d12277cb9329a22dea1acc29306b24bba1b8c64906e21a82276c04b03a912c6290979e893b0a547a5448fa3d60052245c4811741117e88d9086886f1a2c4f5439983aa066c94543558c9a26aa1a2c6530e210d0eb938962863304e49d642b98742161a147cf470b3e3dca12ec5df0bba485a0c6d60f2f8a4f7a071c57901ba00540d585d5051e0ae40c680e30b6e16f45eb95990e52487c13f83192cda0d0c26a84cf2e9e066c107966d0bc616f40d5825d0af6397411b9437091623b48fe84670e0e421c4ca4343991a334469a87070682117c68e4319802a06acacc872b0e9a32446988a47185e466c7f583411a7d038e00a81ab302600540d585d717b627f45dc8a9509aa2f54311831917be5d3c72e820f01c62e94a9a8e7c86333f94abd827d05021f6c8748ba4851f175414785b70b7a5ff466a944313350a3e15c828f061318bc4f78014851f063415c85d5002a2f6cbfe81ab17be18ac26a921d2af62f5424e827d05021f447868ba5223a2f6490692ef19ba2f8a0c6c5d5002a0c240c685bd0b6e0e641478830831b0634184c5d506120ae400a81ab3026127418c8bdf2e9e494472e820f13c10c6600a81ab1fca55ec14087d3174a1cac19682a91df62fd2184d7fd0572175400a81ab302600540d58bdf093a55ec60987d317ea16d215cc5d506120ae42db85bd1f910ae618485d505723c02184c5d5061216dc2de8b6b1a9e2d42184c5d5057200541478b1d0c5e195c3e987ad002a06ac5b5856507d6161cadf83a10d2e1f4c3a08b51074e2d84b4b850f26020d142738aa6857317542eb8a7f0e12175415c87cb288624b215cc5d5002a06ac65085b72af615941f58c1316c21f4c3d68587074e63645a8428f8d2e4f04745986d0bc615bc0f8973c8473012c94880ea84674a6cc0f41b7843256120d2c42527bd005606e92f101a600540d28d2f0466034c978801516d208e469d81b7034a34bc1aa8c8f09aa345428f8d2908ea19243118b69148a05ec15c81bb187a5e4c0678999266e4c9cbaf98770cca05ac1c6854f01360f841dc89fe847306dc095835525e200540698c8f148a0694697817b0c5224aca828c3d0526)) (q (ReplayFast.packedGroup 6 0xcdc66685d925de2b2a21fc8ed237233c21ddc1ab05564bc467643278382590c19e8327077619d2193c2ab19da176c2b497d7041e569cb6642ab838233bc45288a30af2084c67996430556309c193837f19e21a4421f81b12a4e4dec79b443f9596228c45281c119de15e41098cf32c860aac613832706fe33c48dc8ff51792176ca9d83bb8fda065c518437f867a16dc49595350bae447c3f186a9015a60da193c2ab184e0a040e08579042633ccb218cef18f20c9c678869f0b6e195c7bf85d70fa606ac56582e70e820cc4915897f30610c9e2eb8acb06370bfc81d42ab838215e41098cf32c8633bc1558cf10b6e175c56582191a9206ac90e827d15510aae2bc821319e60aac63c91b90d222f241a0831b159606c4761937b25450c6e6a487251fe90bde19b852285570aac67882ff0c3e0ca416bc27b06fe5122155c0e30bae0a84565422581ba2d520e0c5e30ade61b4ba781c127ca44c49a5808d05a20c6ca7941c1833a15bc67690770d3e4bd4938419d8ade0aaca8b419987ee17b20cbc7530e661d1c982414596be48bc61940f58cae48dc3158d0a811b54bc217952f020218840ce85f70b8a162c2c685e3009e02340cc81f503de5d043b380f508420f0207ac101033a17dc2e2858d011a0664a9785e303de07d40f9858b009e1884ba087671da2539c2fd8691021a0edc8f587a50ede05ac3868654811b04040ce85f70b8a16342c5804f2a5e178c2fd8691148e051416b80f508ee5f4404681c11e0e074c80b865109725de2046c101033a17ec3328691252e17dc2e2858b01ea0edca9785c90bc60f840a282d70b1a013cb0f85db2346043452394e72fa2144c1db8477035602340cb836f003e089433c87e70fda1cac3a982f7223e4d14067926105520c0c47b8a5e85ef1cac17b966f16990bde39583670be248bc17b8b92844b089419383bb1e823da47b383f50b36342a1ddc4f7143a1c541408f230b510c9e7b690b521fe10fc5724225998e28ac66495db190a16ec7b64197877623f426c8ea681eb0b5ca978101033a17dc2e492970b8a16342c5804f2c3e17ec34891a3021a291ca738a95020206742fb85c50b1a291c94b91a32a5e17242fd86650b16178c0a2804f0782043434881ab2c3e0b5c07a819729ce18841b784850a0601ac8c890a5096a12dc30e96cf04fa537c0ba85c119460c9c39682248b8306740809297234617dc2e2952f0b9217ec34882d70b1a162c02783c1148e04342f1814501ea176cb0f81970cca17040d5862106de1214281806b2322144c85284b50cf21874b7387e68b8317dc2f180f50b16163402783c10bf61a4433285f70bb6468ca73862106de1214281806b2322144c85284b5096e19e4b6787ed025a1d4c0ba83671cc6176459f42258bb22a320cbc30312a616ac2e090b92156423c8698197044a3a0a07ac58d0b16013c2fd86910cca3c2478381d301ea1942386c12b2b5d0b5e080819d0bee17142c6858b009e54bcb7e86212e8205142f185fb0d221994086870d0ede0f0485282d70c26140c0b7820105a91c363d293130e390516080819d0bee54bc2e281450c9b0dbc2c6419d84f606722f8cab10bb231022e7c1d1037e00920cec27725e2067427d85cf271e188406e8335258e5f5a2e7d2f1033a13ec0b5952f0b9d17b6a33805c8b9f55f41b742f782f62e12121c72b2b32176466b95cb178907c630886192ede5daa0cec5690b1a15a4a9781f10cce19b40ce824283e3040431081f1258e3c2c17b45c1868e0d0c54e45ab86aa274227bc9f515190bde08081f10bda54bcc4797b7269604340ce858b009e58641228a4729ce0dbc0ff81fd05ee5db41838a8f214a56945294327a7523502183cecd21aa3d6cabf90d285ef043c85241f1aa5e07c2121c503090a0dba0f8c569258a173c0279619271d067613d84ff09ee4bc408093030be6171412185c90b160e3c02780dd066a0a64193410d82021a5c2f985c50b161634898804f021a142c27f815f0ab904362978487037a120a080c569258a4bc42f89131071e040423198ef2fa205141b74101a58a4bc4027838f226217c42b4862115424c4c0809741033a190caef97f1021a02fcc3880c10cca19b4be4870d2fae05cc2f787bf2b0a07c4095830705ed07c632685d901c3038468c410d8c263fdc0868f12833b4b14978804f0c420e3c2b497411fee4c4c8d9861d160a0664a4581070e3904062b492f1258a44c41c7804f020216ac0f892c525e2013c2b4819c8b573c24783419d8b560a640ce45ab8c4206f4582419d833a415a0f8caa1258a04048d992f10be244c42b49313009e291c310898f0b561704aef97f109062c1450d81f112664b1420994b90ad24c4ca21871c8e1b172434ed38f0be917061c785690c425b3c0e990828b574b1408092f10ad2013c1c786210b825b3c2d545c1a5e2563c9628aa10be244c4080856909ce4bc40278621037a5fc424180b303e2032c28186650b8217242fa8a1b271d1706962841908260fa4beb91e30bde13a42e08f6b1eda3d047b38e690d3a3d522e0d87b0b823b7c7608eb70e1a3b6a2e0d1f3013e1abc0ee86e71f76503c7c14101954215a498992c525e244c42f88a470af2184c0f881bd08265244309841907d244c4bf892e3028a140cbe48aa702c2043c08086510ca617042f797388b83) (q (ReplayFast.packedGroup 6 0x1e249dd8eae883700d484b83f3070228aa1ced1f30d6a1ae4380877b073a128c25490991fa60584814854922464af480684350e2a42521ced1f30d6a1e2435791f5152a137484a85490a8640a484c81610e2a0e6e5478fd287030e0401a9191070200d49868381006a425c97184151e7e3abc014839b012642621cdc1652e010e0684d8035212e0e041db839b073a105420d8379138219544e2441b8cbe42921ced09b212628748a1949113650e6e01a838107620edc24a8493009a426c84b84892762106c21080dd01d6459c833839b073a326484a441ba5c63cfc25083e9082a3abc8f986b50f120de426e439d886a2aa21cdc999133a16dc4cd4381a12e4244aee841b22da4254218899706f315242a18931205104f69009094806b119448a9091027a42541c2848907d20de407394c31e7e00d421c83ab0eae1d7c3b086b923e63abc20b91672126249c7e94379922a04f484a83812bba0de21c0c3e921220e1424484a129863cfc01a843907561d5c3af87610d725f8c8f99093082e3aba1bcc09d0a7e26b484c413d88ca245424495dd085e0e6c8b6802307020e7424b9093143a4244a618f3f006a19b4332909307d2107c4e8902901423f2c84c816b02e205bc806908f05aa0de47e9814f249e04f403f830513f2087c88349d18246274248ac49322d6424c23283e908320ec45629131143a2b2c84c97d102be059c640902922662452565ceaf0e2a40340b2816f20523f4c0539470958b119420c8eaf22d6424c24a8493009a42545629099013a2b2c25092330a7d2b2e54a8ac7810e3cfa562c4a3152a2aa6a618f3e954f4d842704aa1921a038c3f24a9d82321b2a54ac3fb14a52a3ec2d900c951b0fec2548a53966647ca518d0291f9627d2515c085143b12a42518fd313eb05bc84c49b587f2426a4d9c9b31f0a26d24e8c66d031e058c91549bd848a08224c7c1611fa526160b09028810302947ce808092ff1034757497b82a2254e0af900c9267111c498c16521311b0e21e86c2924703740774375a11a40a4847837524d123f6254900091ef5fa480648f381ba03ca452c6b524ad228e25097e290c3053c80647e1a12e1f66205909a8f97104484d47c182d640323dfcde30cdd1e6606e8b768f0b04ac3f1476faf321ca48c3921f25ca23cc976476d88d60354941471b85263c4225cc6f50dee45f43a884b9055118e628e871a8497563c12543d982920f622abc557079262846d2455792462c421d1d40101c624ea1cccea701c62a8a0f0c6390c6230420aec0dd002f1a5c2ab80170ca607842858c510ab20e648b6815c87331db434b85fb0746005c00a81e1258a178c1f0801d04ee0e623b6c697002e194c0f08c5102ba15621d1c5590d2e005c00a81e10ca6314402783c1071a05760c4816112f5005e00b815d0d2e17ec0fe866082bb005c0d581e10d2e155c2858c5102ba15e416d83a30ede2924695876d1a311dbe2ea815c883b282406a8bec874762640aec01703c21a5c2ab850b18a215640ba815d173227cc5c58b6d16f62d7423583a3083a46340e38a8a883b1a5c62887850ab1057634b8c51002e06ac0f085570a1615643b78785002e06ac34b8c510ab205d40ae81e1002e06ac2ac8175083a335c51c82a90e621bdcc7281c715a5107620e8559074606244ce441d8d2e155c285841d1e5e26f220ec69718a2005c2ac841d0f0b062449d441d835605d43cc87852eca057652b82a90e621bdc0ae81c708391e660d594728edf0b6c53b8d8f1ac21db623580d528e90c1e85f8b5e802f4bc40f0869718a215640ba85db077e47ec13d8017237250e4330943504063b9c2a740178d2e155c8fd82770116078462883bf0a160b6c183916d1e5e03bc49d8fb71f6a005c2058cd6860f0ab42c88b5d1a0e335c51c8ad305b624c20f0cf2f0d2e155c18380150a1631442ac80ef03c25334adf827b0836108c045815f02c245b40fc820302c6198416a893b1f0e005c7d48fab09d634aa0f0c69718a203bc183801507d21564a66826502c2058c3b6842100b207e4101866112763e9c7398f9f1f563eb47d28f81095211440c9859b058207823b6c6972b7e31441838015071a1f043ec43078d2e155c3368c510ab25334122876d009e3cbc07781ff08420e340af923b31b206f40fe816102c64654bb69619060e5de4430476d9e525332392c523166d1c5627f842e8e1b1754496467b85da038a33cc0e31ae5195609580e28be34ddc0118fcc8bdb0f2c2f681f903fe439c83f909b0fc243b22f6ced70b2e3b522e2c4e70a7d079e1e481e717061e4a2e0c0b709d61e62034c0dd00d116a62bd8a8a89ef4c648b6945a897308bc1b544b5aa6e458a242c1c126dd0eee2378521240d0c9e3b68590855718d416296d1234d0896be5900683831dfc3958584810b08941dd832718f20aac6768cf31462121413d933d25e206ac0428bc92b321ca488e921f03820ca4add82fd130907062ed81c12c86309c1a392290cf604dc09c851319d25f44ba44085864e31e413d82ab19da121497881cd010a577c99e8acb06960b9c8dc87cb19e204ac9e9448585560f246764327864e33cc1ddc5e5055633b4beb85690776539c1558ced087f4e3497843bb855610fc6764327855633b41938c270776176c21fc53126d50eee1938c2707763b0c5e48293087e) (ReplayFast.packedGroup 6 0x79422e8eaf0eee528490497e51fa500a600780290a16053c8498155006a44c484a4155805212541f480dd2939053e01484950cda01341c6879d078e420c0e99708806b00a49718f3f001e12542a0844b070e00d475794a112463f4c09184a920520f3c050839b0eca505c0a791550e024034a308185067e05a48474035889600a49718f3f001e47cc54a86b909461dec84c81550a9a425a014c02921264b8c79f88a3212a00d47578a1d152900d64808029212600d484b800f08322a747e984a9010a14cc2624901805223f64da9092914700d484b80292126228c75783fb006a425c4518eaf071e4b8c79f8029212601348f986af0d6a47d4380878911fa12241e392f103a602fc0608fd3201a12a4c2d41d383a603ca47ec00f0a82613426e8fd30946058484c816b11f9228e1c7913108321b2cbca95e70843037c1b792f0806b00a401a839d08ae228c210979491fb40348919028914700a401a839d124601acbca439d81ba30820aac00f0a8202aca61815508b900d684983f3088a003c2a08035071e42549718f3f014a10d447e845d1d5e1ddc4809209114500d62449093006a240475783f329860e7479f49018912424c1f9844508ae003c2a08a1d010a137433083b70f0e426c3b097e307aa42542c989b32262048cb6240358912424c1f98457001e150425084dd0f0e1d84bf19095006a14ac2174035aabe1562014c04d001e0e340148eaf082a01b420d8035212e1f64a9f8084805300a484b80358f3a00d4249912f3096192c026800f217a1a5c7f193028053530c79f8029001e150447e8435212a45b47df84470a5e426247ec40d23e61ae43bd86b50e02027c007854108ba111c84c816b201a448c49990288f3b2aa405f8fd3018240341c688fd07d210542098eaf2136425c8f9879d0d5e053c8fa9029141e24c247ec0bf1fa6030480680b3001e150420d80fb0dbe455437f86b5224640a48ac8eaf0f9647ca0f2c00f0a820792452c09f255647ca430c70103011f364bf90968f3b00a420780fd23e610d435790950dce615c277c4e722610e6e0c084a907361bea07ed1f3013e4922020cb7f09dd003e020800f01fa3abc0358922841701ac38e40fd80b203f43ce801f0032535c06e820b258a637a3cec00f29ae16ce06e94ae887b17bc8464423887204662af8f3e8203018475740fd81fa01041f4800f009a10642098eaf212604647e984a9020242545298349a5c63cfa080c38f078e04048a1816327e604cc38e40fda12e03f42a49029069224c207ec3492132059407e4155886a3cfa07ec04102aa03f21cdc76123ea0f3c00980fa81fb40a41a4909901fa424402694c31e7e5c041cd4349a12e150c28980fd21220134020800f069240a48a08fd3094e10f42118eaf082a048c26289ae88470fa4211443da3ea283c4a9442381563e5a1a4c041001e0d24491817527910e6e0078a0310c224021a4c0fd2122046600780bf006903f684b804107d2003c08c90990a86111c1cd902901fa3f4ca508eaf03cb296c35c877b022e1f3207ec0af088e150c253843d03ca03f48068a0f0dca1dec21140fd822e11740b487771f46423c36f834901f910f6057879d0ef2108e08b845c8737254c08c9099212e05847e984a70a860e8402083e9001e283c37291550f1a1ad42718a5b1d5e048c4d7909b2ce24b141134119823209ce0b2902882330e84020800f02323f4ca5084228233010408c8eaf02ab01ac0078922823303dc0ba800f00b204cc4914117887a2aa2020c00f022e010484881191d5e101c0aa82132c562f1c017808919b6033c06e8061299e1abc35b91f50d4e0e6cb0d85b304e50e6e25098210216057c1cd4273ac3a09ec84685d7015209ca2d9c27f25a6464a0aac00f0082045c0448cdb0b22162cb1795df0c3218447e285b28233003c08b808919b6010408c81550ae2162a0aac8a5001e010408b80890232456481481550a260374a678cdb042658ac47e96ef2c361a7c13f82ab0682587419491dc91fb003c01f80dd018603ca452c041070342441bcc405213505560448cdb212242648a598050a8a5bbc2c58bc701c634041d38d5a822f4ec408b413d8a8a4df402f4117801e50e481a40418082013400788f28083003c8bc403581ba420a007c0cf091200d484b8381001e424c08b8fd30fb2010475780ab027a0e341bc898901ce04cc5ac8a3302ea106c26e87870f1247d435a985b23e66174a728154883712841ef4379806a0de484b413d80823abc01a90970702003c84987d9091242441bc8a5b0d721dec35a878909ba2774250813c808300d484b83810fb2456402090972052152484d91431a0204ac07192c519f9010601a90970702003c84987d922b240a42a4803f00da037c249838d213601040ff91431a0204ac07192f119f90106712820522b6010208bc035212e1f6401a90970702003c849816f2132150c4c4811908363abc08b92008837425484c91e519ea059cbf64117806a425c206800f21260e0424484a1096e42642a1898909ba045c3c488a52051003e01a9097122a106c23a84a1006a425c1f983cb07023f4c26284c30a26193c32388fd1d5e456401f806d2052039c2a4800f16b2340c5e6834904fe0aaa47ed3bb11fa4554814985b12a524561bc841b094200d484b83f3070212244c484dd0232)))) (q (q (ReplayFast.packedGroup 6 0x28405690971e7e423484d80c90eae1d848629093082e07fc91190630b22127c79940c980b642541c2800f1f3e0ebc2c1824520c5030e02d909500ea098c0498eaf070a003c7cf848d00721a8c3ad84230755024e0288407014e475c08b408b82e24262041c00f07d20ffc1f994152122424c040d2d5025d004e0078f9f02a6004a02dc0811e7e157c041909901023cfc2128eaf00b6024c0549097211a022c122909307f6128c0078f9f25c60054848848d154e47c2041c00f1f3e030c8488083201a020479f80c9003a00f42178eaf09ce101cbf482728193020456340c381020d22049ceaf0156016a041c0811e7e109404190990abe3abc02d80a702be40a2041c4ff2fb102060409029012642643e080812052024c84c800f1f3e054c009816f01e502062128081018624c2040c00f1f3e032c1ca808121221234064912702c212847e9815f201a020c949985a8103003c20a80430101032e00780c902024244065898e81fb059c80640cba126003c7cf89312fce455c8f840c9801e3e7c4bd801281271094061800f1f3e02840a985450026060408086ff212248248f89093082e024a061ceaf013e016a049c395240245b4232852b0a1612fa045ce250116105c75780a9137a4232045d16d240211946a2803b0115016e84a800f1f3e3abc015805b0126425a052c00f1f3e05840b388f72051016e289800f1f3e3abc015805b08ca0fa402e86af0ec247d4bf38fd3014a45ac84989172136128c1ea816d21ce1b2484785c904b502960078f9f212212348f8909322da4d140b09029026a15144d1405b8a82144c0078f9f1d5e00ac02d86af0d6a1d848fa87892fce3f4c0529091080e12348f884dd09ca424c250916d09ce426c0958167201a121c51280c9031240a2052c00f22624d1423198ef0ad20efa03fd09b014a3abc03f8208814b004c00784190086029497883bf25365382052c0130d9602940ff9386814b15040098f2d03fe4234111908b0b9242540618189211e060c814407f8822003c7cf8031014a3abc0ff908d00fe427412b823080ff0294757801303fe423405186cb0832003c7cf803101961aec03f8223211611942e48541212a030c0c483748197004c0528eaf03fe1064065815f02d20dd2065c013014a3abc0ff908d014610640078f9f00624034065821f038e01fc35f86d5010612241df40cb8ec2004c0528eaf01ba067c0ff86cb0832013c1198465037a07b41e098ef071a425484997e3094642640b2817106e902960078f9f006203f42ec87c281030e3ca42916c8027425c052800f1f3e00c4040909107fe123495286c30d7e004c2944081a12e003c7cf80310196425421a84430fb20202065c13f071a425c0078f9f0062032c84c8543088e3efc757916d00861054a4240cb827e032c84b800f02ca40a42a488a51d5e010c20a806d029e04ba09fd097014a003c7cf803100ee424c1f98445010210d484a838f02a240a40aa98ed0e2a13f4898900d0932139c0bf8eaf027e06620bfc38f02c602344d44155a12e424c22283f32132150c23087731322263a0a8c0a50a92497c43087788197003c06581511d5e04043f040cb87d205541f4838f22b622cc900800f1c4a45b45d584fb0ade032c0bf909708ca513c99483be82ff115c1f4800f0f9a4c9c01f4155916615bc8b697d131dd05461f49201081a425c89884ff2ea611920a7c4b7240104fe0078f9f02a202dc35786e7027d04f60078f9f2e561b7490a843b2901048e00787df1f3d04061c780430832521a079c00f1f3e02dc7e980f31d5e029c8e986d30dd64244277813e81e705d4007812f1fa63e7c05b86cb21224a3c36891f5285a616c84984a11f410316056817e818705c484c800f1f3e058c8148169015a40340a684eb030260fc8f4403f80860f0201aca5b24ba2772014c14d0f81003e007803f1fa600a40b0816f0ab100a601a9093007e3f4c05f8029001e389406280f307be456ca3c84b32942030a079c035212600a4007839726a60e72076c6150aa90316231800e818744dc104403f805242440078541007e030480680ed01863abc01780c5212e040435786b523ea1c0450790990aa2530c81491231e7d03160618eaf007e03048068035212600a48488e2503ca296c22486af213a47d42d284a130b5030e01f800f005203149a9892300d600d484980c30042006400f8e2507c228ec1ef40ed80520e0201fc02921220de401a90930052003c71280ed201a048c09e8eaf007e037407580f30a1e51e424b86130c3601ac7eb413da05200a4848800f0a82045c35a870122462aa2091c93101da40340078541094e283c37291550f1a1ad426e8489027a3abc0918922827b47cc55440ed82be05ac84c84a701ee00d484980292122003c2a090290ab2053c7578133005e045c09e86b50f12137424480ed009600520a7c03f082e0214a3c88f2822f00bc02f403580524244007854107da00d424481171fa612a4c26878723ea2644c2d87c12131045e01a8029091242441c183ed02c228c201ad4c31e7e00d484b83cb001e15040a78fd30952045c48b855120521f04a059122829f00a484883ed29423abc8f986af0ec247c44fa4117805242441f6800f0a8212a495d876522aa1e24c2d84e3201a005406085b2806b00a484883ed001e15042228117014a) (q (ReplayFast.packedGroup 6 0x23b201acd5b006a326c01c87dd1ab900e60958039189224ac19e878511da48dc3ed875306ca22ec0148455117a1e6a01cc0290e362baa01ac0350696312201ac02915d600d43848d58806b356c315812b0cae1f4c01a87410e5600a45758281245e06acc18820f06160cdc59d403581ba2dd2018c31b0c862fa406e8b751aba326c7fa85db1d8654ec0d587e70fda352439587410ea62944624402b868250ba014c5d91a25003e2ab8ea7001d004e31581e0801f619c86b400980b642540098009005242442099097006200d4757800907d2003c7cf802b002600a48488413212e02ac02e86b90ef6016cc129094805300241f4800f1f3e00d4757802b036a003c7cf848d006a3abc02d9095070a002401583e921363cec8318759075610e4ac78f3e801300d475780292122101c004800f00524cdc7cf9091091a260c01a8e7a80130024814803d007224c201ec029070100e60078f9f006a3abc015806100b6425401c802921220e1400490290d5e1d547ac89528073004c1ef801d0052424402d909508722b1a014c013071a106c01a8eaf213600a47e992e31e7e10440078f9f016a00d475791f30d5e47d407d403580b6425401c9097006a426c2058031002600d420a838d0836003c042803d265200fa01ec059007a426202cc013006a105401c90970a86334201ec00904e500e60098417001240a40078e25006a612c89780430d96047401c926b0ae2577c06d8165300900e69948464806b0024814898f001e3e7c848848d00b642541c28039001240a484d84050abe3cfc21c83ab0eae47d4bf38930802700248148161002500c621a8348805300244c240139fa6424c254800f1f3e016c84a972b0dca1da44da97e2801300a40098f3f01fa00a40098f3f0012425c2a3805b212a00d42af8eae805300c402d909500524244004844d00ea003c7cf80931d5e00f4806805900b6425403a802921220024226803101263abc0078f9f091a0e141f484171f96424a02cc167010100f605b814d09d64a3c95a91e8806300a484880090a26016c84a800f1f3e00f425080311d5e016402f909307be0f941cb80812826197c2468167201a14242758d431aa5017e251800880b3105c03f4031801200c402f805880ff128c849405f87d2003c7cf97e700fe3f4a02cc02900b2017a03fc05b212a059cbf680a480bf3abc848800902ea003c7cf81350a8a123420389891662260a01ec03d1fa601fc84685ef213a098c02f407f84aa017e0b6908e807b026402d9095005242441c2800f1f3e00e403a80b52e564a7c0188eaf027a3cfc01e908d04a2422c102823f23ed00f601e81ff20c606549c9908a8063455435a81228053020c7e9800f1f3e002403f972b0dbe1bfc014805f012206042a0803107d2119202fc00901063f4c03f800f1f3e02d402d9095089a01d43b1948d0142017a03fc4a1095e01fa041c02900b64254004844d001e3e7c2a2808302ce170480640838942128c03fd84b212500c601480090a8a00c40c080a1015a017e79f908d04ee4e82018c6fd242a4b8c0078f9f001200a42a280311d5e3cfc970841900fe28ca018c02b00be4894a3e4029801e3e7c0a98348801305d402d9095001e3e7c84c80090896110c8499097006200a4757802b00be1abc8fa80832122104c96a838d1fa6106cb95408382ea426402d90950012112c8498443212e00c40078f9f00523abc015805f0d621d6424683850756109cbf487c0805305d484c805b212a002422590930886425c0078417005242440b78081801e3e7c246817500b642547e9812f016a50540648f3e8063003c1f487cb1d5e0e04014c0810d95002684c817500121f2c7578029212e004c0418f3e805300243e58eaf07d242640ba800f005204fc848402986f20026018909d0116423c84c805b212a01d40078f9f00123abc01580a700be046435a825504b61c0484680c302d63cfc806823b029a1b4c9d09090801300c484e808b211e42640ba805b212a003c7cf80af001200a412a908d03fe05ac0b79063201a04bc05b814d01961b2c84d90910b060e1494783af0ebe1b62065c00f1f3e4264018909d015e05ac806814d016e05bc7e98175212e004c2a48f7d1e7e0e6c84880f32125002684c817500b642540078f9f00a6002402b8fd32126040484b80131e7e03cc848848d0862032a080c0572126014c7e984b7001e3e7cbf0841707be4244a09848d114102be05780ad020100a684c8031213a022c847800f1f3e00a402d909500ea1dac37d80c52542040684685ef212d030e0078f9f02a6004c062843c8063022c847909902ea016c84a8075001e3e7c2ed8263018642440808f3f006202840a98013029e046475786cb025e5f848498057070e114c22785ed0df60314846411980a204620a7c00f1f3e040479f81530142030c848808b211e098c84c805b212a01d41f4814f1d5e01441fd86a32126474c96a8fd2829f0fa40808f3f0026003c0619091213205d409fc04300da04bcbf088fc8233475c02f4101818603f6971909081e7105496a95d48187022c847826300b6425403a800f1f3e12340498eaf0186002406481188197016c84a8385001e3e7c01c83ab0eba1b5c06c814d01f9032621c8ef081870de402d909500ea022c847826301263abc0078f9f091a0e8484c80c3015e) (ReplayFast.packedGroup 6 0x341c9b1815c82ff05fc0c18d09146a061463f81970fda262c0ce8bcf03322aca0cec6911a12514c8048cfd200e02120cccd09030a31fc51a81970fda060c0cad3972a7506168a48183860a3424683869f025603cc7bf417f81ba2d6a0aec12b054231fc1968d090c52195c3ed875306ca09940db415581164bc20a8c56907a662f4bf8414b823204346268934827b04e4c6d934082332d9c086811917220b4409e411982324bcc0a58b93021a053e0e38bee829704342db83c9171d04662c98b47021a087c42a8119172a18c40a58b932c461f4c3e887db0e82447439a8753029e2c8ca9d85db0bba054406d971d2482445cbd980ad04b10546086853101c62e3a0a7c593029604645c996230fb61d4c5ca8631168e043410f885510ae053c47692fd04ba0d920a7c10d066e148c936414ba87224d209fd43901410466a1a8118827b17545c7412384fa187208ccb9302322e3c08ec7dd01c504661e4810c822b17a4b05410d950e17645b34101ae525c6207fc5e511c64c6410788dd148d03f602c832681b71acc97881c701b62ab2079c1ab0029036e2ec8c3a8197560c978403d92c600f4a1c8c68807b1acc61584d112c6315423a92f101964c9c24b80df0079032e28680cb0c96172a065c0cb0d664bc46158c670b7603cc0de80da81e711d431080211f8a037c08280f30c2a0f84bff40f38042033430e816b22b6131206dcbad08ea036c9e892f10356188499b8b1b01ce15acaae8b352ad231aa06dc29d01ce3fcc24d40cb8d664bc40d584750c4204ac327810b30f215c481293f122a25ba459a827d16560a8c58d873307ba1f6c83e8c66819309e4b8a40c38a164dd205bc28f1ef502d617e8954815f417482c83f11d4102060408a9e815717544ad40a1925a1c3449b92f10bb20282052c5e30339028e1a580e28143071c485409fa1f63fb47708f6d151a43e204cc92f12e226ac761894681235cdc2c64087883a2c9a03ec69702ba17ca02fc631285d00c62b5858e802f3be400b86970062062c04c805f25e2188434b866f01424f9a02fc697002e062c04c94cd0ad2143ca7397488063005c34b85f50bf6176c2b4858b25e206ac39f94cd278202441f2805f0cda142c28785530a9a4b8c898932b078200c40f98201010e027c05280a302da02ac057832104fa0a4c03e8f1f0a5a02dc20883fb21f101f64f08d7f00fa397c73383fb010a0c1c25196c9054501f62968b87068201f450440af8ad24bc4a7397188157305ca5a8f98814b0ac4a4e40a3825a40e204fd1790e7e1a5c32991830c4e190c06e949d014605cca9e809f066e0d7cb6096c31e32397c73383d3285e519c1fd867514be094cc0882430fcd028e1808114813f54f447888ef11ea3b0c4844087a5e208042b4858b22f24cac11081ab0e7e188409b816702960f4c18e80870ca20374a4e953d2d825b0c04f80ab27da3b0cb5a892e813f0df40424087a3720b4a018c017299a15a42c5805f0a1e45e4995850b04421a5c89885fb0aa61cfc97893c1012218848a1803102ce052c0b483d3063a194416a81f5026640e2018c697002e17ec02f8569299a450c2c5850b044215342a9850f25e2024401890392e260d5c0e3843e80631a5c00b85690b16017c28585fb25c653348a1850f078215342a992f103561cfc9e0809107ca188432887cf207204bc07b816d01ba278404385572eae03fc5a7803121c5021e64b8b53059a483c296807d89a2280202fc0170d2e1cfc2b492f1299a4f0404883e50c4219bc04380a10ba64f9c11e948f062e017c05291b7222a1a5c8db8b7d0bea176ca6686612872440c2ad820102ea02bc2a7807d0822427c7f783fb013e512c87c407db0f602d476280b700fa3a1c740407d81460954351807d094e3a3475940b7a75e3b8203ec5a704aa028ca04871f0d4e01f41388a012ae6298a05ac0b507f2114477a40b59dde113477540af8a9e02ae0558f7307f639b2055c3f9082239aa052c0a50e7e0f9434b855b03122b74ad78921016a02ac2ec946e81573de41fc8f7080bf18842b486970cde02842e992f127ce0c5400b94cd27821cfca7f80ab0c3a17d42fd823d00be176c2c580910a261544120816f0ca202bc0f6926317f204aca7a40b5933a611c48340afa93a0b4c09790388157446c99540a58a5e1412050c0170ad2162ca66810d31de44c40b88169293d005e2b480170142162c231808d2262058c28581710ab9028600b85690d2e4bc42c5810d31de143c77d948f2fae17bc0b18560812704e43b74017b0da4c64048856925e207fc2f780dd2906429404886970cc2005cc4b81650a1e5c0481c409181ba024c04893190bde14cc00b409181225ca40a3975281271a5c9e094cd0126024406e94590ad24eac8fd858b2656527405289550142062c0c483028143026405040a58a661b2c0849132814325541818109025902661a69426812718840488569052659349f78ed30d0502462b4858b0ad2163434b92f90ad21aac110408b8d3a5f5a041d73b278102064f58c0c80ff19ac307832480bf1894a14405b8652188416b40598ad20f4c0df81d1317a10b4012403f88d6278a01ec3b506dd00c653083cd14710076011801d03a900a601f89a3007a0c040148aeb0cba5094018403f8d2200f601e8d5700520f24575403d9ab600d40714039867a))) (q (ReplayFast.packedGroup 6 0x1c0078019208a069c8238435025e07560ea83f32085075682381c907fe41020e4c38d2bc5069e007824d08c904be0ae80e319ad001e9948111001e006423a9337268a04bc2329131034e04240b3804502c202441668f91208e41247958ff9000e41120d3c4c51dd21302097d32902223fac00c803b094205bc0b2816b02e2069c166812f008a3e447958ff9207e3f0c4fc936c834f0244a8a812c8223530c9719336821f006423a86230c96436c14e98c5034e0922022c29101c6550a01fc03b001e4c0c813400f8076188c0889309001e0ee41d8850d007e0114012403f801e1254088847503921854ab0803f021e44ca0e4d5610826145a088c03b1df6569401180190122003c1dc83b1076e04440c795431fd6072414c8f1083932a8c8174111ab4a04440118a1482230064071403f82de38c2007c0dd266e11d40118111009603ac05f872f007e006496786650cb20244a3c827722de501ca7681c9298610ac88a95190122063c89596ad098a191c0ea835f001e038caa18aa3207d0726967866529a900fe06e94ed229200ec9678277266e0444025802322de06ac0678665003211d4a3c95dd0c4603ac0609561267a115ca6185db08560c0c7f8820f0b8e187431381c903e20aa43948731243e1e9c01f836105020c2c19b837b02ea267410a979314f6451419142158baa363a0f8c14b173e2e2c59c89ef13e5072607181c902962e6c59b8b8913de27c20e4c2a90e521cc490f86f7007e038c140830b066e0dec0ba8903238e26ea088c2770076413499b402384ee044499b95dd004600ec4f38b1b2c9e07242e49584839304448fe92ce8047008c0224111876204442868045092a11d48448025020a537c1d88475211204442868045004a041424a81650e26057cbbc40458aee0112088c3b108ea422401d9365042e06e4c5c4045842e0b7a010c0250532085200cc0dd00320a5414b8021008a0444012839530f203aa088c0dd00320a5414b8021008a11d40128111071a5d7c0754111808a006414a82970c32174c01286232c9e07c4c3b859502ae05c40e4823702160bb4088813318ee17ea0e4c021007607220f8c0dd00320a5c010804501d50446100821c808b00840228110804300840f88049266d0b7e21785d283e30084088c03b1ded008600c829500425042074c2772b09008600c8295052e00943278475071a044c261401980324fc42ba857700764cdc0108111004a012477b4021803211d499b93f10c9e188c111802107723c9200cc64f01ba4fc42bb8575003209dc01d84750c46498416f401982224fc400c864f01d23c0c0f842df8e5e44dc92a80ea81d30a5c23a849727e2044432793e9007647f40b885c72f06091a010c11109020064245864f02d6130200cc1110c9e12042608297003205c4bc1401980320c5c06e80ef076e46e400a89cb002a285200cc31701ba03bc24a829701ba03bc52781110c9e008400c801f01d207ac0b882de862f0bb414b8111267e008400c801f0c9e05c407443078746376c3374303869a0c82175c2eb0e5e0f82175d40301dd0b5e23e842e818f031ca8742d5a2ba5aa477342d3a4764faa158cd7b10f2363a157c16312510a3e0ae84d92bd20572139d16301b5096e06e814a809f013c7ea42438d2253520a6d22f01b502aebde814d22c501f601f914901ba255c01f8243015625ac050801712ca118c8dc807d127e144cadf965d0362243a121c27301ba02842eb80a5007d02aea1a803e811700fc055808b12c9078ea6684630cc25a4c10190a4811746e406e80a1127e4bc40d5803f0d2250d4121808b12d630144ab409181ba0c0a01fc03f12be25a40f1801704b900fe12d89690156259401f812b002e0ac42f189670b76092c98a8342807f00fc12580ab12ca25a400b828e807f0abc3e8911d015625944b492f10c42096c4b58629002e036c2b49315258a02444ae83b3007e2584ba082b10bb619d419b808d07925c62158c15526321a641af808c855f096c4b5923712d10a8600b80da851f136406d428d8c02098e095865684b73fac131825b04e7005c4b24271a2fa032a131c0db12be133c4b4425d899e036a12dc96906ba096638c80e2814b1ebc052850f0af20a7c7ab861328ad02962bc829f04960c6c1df91b91fea5164052866d248e0f947d994151dee01b2052d4590af20efc125950b01de187ca9285e5059e0d7c8798faf0b72029449c424ba41605742b494e72b2a244a121c2eb258a5ff413d82ff239e1b2c4aa423f85ee0d9a057c3ef015d08ee07280df1d9e5bf47424231876e1b1a111c56f0a3d045e2038116840b15cc74741f585da12720f2c569055d078631a8cba83ab19b4ba341d387d21a3a0dac3e92bc1067606a846b02725364b1b8ebc82af19940ab4199867a14f20c2d3492b8503d60c1815d002e03d42b491b9052606149f8808503324bc40e384cf1d5506662b48cd729ce56b20c2c1850ad20a4c3108cdb2c9a19320c2d34319b503d600b91b925e2079c83b81ab038e1a0c0428185025603d43e9872b245e31ca0c2cd011a1a30c451c8c8302f608920c1c15d25e2071c54985d917890546aeb815082ff04ac91b415d956605fc616815d18fe09e41258f9a82bb05fc6168f1102fe30b40ae8d09179e186414692f516b6176c4928ec282bb46e40bf8c2d0526) (q (ReplayFast.packedGroup 6 0x225c11092c48187069c348826b064a088c443832d034e030c47097b7118a131c32c88cc8187088c1358887065a030c0d34325a86a069a111c26b04462094782881d064a205426392eb102d0c9611180dd06ba2022111c26b034e187c192833f0a1a0ddc4708693268a033c111979710bd0dde06e8f0502960d76ae98222867f0c94038806f067e0374782814b2ac600a219fc26b00e201bc462833f0e8a1bdc97d8356867f09aca5f8356864b0c94038806f25d25fcc378921f297e09ac0d3833f06af037442f433f81ba1a24422965b01410c9603f807100de204406e832484d701fc19f881104d60d240d3807100de1a44bdb888d11160d5c43b85d5112e4bc40e7956310910d5e19f807f111603f41a6c5d5112d0cfe13581a700e201cc19f92e90de2447490f934106ae17541a6835d11050d361358349034e01c4039833f25d21bc490f93410d225edc37a878122fa4bc407e81cf069a21f49629031108e0e84a4b957686bb187c34893011cba20fc318835d0c320a4c97a85db2a760dd62ea887086bb08641ae43578c3e21ec10c86912602397441f863106ae18641aed31d25de13ec19b93c50ba10d5e97a83d30bb613e4a9d95cb10d10cfe1ab80fd067d0d5e135880f042a1d1c3f69007102e069c3f78691274a069a1a4c66706660cb401d8349069a203c10a88170e8e27fa1a6c1a700fe01c403992e90de2447490f934110fe48c4afd829d2cb61fe21a4c1a700fe212443b888f297e1d1c3f6923124fe1fecb2d829c84d7069c30f807f00e201bc1358811112a1a4c28593010e0a21dc192c849297e1d1437b92fb064a2232135c1a704d60cb407e80c304e722bc2ea88da84d709cc06d801704d6220a192d5d302b509ce038807326821d1437b807f064a09cc1a1c0dd023109ce3a286f7193e09cc1914325864a207400b833f90421754409432580e201bc97d83c9064a236c460850b26660a6a192c1a7064a50e43ff4325843e069c285933328720292191c07f1092039c42d80170295085603f807100e6203c9a08810834f01fc44c882300e201d419188df25d21bc48c381a711aa491498784f1119623ac289868b20d5069e411807f11320c8c46f92e9042a239c45a86f1243e069c44280fd0bb22102191c017042a239a18ec50f16624b8c898855b02d62df218bc5d9116d0c2e1a0807100ea4c3c8d29786860720a42ec886885e3175c47442cd8bb2222a156c2f121590a76432833d10c50a5e95985991d8d0a5647485d5116d0a2e2ea88ac84e71754426426b8baa21ea124d2e511810916038807500e6225446880db005254cc9a041f180e201cc90f81f11122235c9a0888083e3487c8c3807100ea01cc98784f32616221a0eac8970baa222a0e4c017100101fe8a4807e82b301c403792fb014101fe03f884102b2175c00b88e680ff208c0ac869b00de01cc1988c13118607243a281d5110a08640f893570c4a01fc6e5885d02921dd406a8dd683e3208c038807500de235497287970df24bec4be885c83ab0cc40ac869b00e201bc0398305297e0c3c188885d066e0a1431288730a0e0b84966826f20660ddc12282371e35072641181590d3601c403a806f0dee1e5497d92e510ba317446a4159a29207c403a80710392452446a815911864b943cb86f900de4bec41141a7a97e07c20acc1c92292200c46a807100ea01bc17a885d03aa23ac41181a702b2462c378846f230e487c46584f1297e191c289960d1109069e0d381c922922354038807502ea1e0c8a481d511d6200c17a885d0f2e1d1ca5f90a7110907560e481a72292200c17a885d11aa01c403a930f0a321e5c3ca87470fd652fc442834b10e618d4bc38673066e176c56881d484474c84a5f41c9a292072205bc83f00de01cc05b82231e7a3d0c2e485971e9102de41f821d00de01cc7a985c9016d088e03785990b363dd42e4877c843b01d40378f6f1e8907260e48822842b175445a41c9839207c606e885c839307240eac8410bb222d20e4c1c91e1a230a0e4c07100de4bec378921f297e221445a85d501fa239a0d3d14911bd04be2ea8c8882234494001410f8c460222073d2e910110396050916301150116139814a807b173c1458024800f001c01e8161008a003c0e480df82ca1312022c00f000e00f406781111fd60064a3c8465031e039c09295dd021e038c0ae81f11eba1364697403d800e033c0888feb001e00640228091024e046c07280df01ce04bca3c95dd021e038c01e815d22da3eca087c26b1a7a31ec08785192da629a45ff95bd1715043ec4e85f9043a3e5201ed4791fd6003c00c80e3002a088c0ae81fd07a6043c26c803d029636744fd9530825f011400c80070122049c007803b0c46578c24a81c92bca0e4c337812f22ba17ac2e64045800e00ec31181a7008a125498d800f000e578c1c995e5039212547f580190076188c0ea824901c619bc2e683d30bd60d7c5518fd8808b069c0038111001e0064a3c80452bba07540f882150493072c10ec5d5042f2924649817b1a650856aee80e728f2033c7f5800f0032038c00a939f03560aa4394911d042a11947ae4215930e34bc6948d3b2f0e2f720f8d16d08ca0ab20eac15d01c6340451c817b1905069e003800f0032069c0ea812f82ba175409741d5801e5794a3c846503aa411a0d3c1111e56) (ReplayFast.packedGroup 6 0x16442340b7816e0374091c7910e82011c038807310b6030c310856903a206fc38d8483108e4d0442f83110c92048a05bc07f00e21d04379806f297e4bec38d880e80ff1d0439588c125e206ac2ec883501ba213cacc94bf10d61c6c43e40498bae20d2023c159009201fc010807100e6011c07180a302fe3f3c443950106ad011e023807f0092008405b821d11d248dcbfe883f0b76069c0ae421d808e0564024807100e6037442d9501069e220a0acc1ab03e102de010807f02fe04ac023804911d2428c05b4047808e012401091cf07924bc40ac812b258a5ff4898912f274220fca4a821c82b301241e492f1267a01d4037807323d605620d1c0dd10b5032e06e8844816f195c315883e808f008403f804702fe037411f885f009201c4039834b110e52fca808743035645f497888252f32032c46281b11e1a210a023c0490346011c1e492f1258a5ff4a4a912d274220fc05b821c8347008402480e3008e01fc0ae88710c5e068c2dd97fd107d08fe7e780488197008403f817f025601240d188e90c5a14dc464404780fe01240108047025605fc122823f01964bc2122c5d705ce0d4c81d8842847f3f3c47440478092008407180472ffa069ea2188008347195c0104047802e4bc4ac783c9239e06f496285692ffa011c8b59707292a02da0accf770b923d4a065c07100ea01bc310958f1eee3d94793808d09f6068a03fc0490fa6032c0d380dd0e8205643118f0d0a1a01fca24821480ff1d04010807f01c505663a086f3047e09140ac887d297e213a0acc02101c61d04379807100e603b4423880902b2175c18782e91126209a076c7410de601c403794bf01d909160518020847f01c4037885b1182088697d8820834f1f4c3c8802100e201d406e81a702b60d2c071824911a5069e3e987410f2203740f881ab0e5601c403a822306963f3c10a82211df6069c4408887261e036a111c02101c621c4acc885a842b530442d415b8f221d04038807501860854a5f815a84431d04198807f8bae01fa10ac7910e8221f4a5f80c283e3005401041d5802e4c5428840cb81960d2c1e480478ad2188434c93f700e201bc039804703aa54bc0f882df09f63c6a0f8c1d50b924cf20eac04725e215a4c36883f292a4b1410e91cf31d244b20e4c07100de203497d886a81971f4c3c886f300e201d403780cb03921a6400b80db01ba211c0ea83311f9e221c98788812f6e55920eac82b0bb221ea0e4c0dd0fa6032c00b81a780421f4c3a094bf029601c40398311061e09f419b80a12c7a133c42840cb8e821cac038807301ba032ca5f94b71089032e06e80cb108d056e9728880818701c403a80c2827b1d040388073027a2114a5b8846827b1d04a5f872b0197032c43140eda5f6203a061c84f25ca214a03fc579004201bc03980a3105652fc4138d9505c21a541378a4323aa3d32024c049112a005c0ea404980420b34416804909aa2232024c02109b2133c444800f111d0086010807f01da1fea01fc0dd104d008606180210fe200fc01080c3027a20ec97486f70ea205ec0d38301009220a49ec9139108504f60618021034e42043f840eda872069a061c1a72872030c06e803f034e02843ff92e923721bd43fb917d0bae56649a488008187069c2eb9081039101f68d69240809346e40d3403f8042201c2ec881280430c9406181a700e201d403780210092235c41288e1007e231497287970df24bec0ad880510be033c19982fb01da4d7a01fc1a7004201244708693104a030c46b807100ea01bc287803f119a11bc279918b0f2e05d437c815b019e0c72024c02100fa030c02481f10052234403f8895034e01c403a8073042a036c19e9341027a599c3a184670bfe181446387392dea190400c851309824edc4374215804201f40618273043215a4769952f256107c6468807f034e01c403a806f09124b9412287970df24bec0ad87ff2876052a03ec3c9018601f446980c3051501f60d386930092187c038807500de01cc0f8807d042a1754464803b0cde143c46092e508d61e5c09e86f911064bec0ad880128760c8a10ac07f069901f60d3807f069a01c403a84f50f2a1fac290846f00e604f4a64966726fe0cdc2ed8ad100fa514c43141f180fe222c0d3807f00e201bc03982210f2e1e5437c87470fd6056c9a080cf042a0cb40f8807d0a42599ca2994c9053908560d3807100de085443d87fd25f64674426422180e201d497284f5042a00ec4554215834e1a4c30f866f0a1e22a20f8c32d007621fa024c021103a08543ca804903e108560d386930186206c038807525ca13d440a88170a1e00fa0f8c80d00fe204406187450fd60854a9d82190bb6070a024c1a728a61fba010c0c3034e01fc038807500e60084408882510360d24987851906161e5c4068747042a0a4c10c9747055a1fba010c07f0186069c038807500de037411088d71136217c974817b0dea1bc437b918b22fa461c0f8875108ce11ac23784f1065a231446685130c820064a8e84c110ea059c8c9959906d6201406781ab04ca4cdc082824f071a0124010422181860374038807500fe088497486f1230e4c3c42986f70ea207c437a917d02f6088c45c80d52b7a08fc4364223818606ec0d595990e3621b2110c0c300fe01c403a884911224c3c3cb8747297e21dc10c888b0baa))))) (q (q (q (ReplayFast.packedGroup 6 0x25606a84d505520194390408f80ea36440478cfb0462025203ac08f19f656fc0478cfb0ca601d46aa8095801e35bc2678d8a811f26fc0478d97060240c43308d6f099a362a047c08f1b22135c26c84d11aaa362c6b792f123b606f40f6408f937e023c04a92531b2d025626b84d909a235546c58d6f03ea1fd2047d43901c6365a03acd970912194c06e807480ff50e44df40759aaa29ac5c68d9701c6135409580650cae07043e940738342376a038c6630cd60dec942406f83ee3e3a02cc53b0d0d012610c83d9263900fe4ce8ee30ad200fa023d13127c900fe4ce85d929ce2482010c5e50d160552006c08d2e31002e010803f0fa6002c131862b107e011c08a800d004200fc3e9800b02fe0c5a023c00d004200fc3e9800b02fe0bc40068021007e1f4c00582630c5a011c2eb88c8808f0034010803f0fa6002c131862b107e5a6c2eb88db09aa13644608801165a084a006c021007e1f4c00582630c5620fc316817f001a210c41b969b1076135426c88350fe22cb4417400d804200fc3e9800b04c618ac41f9013004200fc3e9800b04c618ac41f862d02fe233400c88c509ae2adc453400b801608740058021002e21bc26c84d510ce4c54435400b807e1f9c3e9874d0e6e0084023800b012e18bc32b8049068254eca6485db001a166402c82c3258a4c6425380fb0dca1e849ec854509de149a006c03f0e6e00340058097012a17843de86df0e16077c16184a701f50166010803f0fa618bc32b87372af61664b1381a28093008401f87d300b220fcabd804911d21cfc13b8a3e8093012497892c502a20084038806f147e210a038c021147e0d5a037d2f1035601bc039827f046a1764132873f116d016602380491cba59b442183570bae23a400b827111c2209437a92e880930084023804900b200fc3e988870e9a4a341b283370d16179439e8155107e55ec4414059808e01cc02c8ffd04ca01c439f835680e301cc0238059222e1d0c8be80211ffa00fc3e9862f0e6e5ecc047800d012a01c4abd959b22c901c6039804700b2445c3a182711ffa099439f88e880b30374422807300e254040d592f104390126024805900e201cc02380210c52534c2ed803f0fce39bc3a692412e3a09942a2938710dd01660388073008e008431494d3007e1f4c39b800d012e0254bd98ffd052e48da024c0490e8a1bdc023805901b64ba440740598042038c00b8882809300fc02388630e9a01240d3880f2ba20a82024c0e3004100fe06e815900fe008402c803f0e5601d4024884510d206fc1ba40498e56012403a80b7007e0084acc80e310b615a407e97771da502de427959910d501d601f807f0e5600841ac817f04c6446442f4059816e1d04395804700e2032a024c059009201d4038879125ca122401f872b02b6030c1ac959910d9016602c80e700b201fc3958021044602de0a4826280b301240f8803f0e560d6402c8222809307c401f86f300e201bc02480ed00b202dc2ea822110b502de038806f016d03b63a080ed042a175442694bf10f503b60f881c7007d039e2bc81f1091200fc07681230279012603a80710f224b94244807f0e56008406188d72b3205fc436403f81ce037401f819f0bb2012201fc1ab25e2039c01f85d503a1067e03f872b0042209cacc82a3051a20a2065c19f283a52fc065419f908e566443141498e821cac03880730c020c44151884681cf01fc3a086f3004201c403980dd039205242eb823f01ce04f413185ff0c4e180412286a106222202073c6f300fe03740e480210292175c11f92f103561cac073819f107e18acacc82630605067e379807f01ba072407381490bae08fca27819f27c908fe02388db25d220820e4c021008e0d8477d8017066a072411f883f2e9e353c18a815d0f161344464423f802e008431586570b76403c0ae41c98042038c0bf82631d760a4cabd862d119a1e2c41f4149808e20ec974880680ff037403f81490de6209c07380170bae216a073c04701ce043203fc1c9029201fc379804706c20374a9480e7023107260e4814982921d04a5f829f10f6176441585d5079208520a4c07f0f221cac0388075029209240f881ab05520a8c06786051a2e08fc2ec84f3115908fe0388075047d09260a4807f033e4bc412485d70baa20ca0cfc3a100420a7c39581ab033e56641358249076e0c0caf8826f105e134441b426f8de6011c2ec8017115e4ba4409426b80421cac15186032b321eb42eb8587025620a2124c83d0bb222c2122c79100e201d4279423f89e620e210ec02101c621c20a4c72b00fe00840df832d0fa2447410e97b7002a06acae782a304fa4c749778149066e3a148e1867d0bb64d3c14a421d804203cc395807f008e00840df83610ca6001c19687910546181410e85d51156133c77d88ae843b01c403a84f311a506fe19381ab054609f4788407f80fe22a403f81be839303743a0804700e201cc4239341283a0c3c42f8845066e2eda024c049037f01c403780dd0de602de42692fb1025012601f86f3008e005c01492e9102900fe45880491162175c01f80710de601bc0df407f8baa01fc05b81c883a3176441e41c980e21bcc03785d901ba209c0dfd2fb100d02de0f881ab016d069e06e8214816f1cac37980b701ba069cacc81c8834f1e443a0804700e6216c42280c3222e) (q (ReplayFast.packedGroup 6 0x189407880728227183c3068e790226284a07acb792ded022628c8182810b02249238084811302240ae8a3701ea084c04498f681eb021404c815d024603d418d918881eb0744042809902ba048c7fa91b90bb6175444e80f517890746042809902ba03744fb418388d64e9a091c08501322aca07ac34104fe18c42b293911d861f9c3f481b3035a160439587c90e721ec42d0919301724cb41c484ad001502d6255819e81130264042c0b5052e0a5405a815d0baa28b405a8297010a0224033815d0baa1f6c06e80f516a231d40cb8c2281eb02d41498f111565031631480670fa244743e9872b025648bc7379535007207440d68638811302d45174085816a05745c185d519a20a5c04280c5003203d45c1808881eb09e48f340c5956602d62bc80dd016a0afc062822101ea269a062c221002e0a5c05a80670fa61cac09580dd0ad20f2456784d515924bc40d581232be202162678084816b03742b485790442005c0c1824b016a0a74138874f29ce031214ec3c914f902d612583c90ad202d455a424b81ba08842b4829d0bb231d405ac6990496088c13d97fd01690a7600b85790306087c52f821f04e21d3c2ec8dab19b257446684297ab5e0f248b042138442084a14ac0e302b90a3602c82b68353135c0d4428b81ba35ca02cc6470c920a2c02c8295051a038c06e83c909962e02146c041002e016414a80dd0c9219e202cc2950516191c14684cb00b20a5c2eb8400852f132c1714059852a0a2c265828d1d221924323821f00b2038c52e958917e6315c06a880a852b010400b85e5008256e414a828b0992084a14ac63d0c8e35ec2ea8d22851b005c020428b8082005c146863d0c8a0a2c2ab80411e0a354c3248bed0c8e352c06e8b7b1ac2159491687292b3d0a3606e863d0c8e0104782828b2b82189c5bd864917da09fc6a98d610c8a155c2b287b50e8601646278a570272507411a94ab007d0a2e145864901c50a2e32391ed063e0102139c0152b06281a02cc6110c2a4bbc33f92f48083191c324804101c6088493340418c7a191c02086450c92336c38e944304e6285c035868b0c221794be9873f013a083c13287671ffa107c1e1913106b60162139c235098e32b2137c01d05a50106323863d01ba01043248611005235d4603846904de366c2c583a1130229c2137c63d0c8e09ae2ea80e1a56e0382131d13126a5053e7769555265256320a1c2fd06de01aca4940cda6ba0c32062ca9313aa2b54ae88ace81330374062809902de05ac34886ed28723b2c077977923050316120809981321a449a381fd2275026604c8691002e5c5204cc691286a4d1c8a49439237203741f486ed1d96098c0a180ef0d2217ec92391830c22162c897814f274244ec30a8613268e08040d5943522925694a1c91b901ba17d42ed8653002e15e4066816d02c20234be48099135a09ac4a680c50b863de477a9111221e131c54a40c58f6e1eec38086b904de3b2472f80c51d3d09bea33806084d73dac76f90192201098e0a7800d86be0032124c6371319091631894dd2a4d05360a6814a847f29bc6bc823f07922bda11fc5d91a4108ee880854520a508d655c83c9193a175464342238b1a005c1f1422184425ebca9787d72f5e291c0b48fbc84430374bd7952f04424bc41b780ef0e7e0cec05f81ff0266058c0464221af5e54bc2f297af0ad21a2c978822102aa0dbc50d816d01190886898858a835313640144067844204ac131862b0c5a48dc03390771b01019e1108067002e098c315812b246e06a46d38235044506a61108067025648dc6a7986d0352179c11d82d70dc261b48b6975e847711fc1ca975e8353188c23a850f2652476c66781a923b108d60338463044204ac131862b246e14cc089953f098a0f6c4e74231a8f208cc00a422384c618ac09592371a16135c2eb8d6500322c4a110c71900cf1f74033420584764d12033c12b00ce098c315862d0c4e48dc5268d05219a360417c85ca80cf04ac91b8be700ce006410284d9161208762ec8d34840b2f9c102806704c618ac0959237043a04ac5f38067040a006491b87711e3908764e78b0b1a15081603380190256098c3159237043a136411082051626175c6d34221865e057210ec4291b39081623a81132251019e09582630c56189c91b86532c560d54a23810b0ee20f6c89482052a563a24306816515ce019c6cf951b083d085691d801483e3188c8a8804f09da126a0f6c64b27860f6cb20981e83ab071c57785d91a31002e005929e83a3002c1bf41c980163f1a0d3c00b08e1068e0059264833f002ca46417f801650220adc00b0ec5056600586c482a3002c367414980161daa0a2c00b0d9904f6005871e824729f40a28f7f154904760a592a701b50456285852b19c503fe6d48a771b361b6c63740fd9fa20e9429240ed83aa4c0a073c64b09ed032e4ba817b1371030e2ea8a40816f19c4a1a807480ff01d403f80b7286a233a05bd729013901fe03f80dd016e2d5c1098c2925e20a040d582a30e52487c07f40b781ba047405b8021171102de08e868b016e317c2f28154816f0c7c079811d245e1ca490f80b701fe361205bd22f0e52487c08e84cf01fe3fac6b5409781ba5a0a047cae90bae354203fd20d147d01d603a807f1b2d01d603a9735160101d603a8d91011e355426a80171b15) (ReplayFast.packedGroup 6 0x45c26080090cc6060c2fa841301e2048c0288df11c6e02a40e8944b05da17c471440518306048c2098117023e198c30486850c1a130423183e900a20024310861f0c4600bc0988df71c76129c00d80e1015209541d4805d1a9a00a4357851d029104c60c18413022e047c304860d0982118c00486210c3e188c0988deb094e006c07083a90caa352a098c123005e060c2098117023e198c30486850c1a130400485f508c60fa433486210c46189405482551416068c10f844d0bc609bc3b38e1d0a02160c3f2411f8c121834260862308c6188430f8e531cb6046e2bf801a822f00240c18413024605b408b8e391ca6396c72692df0d6e1a9c3e381611c21045e0c1812301e2118c33181170c121a1408d81611c15046e0c1812301e2118c08b811b023e0584709411f8246002433181830bea118c1f480f1023e0584703411f805e03dc054825525be068c35b844d0f72178c098811f02ba383c0d084a10ecd04c6310861f0c4616ac113851d0656170a08dc41302c2383208bc41307d2002405381171c6e05b40318e4b30861ada08bc0090c4618942a281171f7200a40a586b501aa1c04957811b1bb20d8c0b68ddc8237188c312811b01dd03c60918183001204c471981c91c1203c423181ef082638fc08b86b702da1a9c3e38e3c83df188c31086090c3e183425e810f84d6006a078c0850392048c33486210cc6187c311855b080e0fec0878e3f1c8203c409a41c982c204c20dac61f0c46336c25081a0826713240d041318c1218342608e451bda048c0c1861f0c4606d40e88cdb026604c41f494c31b9a47cc35791f5141e057c6fe41b58c42188c23183bf010a101c71f4123830619a430486630c3e188c3068dc5036a36c426084a703a206846d781c919b6048c2ad41c9834236bc0e886210c3e188c231801b1b7a04946da85450cf635d20dac183039200246dd866b0c3e188c31281d1094206846d780bf2ca64de46d6824f1b6e08b44a881b508c602120e8c61f0c461c742319038839336f46e281830cd2198c30f8623023e046c6da855b1b5e15140d080290942128c2468cdb1b86104c6e04183801262b20aec15d024a046c6f2415d9ba2047c6e74123824a36f2089c5d90279041e310861f0c4655446b040819b6e160c6e0406f8cd219ac3318085003e526403784a1009a06843df406f8c42188c209926a805b10146e3401f8822044a004c02d001201ba009c4051c7d002600980850012007c2028e5080df00b472b800980260024900986d07c900b6009808507f600b46e382031c8d00b600983f90109007e00980f48037499c5a540138036004c0fe861f002a00fa009c61f0036391c01f812b0025006e99880090cd21824307861f0c1a006c176810705ca391c16c812b02e211ec4868e44803709ec03583e9001219a4306801b03ee07f4016816302e205a4281806f2046007a037c17107d238446e28e5b1c3e495c35b87b902461884311806e805b00243108623005a01be0719266805b01bc00486090c1e19ac3318081055e1a140b7974702d605740168db71bce380ca118e14805b00b46d88db31f8236e2016c009005a018435791ef039237dc6f4825f0326528c96881df030637cc2c98583251237c20e4c02d00c21abc8f786e31c0a38b46fc80a7244216040c1c6210c3e31bc19c8cc282bb36fc7278e0b1c32495c35b87b9024716042e140818c461884307866b0c3e0204ba38ea71c9e38642c08b4a8103183c335861f1c9a37147158e1f1d4e00b40c9832100c2059c3578df523de03e2037c0090cd2188430486630c3e18342898685003e140c0a3815f002a3a9c7278e0b1c3216040e5401f8c42187c550401b84f6002433486210c12198c30f860d0036058c157816502be140c550806e803709ec035801b003d01be310860f0cd6187c71e8e452e8e0e6200fd7011c7a1884304860f0cd6198c30f86850266059c1908398803701ac8af40138cd2188433586630c3e188c31280ef060d0026004860900de002431086090c46391c3838f8f010a07e46de8409077e38fa004c013003619a4310866b0cc6187c31186250406007c00480e301020424a5083068103391c040812300d6386a091c6230c42187c5e340818c121834c1340098036004c101801f03fe187c2ab82770cd2188430f8e170012391c02a85991c9217bc721808103b6048c6f682c11c7a05c40b18e451c1215740e485470b72366a091c4a10c465284039401f8c12183cb9040138026187c01f801b002609ec00f86230c3e09dc33486210cd6198c312812302560244104893d26f20c1a091ce2103fa391a00fc01b002609ec25086690cd6198c311862503560824942812b034203bc3df401384f6004c2f7801f0c16182430681090982130c29c83d71835007e00985ef010a007c6e380f50227101c72a40f58c42188c1df401f810a18843118405077e02143058dc107fa394445985cc8027007c13290230c3e048c2ab8013176a176c0ae80f5010a16e4089415d8c42187c6618c0d005636a2091c6210c3e188ca9f80e301ea2f1a089d8ab1b8e396489684031ca903d608484a10c421824307866b0c3e18341f484c116f205c40b59747073237fc6df8def148a51c2078c04d24d5007e00d860f2c7d006e0fc81f70036044c0f7401b894203d400f801b0c46))) (q (ReplayFast.packedGroup 6 0x2b40174011857e038c06e8027002209940318061003e075c03685db01e63b0a036c2bf01c617d42fb91fd0d2e01b4267806f14ea35e4ade84d5019e4c9c6af406f8ade5acc2d784d51a8d01b66cc856f2d6635c42d784cb0051007e13f8265068218bc0198bbd0f8a176c05685f5003e1a5c46c4061857e038c01380dd002209944f88b970bc64f0434b834321421364030808480c70d0412b825304ce2ef413f8285172e2a2472e8b3680230d0415f80e30c5e50c4015969d0bb61d3c39c801104c20b14161962704fa129c5cb8b8100c21e2c04284d716ed004622a83410c5e17843de86df0e161ea42df84d100c603ec008828903be45ea031c2c3058e0a1c0ef402f805e1782030c513210a19c415f80e30ca65d3cadc87e5298e006c67c819b002900be3a4879f02a205fc02a82c2804f0afc013862f005e00acb4e85db0e9e1f5491b85bb2b720212017c0dd06820afc071862f26d202142dd911f25fa177c2ee80ad002a06acc098b6910b2044a013c3410c5e038c329802f0b76009c0428a6d01ba27c401981d70b3250bc761826503563f7a019c27f068218bc3e28545055500be071862f0cae1f4c3ed872b0ea600bcae8827301ba27c2017c62f0cae1f6c3a98341223e17742ef8a6d27b20d940bb88d90c5e195c3e9872b068657f409e4027868200540d5802f1f2a4f643a6874f0e961bcc3958739223a566433a85990bbe17743e282c32f660a24253834309aa14640ad80fb0dba1ba40a092e729c601e4013402f82ee05ec46c8d2f01ba4e7cae18ec304ae1774089402d81ba2c9200fcbbd055611542f0879f0289004e056813c801311540cf4003856229da000c0e10c3e007c01f802f0026000c334866b0cc60214019812700021efc1fc84051bc200b46ef40018066004c03180090cd6000417e82ed048e083c030801f0bb619a430786630c3e188c312806d16f62fb411a827f036a156c28983692e8e359cb6a8c4e80db04cc04240638402000a000c00323ee000c0098033024e04840308085003e187c3118063000201b47018dc902a642dc0d0406d8006004c0198127003e041c0908063010a187c3118625036204cc5bd40018012374c6ec822d0001018e04280030c42182430f86230c4a18345868aef0b520e9c6ef84c9008649ac2618af88067007c00980030012187c31186250402505449d806303f60acc0194061803e004c001861f0c461894094820122b201b4a0a8043127600ce004866b049e19a431086630c3e1efc6e98dd91bbe00042c1822d1619007e01980130006007c09486690cd6198c037807300e2432c04280610f7d01ce0098003003e04a430f862316f21c72038c463176501be00186690c421824311860d025619549428c591dda3f7499a91df010900ce0b2801f8c460a342ed8625003e144c019807129ea39dc017806e80e301bc00f801300060024095817100d601c2037c033010a018626881a08067004c00186690cd6198c03080850066049c26b87bf0c42188c2de85bb0bc6357a019c0030012505410080d300c637640008dd303f63754129803280c3007c0b7806f0c42188c30680611c3619548948fdc80df004c03180730005018600980630cd219ac33187be803f007c00186090c1a01840c18417097a01ba039c12129bd01be001861f0c46082a031c0030c46189409380ee80c3007c31180518352021200fc6690cc6156a009c01f0026000c03580030012182430f86230c4a183438e84a100e6506405f84c3082e62b2017c06b0005004e723808500260fe47204013810a004c016c0030c42188cc53401f8c42187c311818308c6021472383bf1c7e178c0e940038306007c00186090c1a608c01684630c4602ea001c009005e36ec00f805102e236c46df80031b723a3439187c702ca36d2001c02f1b8e007c00486630bea05c402880610c421824307866b0c3e05940018db506f644844ed9783025602046614061805a002420998ac805f007c01683e90012060c2098171005e392c71b80a900c61adc35381650f8e3832017c051005a00240378deb003e05c471a802f07d2018435791f523de03c471192d9002203e2078c00900a237ac33185f5003e05ac0018dfb22420afc93e406f805e007c016817107d202a402e86b70d4e1abc8fa80a900a201bc07a80f104d903d600486630bea014400f825504a237bc717912102d60afc93e8dfe81e3002433185f5043e007c307866b2e8e0442037c6a7003e01bc71387c702ca3812037c02f005a0fa4a2e86a70152002433185f5003e178c03787c7289605946f2406f843e00b400486210c461894103893d04de12840d094af1bb901460b7801e805b01bc028802c80df0214016841100de060a016c08501ea00b46e04051810a188431183bf28d9007e02880850246188431183bf003d03860048bba8177188405d405180a2060c30686210c46182425e84630177187c087405187d2048c0c180090826045c02880e11be2394c71b84a7015207740b480bb1c01038619b86090c1a130400486630bea176c23186210c3e188c0788e5b1bee006c07084a70752352c146911f1a0903c630686090982188c23186210c3e046a028c6090c1a045c26081830826118c07886210c3e188c08f80511bde392c253801b03a203841d482ed01c6352a028c6090c1a) (q (ReplayFast.packedGroup 6 0x4bc40068001012e194c11092f1258a011c2b4912d2bbe5ddc1b797712236005c14c861d0ca202ac93081052ef205ac26240b78102025a055c1910109020600b8792808f06f40e381cd0ad261b42f194f32a5e5cbcb9e891d0102011a04bc0e3011d02560088bc0811f023c0088085012a13445f94095810a025426c8c02812b02544a780010a1e16b498d4095811e021400884d717d5023e04a808f01c602140a7894f019e51942dd97fd13910256179809705fa023c0718085002a06ac00e82330156134426b8095016e2fcca3c8bea816f0214acc87330fb648dc1fc840521b20f7c8ad83e1022a172a04ac2f3012e005400e80e31d22021404a91a91af902ae04b808509b2196a04bc0e3012e3134aaa40978662304c071808504f22504776409589ae358a047c0e305e6021404784d909a2135c0a58b8104622dda047c27b05e6021419884d9014225040a540818cce199414c97472af901fe13f83410e5901ce917828100e901b6114985e80cb4e54042402f80ca01b4017908100ca00fc0398099137501ce2eb80dd01420194017803f123656fc052406f874e0212032c08100ca01fc095807300de00540d580951aa21754688408180ca030c533407f805e005c0404073805e037404b807280df0374017806f01c6019c09587d3002a06acb4180798e561eb42da82a3019e180c15c8b3080eb1f6c3a987d30e825c749208ebf2dc501be01780dd00e600bc00b802f0a1e000404080670fa61cac0178015035648bc670952500dd01ce00b8b8880db233c032c017005f00bc8dc802f016e01cc47f8073129601cc03680cb00ea01940178f952b4a26b2039d439005d0196017806d287225d2017c06d005e32c465a84d5046a019465980810bae2af400c84cf194901c6266808480cb01b426a8027046900be0398d8900ca299406e814b00da01e403f808500e201d411085e51b0a020400f85bd00ce5ed406d87d3066e1cac3a0802e80e303740398d890296299403c807f010a019404792f1035601c4033865717f613442dd8ec31ad2361c2ed80e680e30374039814b14ca362404787d308821cac06d81bf00e1023e53280dd011e052a03fca6501ba052c1f4931500fe023e6c280810bae019c57d84410e36036a03cc0290996135c6b480850e0e361c03c8d850382405203cc5691a4e1764a738afa80e7023c03c807318c229a40bd80dd171602ac1b3874d0e5606fc77f40ab844201b419b95f90a463bfa047c0791b1e01cc630808f0bae2bfc055868100e902ae534806d01562ffc85480071ad902ae14980190b3e35b2047cd532d1a29a406e8b8b01aa05ec0478bff2b7a131c03a8feb1ad9023e2918337090901e603980ab010202ec0628079011e1c6c4ec408f80ce1f6c3a984d523360bdc0474079843e01e2062c06d009e020205dc08118be13542eb8c47155600642678c52815702ac013d315004d02ae26a83c9295901ce06e807313da2e2c0bd80ab010204ac49580ba81570c1406e802100ea24ac0f0812b164101ce14080ab035648bc395874d00e648bc395874d0e661f6c394911d060a019c040802100ea5c742a28e6e80e729a40bd93c70e5a01d419b833900e6489a055c0ab119e29a4a278557018a088403a40c582f6065c19e82252f1618c43f686771ada035401f85131aa661dc0f08bfe81574bc404080d31032299c05585d7051a031403a40d380ce110405dc4d900fd02ae04080670fa2447453385d713b2006452c900709a201fa040c06d0022038c5fe40738c922ffa038cafb0bb2349a037c01718bd01b6039806d069601c403780150202338203cc4d5011d01ce63e806c80e346e4036406f919e0f24036968d03ce363a036c06f00da01c40718bfd13760c24bfe8d8d0b76510c042407180de45246c791490fe501be037914907923bfa037c06d002a06ac1e4801700de2a64c0993152ffa02142dd84d91b0d01be0008017079200542889449020101b606e91491716038c5c480dd07922a142ec8b6480c71a64076404f803e018c308804f01ba00540d580670fa244743e987910e561c6c15e865b19c20634302846f1505018e06e80610002007c00a806705260af432d80630c3a119c4f18ce080c7185c0f8404f8002194c00a800708ea193c7ea804f0096126a00fcebb0022038c5ee86811291004615f80e3003e004464785d91582018610c832d01d1007e15f80e3002a06ac0088c8f01ba2d24acc8729243e1cd488e8c1d0c5e007c6628aa330261764c2f9627143e19d200fc2bf01c6005400880dd051a007c65c82b7099e191c654401f80c241e2008c011002a007c2f28681056a1cfc308973880c317947828efb047a070a00fca3f0023007c00882bf01c6005415e81ab0b26194c06e8b9b30262dc413b94cd1b3a13542678d63000e35f2017c0ab25f9009e26c8084803f0afc0718011004e29e400f8015005e000415f974f0bc639741078237047a2a8c63891fd222e4c6c3a094f91b3900be00882bd004f004400f8feb20ca47e415f81e93192038c0179201072a0a3401389b119f210ba013c28d099e009a017cf0522d9009e8de8cf922d9007e15f80e31b4e179415a873f0c22191c13297d31af2083c7fe8c6d06b61c5c29a84cf1b3100463178341004e004432b911f0fc64bf43e887db08aa1cd43a9836504ae) (ReplayFast.packedGroup 6 0x44743a980391cde144c03a807901ba052c8038b6280f35c740ba889e80eb48dc14080751efd00e601c8655246e1f4c01a807d012a3bec1998015165e06ac03c40958072036c1b080350af2194c03e80070d790196056809480730d8432a80350af2194c03e800701c6148c19b8785223e176c5119529007200bca86966480730a4c02495cf002900d607180dd006a019c3e9801503561cac2ea8b61245e03c461a4035806a005414685d5007201945b7403980ce1f4c0628015035604ac3d680350baa03a434b87d1223a1d0403280f1165e066401c858708c603f2078c71b00f9019609580670fa606ac2ea81c11cc20e841d3806511f103a659f81c1144100d603387d3018a1dfc39580350baa03a459f8585144103a600a81ab0256019c3e980350baa01f43ed80e901e2398424685b481e30a4c0a590e913d103a603387d30e5613540a640358ca6031400a81ab00fa08d401a85d500ce1f4c39587db16c248bc1518c3504fa0864ac38a3c81af06ac13b93508073019c3ed87532482572401c40c598fa01f606e85d706e601f407180670fa60d2c395801501ae318a058d7d1005d01f606e85d501c600540d580670fa61cac03e85d730160faa04ac257027901f600a85d700fa03740d580e300ce1f4c09585d5012a01e453f409581ba15e40d580e300ce1f4c1f585b52ba6013a03ec5791d7203741f580e300ce1f4c3bf872b0bae17542c289d680ef0afc79093fe80570d8415f8d63005609947ef402d8f56008e011816302160bb43878165262d008e0c48077012e008c00a80e3005a0a7c0f6849128860042016c0e3005a025c01180e300220bd46b9407780ee061c071809480ef038c1b080111ea101662648084800701640018cc30162272a02cc03f00b201f4062802f1b3636a46bd80fb00ee31bc2be8a76818b01f46bd8d9b0006330c1528f0d168101f60628c0d00b201dc07f802f08fa31bc6d483470c6a01f407d8bc70a1a4d140678112818b01f40628bc70c9e01dc10240c583ea000c66182e900fa03142ca80f1030e0d4439340c5805e366c07d807718de35841d68a7680fb01f40018cc3030e1eaa03ec05900ee000c6618c0d01fe00bca21807718de01646d48c0d068e03ec140847d2b424e04894407780ee00fc03e800319860ca402c8107018a144407441078006330c058d4ab054901f615280dd173235ec0018cc30696303413f807700fa52ac4e5407d805e086402c8da90c66366c03e85db0ba2109497a8563077501f6237925b26fe1f9c09b8791034a284203bc0590229000e07d82a500fa000c07080b10a1e3582001c00300fa086453b805900ee00bc1b08da91b362ec40e590a12362303409b8f8a816301f402c8da90222086453b8077005e043c72e87e72ada17f438d876d181901f6637805900ee00bc1b08da900fa29dc0e58c0080fb31bc02c8077005e0d846d48a77020e04e4586807d045e53ba02cc0591d22330c06e8b99016231bc14082a502360cdc19c92270c92303208dce91039603745cc8cc306ce000cb2c40b19a721a04153405994ee02c43468f05005e0164637920d054902c61528a770a1e3c1401780e118de04e47488cc301ba2e6438c85e5181a05e419c80b080b303745cc8d6100b2067208ac07719860ca41528279036d01de6d48077022a0d846cd81cb02360cdc1a08c0d052603745cc811f00060a9208fca77022e4bbc586411b86c2072c6cd83670e9a1d2c379872b0efe44749188d7b01ba0d840e58a77173234e41528007000635849ad957680ef0d846d48c6f057601dc6bd811b1b36072c112411b8c6629dc06e8b99032e1fb433b85130236121c09b80b0823729dc5cc81970fda0a0423384770c0e3584bcc8729243e14f203bc077071502c60808ebd2f22358203bcda906c231bc15d80fb06c2000c75e978b026e5d4c0e5400386c229dc06780d51ac201dc6cd824d294e4d142878d7b0c2600bc0708c6f000604e4539851323321e5c3a3941d0e32303203bca7701aa3584067836111ca05ec03b87290e621cac8c387a70e9a0d9c1b58255268a00bc0038d7b0a2a444c266854b088602c4219815880ef29dc06a8d61019e4d1453b817b005e046c6378139245e62cc0d58da91fd635ecbe0851508de1e5c9fc87530e8e01dc1b5944125d9046e53b80d51ac20d8400381bb241a35ec0d58da92c12167a08bd5ff0972548208ac50b01c20a92089cebd22c604dc39486ad0a0503160628085001e0a92062cda917620fa40628c0d0c6a0a9408987a3223a469c74d8672818b11d414998772ebe042caf880c50ade2d12089cda91762366c0078085007634e4003845b0a9605d4b3989ca82230cdc1a085231819043e196872b1a923bec0d5951f1ac1041e3388305005e29dc1588cc3067a09346b0813901f6040606a8ebc80fb01f496d40fb81ba2e6207cd2e30f1d03d62ea89b0818f03d404c8cad01ba2d0c063800d00ce1f4c3958c89002a06ac9178c190bb21c6c55d40c7818e03d60978ca8818f32b44b98b0b002e08d426a8ca68003000406340f18002055a076c00106e103a6000930881cf000428340e180025492069c0011651032e000931a818b00049c240c3800219ba05dcebd01b502de00882108157000408284bb235d003604b800d010a005c0d4400d812e0f2404b8221016e)))) (q (q (ReplayFast.packedGroup 6 0x2406e8005002e00740068001235202142688078801b0024807800080130014004801f001a004424880670fa61cac379800d0256002400f81ab000a037400d80cf047213b415482ed033627c45a48a89068642bc115952080370034000934500ce00240028001009e03b400d400d8002009c377800d00ce1f4c39581ab0002194c1db8589005a0a8c13e803327e21e92019c001001a06ac03387d30e5600b4151812b05da00148f58f65004e4e2c14182a92eee0afc0de97710912446c1b7810301363f9c019815f209500ce0a992ad24ed00b600083b7010a002406e84d90231009e00680670fa61cac00080090356037406782a9004e0462006c001262a0032002c02d001200043298015038e001c0dc801f04ee56fc019800519f21cfc3f2853f016e0bb48754033805a56fc00480010ca600540e38007002204ac03a4005805a56fc004818f003e00540e3954304ee0fa4008821f209640f40f9820120563a84129945d01520012016d005000200540e3802d0536002400f8015038e000400680670fa61cac3298007038a06e40d580dd005e446c01c850f0066079406782a913e22e0403e8b9a80730004004801f002a071c3298007051d00ce0008efb0072098c2e9402d805a00040068293002a07140dc81c700120384024804e805b00240008015038e0034287850d009d00ae80e910109d643ea011c477005d006e00f8009003601ac15e80231ebd006e00f828a8013006c004832900021a641a5800d2f6e018a00dc00906960034015800904f60ca40db801501ba08e400d80dd0012005400e83291486256200dc00100120d2c006801b07724cdc016401b801200041a5900f00190026004848f0036002400f803304f601448f3891e8067006c173812b0012000413d8051006600549e98a43140a4bfa028c1e7003500ce00d827b0066479c00f955480672e0c00dc001001a4c5400d402d801a007ca63802baffa510a00dc009001a5ff4a218eac80130004004801f0792006c006800f1826531a00dc0090002003413a82fd002a06e40e2845f030e267a004c0f3001252ac0f380670fa61cac000801901ba007c0a6801b245e133c5c0401b83ce000400c801f073d0026000801900d1000600483c9000100260048001003e269426a84d700562702004c0010792006c0048001012a007c016806500ce01cc40f8a270066008c028407380ce1f4c3958001012a035426b82a901ae0212032c0110002007c04b95bf1ea1014619b8523143100b6008828d003e303c26584d71afa00b4042402bab7e021200dc2fd20760002004c00107920024000828d003e358c45f808f003632740158033825618a4000821f11da1e1497e86a908aa0192015c3370a462a4200dc009000252ac02840098002313400095bf00020f2400f8c9d0052006c00480288037007c00083c9005a5a1a004c01f00020f245f58095051a007c00083c91ac600cc0eb83410c520fa432980090356006cc3183d10055006e04a828d003e00041e48d63006600240c981ab03ae0d04314821f0ca615140be87e328624a54015400980fe1514b2e4001812a0a34329801b00e6031415f92f1035606f4000802901d22bc407184cf1796279496293dd01661c1c0049443046903a600080e90bb2264a074c28d00e60004062809500364bc40d581bd0352021496293dd016600a426780e9046a00249b840e980e6006c97881a9010a4b141d980d3830e050a000c0c5012a006c15f92f10356135c0428ecb0166132c26a807301a6002496480e300022afc2ec8c8c81c701cc3298ea30689000676584810ad20004a2140d389aa01cc1468653043a3a4a062c0d3018a04ac07140d3818a01cc09584d5273a2a6a062c0c50036577c03980670fa61cac04a856925e23be40d582a304fa034c96440c5818a038e54b85d917a9031600d92f1035601cc1468095018a035426a82a923823022062c9d30bb227f2004cec3030a483c004807e8147095c0cf4009acba095c0044073802e006e00d8eb880d7007c55740238fa61cac039401b8146135c04284d501ba005449e9273295e4e54035801f0ca6006c0119789026a300c17e80108147007c06e80ef2802007c00a91eb1061025606e80a1012a007c3cc80a309ae0212051c06b012a007c3cc80a301ba1354265810d1702118c98696af0429028e06e801f012a028c04295bf28a1028e00f809509ae1e6204ac3c901ba005c0a584d5150101f603387d30f22007c290878523320cdc09c872480f3007c1714075803e084201cc23d002900d69fe808480030004894401f8baa00d403e8039003e0cb407180191df601d464484cf191901d6051801f81c600d403e8019003e00e403a8f0d01ba01e461b8c1304b901e601780e300ce1f4c3c8803500fa006403c8b6f16c612c44f44075802a06ac0958c95182a3dfc59f833306da25ba00fc03901ba3a4459f801f00f2305201cc07504b200e203ac075006a15e4329807d06c2001c04a825d186d025601c8361003f15e400f403980ea00e432a803500fa310c1968efb006a15e4329807d06c2001c6928d3501c60a4c31686570fb643a4525407580ea01e607180152192019a03ac03900ea037412c8b6e80eb0d8401a85790ca601f400380dd1e1e052a01cc3610caa00d42bc865300fa001c91b87d10fb6) (q (ReplayFast.packedGroup 6 0x144089978a80030434003800101d2016c17e89510bb21c42000c007010a0a7c01e8001010e0024027806902060072000c021010a0a7c00384a1008603bc070801f0002175c00192f10356014cb2e8ec300fe483cae180d10a3a028a021c08500420a7c8c9872b0e9a010c2ec8114808701ac02880632ba2019201ec0070c9e00f40218e71007d010e176810d12a100f62eb8391000500c605480d500e9007e00f8032801f09fc31a87c4800f003cad280068033175403a400f80624cdc1de80312652003cad28019264e1994021804b0b12088c01e864b01220594b924091801e5ddc0258475098202ac25e403d80624c9c332800f26525ddc00c95a50086012c2c4822307c200f406f812c807b003c01893292eee0ef499380ff00325694021804b0b1219b40828cb7013600f4b8c404b8b1a04242b840438f2602440214031ab4a00c401f4043831e03ec8258043023e012a018c031259e0ed4210404b8122063c07d90468063003c24a804b0b1e00c4308856d0ace498480b82ea8097033405f849500960b72066c00f0ae212542c5400fa62a569400780e880330064bb88019019a5ddc98340cda68600668da801901d1022631885650111026e012821b196e174a042c0dd0019007e00f80d500290136026905b20be048c74e404d809a04bc0428ea0809b3a64093905c808f010c923809a8087011c0268043019a1a5c0758189309103ae04d804701f2612c07580cd021607dc09a410b8d2e4f0207ec18930a90336066846481f3011c1de800781d2043c0034047819a026c07c800301360334023944e81f315e4c1d929b2e5e61b2075c5b10bde45fa066c3b701d20ee420c809b04ee043c0668207041a07ac0f4809101f2117a066c09b077206e4066845f007d033613b86652781026e010809b019a03ac071800281d700841e480490bb2014204dc0cd0286026c07583b7021601e2075c09b019a050c09e807907921764032409b819a050c04d80eb027a0f2407e85d90f26018a07ec79300f903ae06683b701d2026c06680eb021e01f2075c0cd076e042a04dc0cd028603ac0a483b7000603a42ea8361000e026c04780fd044a1c6c016414982861192075c0dd028611940668143076e000c1b0800d0b02175407e807e819b050c0a48151019a03ac0a7815321520264a1c8f8c82a745242ea943912dd053ea1c945481d750e40a88021141903360a8814f07721a44a5d8659004205240a1823f019a175469240cd8d2219640669439135d033634886592292031c1a0845701ba50e4c1a80cd01fe126407580c127b602c20a8d1490d2219640a48143013250e401089b1139a25e44e090a91205053e3488659013200840a482bf02860374a1c86cb029e05444d889cd28f602844bc89c104fe146c155965d2862075ca154151800a08fc03889c2829346e40a4414f85fe50fa0a4d4390132253ca1c83c4828f033c0a2c02301fe12620a1c463028642040a186932976037428780171ead050e00b813d81e2001400141358cc200fa02ec3e900b903161f480c4816f0fa405b408587ea0212099c3f3010904c61f88084825f0fdc042412b87f60212093c40f0109048e1fe80848243101c042411f8816021208ec3ed0109046e206808482330f34042411789a60212017c147005d03fe286802e812b142c0174053813203fa005c0530015003608b800d0bb2025208bc095019317540644115812a01e403a807d01fa045a089c06b02f6018a088c4a91fd903b6124808e815f175403e4041815e0212010c021008210da04ec2d50109010639f835b0bde1c5c15a86152e8e19b4076853b013a44c43098497008103d607a8994804350d4010900501d100d69f58034817702ec0a540eda86a005c001811100721c6492880f10aca037491a80ed1e0a00bc04a808f241a01f403a809b08de00b413f966302720ce49e74111a86a043600b80e881db50d408640e780fa03f4242807481930f24001403986620324073802f021e00e404283c9000609e434c97ad2b0a03b41df818b06f605a40b885c90bc603c42dc8fda821f0cc477d80c881c7175402440c980721a64064403981ba038c839803919d5038e384811106a2445469b8039822206ac10c820f0792000cc6c903b189a0b9c19d80391e1a038c2d5810f0baa0252087c2a90e52175490f809b30be00b201cc111041e08640d583c931b240ec173833b0072000c01785d5021d00e606d804f00720d1c08e4111866209e4ac2410f80ea012404d86db0059043600b810b8baa000a083c631061a2f443f3410382f6045a000c0012949000e000800281ff00040ea40878002021a01fc001007d03f6000821681f7000414840f3800216a2078c0010aad03be000857a81db000416d40e980020a92071c001127503860008e6481af0004b8640c58002136a05bc00109c102ce00084de8153000468c409b80022f8204bc00115c502560008b6c811f0004691407d8002324a03cc0011a6501d60008a4880e70004538406b8002277a034c0011785019e0008aee80cb0004583406380022b0a028c0011629013e0008c06809300046a040398002368a019c0011acd00b60008c40804f0004558401f80022e7a00ec001153d006e0008a28802b000453d401180022be2006c001151500260008a08800b16e40424001802a) (ReplayFast.packedGroup 6 0x2e008800b017e1764032400b868202fc13f85dd0bbe18c40368305018e16740ec80b5265a02e48be87b52b32464c0d780c928620d943a686f3095602f40d3972b02b6002c37586dd08da11cc0a091e101b2465c03d92e6819302fc06380b922fa57f205cc6310bbe177405f859d016a4cb41a0827f0e9e1fa41b294c904d208bc15180b90e5102d61a080b4818f0d0413f917b016b1cdc39c872b0e9e56aa036c34104fe176c036917b0e721d3c1b2803d26e501b62ee85df0c62167403687430e7202d4996406d8c62177c2ee80bf0b3a031c01c806d0115031e13f82a3241e5974ae1872904d202e635280bd0956056a05ac34104fe1d0c3a3874122fa1ed43f6874d232602e4a648367016a0d9205fc5db017d004e7ca8013286102fe0088039010e247a050c5db014102de39c874f00af0d9c0098364801f159413f83410c62003c162873b0e721ecc3a785a306ca015c00940a1802200f4033803901ba021c05089b1123206c42fa82652b8502a6051800d09320296309807481470ec4003805107ce02a40528419014500ee865803a815f60ac01d40ad825200ea055c203007502a6092803a814b00ec02783b1262a0494a0284630091013e008804e8147012404fc1652571013e01d80dd092604940068f568063175401d804f0062251204dc1db04ae2ef204cc565013206b40d980ad013606c413f86350026015402b82c90e761ecc2c085a2813709fc31a84550a3a54ec3f387e90e561f2439c9193265a069c37f8180813315941a0827f0c6a5974a6482ab1ff64e9c7ca81ad036206cc3f381db015a1cac8c981a730e50246048811b02663b6a048cedd025643d200dc01b01222f8a04bc5150a4200a2013c02714a901de006800707ce4a2423c84968037006c03b409580362412000c0a50001024e00d89428123006c790408f8036550a046ccdf0001022632c8000810f3fd4000408584820002041c01b1545020600d82ce80ff006cc19407da976000203cd27b000101d68d9800080e7460c00040718d260002037c643000101ae320800080d318fc00040678036031a032c01b191d018e00d835e80c3006c4b7405d803625e202dc01b12ed014e00d891080a3491c000404f86020002025c02711f5012600d818e808704fc000403f80ba0b2c05b403d8d22000201dd143000100b69a680008053000404c8d9d005200149238da0805300a4003802d007350e40004029800202646ce802900de271c18083bf21bd00d600680072d525502016c9b700e2271a001c0030001009e013801d005a00d4000801b046a00a48549439128d00d60108001287226aa016c0012102009c250802d0067078c000402d8002026401689a50bae0292016c0dd0141009e01380010132351c81889a4804f0004013802928b200b2018c2ef000100b60138029000242044d04027804e00ac0108d4c804f2b5c0008027005646e45f2402bab4a0002013c01b000208d40bd93d90e9644740ca401da372000200dd1490001005600a96df138d005629080148033006408e81211db5006676c812b21dd005628c89ae801b00040068099002a3ab2006c0010cca460c309800d2275005600086652979003600a80012292143c18082ef01fe19940039183286a18442e2801730961b2c97184ef008e0f4c1af800d02ce0b3c01540178486000200ac001000e125c33280dd002e0c044258015230618fc01a855f12d9005e0008665227500560008201230618fc01a401181320002006c2cf013d000e04c90b31ead000600083c9000500060018001000e4c5400b800d0bb2009c008400d8002001c0018017011e01c403c4003805a0374001800d0036008400180e3002a000c00e8018805b0184074401580060054057402780e2019200fc6330cee144c29080b0803b00040038197067a1fb42ea808f007e18cc803867700f2144c34b80fc8037175401640158002006c98a8014803702040008015821e03a2004c4690c661a92000c0dd002a03a400b80010bb20194033801f002a00042ec802101d20034035801700ce009c00497990e524474978801501d21a6404197190036176c0aa401b8042005400085d900a203c431880e90cea0cdc0464001802a03a400b80790152006c00084c7011d006e00a80e92e9200540748017012e03740068031022a15a4978858b0766034c388401580c2007400a801b043e0084019803b25e2000c2ea80a900920cf406e800d0062070401c978b096a1d340d68177228e490201dc033002a006c01081ab038e000c2ea80a90092021401cc33d00720a0415181c101ce5b3439487e7012a083c065974f0bfa00ec07680f0806700e4019401580720054019c0c900f9005600a92f10065005601081ab00ea00542ea8043000600342b482d12d9a091407840338032000a00dc03900c2006c00ec0c90059006e010801b009200cc2ea80430006003404980148037006c03080a901ae17540218003001a005c16892f1005203c40d5971b0619006e00d80dd001a00742ea80030126005c039401d80fa0cf400e80748037006c006803d0087175400181cf25e100f603e831900e9006e140801b0006175403e833d098e023c04480f10e0e045a00dc3ad007a0cf400d403d88d6041c16880f0803f00042638010803b04e40804009853e009c031806501e6))) (q (ReplayFast.packedGroup 5 0x16003801b00421714008800b01260254047809702320014887400d80420044005801b0032001c0098041012a0014047400b803200340528499000e00f4039806f015e125c00d84ef00421714308800b004605cc2e983130185008e00680a52422125c1d884990182009401e8073003613bc308800b0436174a00dc00b003600bc058401b8016006c1968085262a00e4756401b81fe00b200cc0a5001a125c24c80a9009d005e01e80188017008400540138b8a01040498097221e442c0988ef48017007401c800b002615040244013802e006c00b93150072004c02e85d500c1004e0058013000e15042e28145004600e4067808b01ba0394394872b223a1d34803807f06cd008e00b8007262a00e407a40138016018c0099613001a00f4039823b0c26011c24b401f801a00f420c8028802f00f4003807300d2005c04e8019815617ea00bc00b0a821192005c00b002700e4040400b80c6001c009801f002e014411f80190022002a00cc0510912143c0b08035013e154400c849f004602cc3c391f5006e04ac87b8fe92fce3ec201bcedf1cfe5f9c73a401980a200d40278018802f00440288017000e007c0098063047e0f94005808d003200ec0238ee1025643e2005c0dd00ce036c5f88d770296307c6b8863b0016017c9c896952a4e026c3f681970131005e003801300ae00446b885d7002e2bca00fc00700264c5400f803700ae1b0201bc00d007a02a4014c07d092d007e0098063001a00f4003848900e6184c24c8497015e028c02384191fda3b8482980c5014e1e1c01f91f52f75004e031803d000e004c00f800d005202bc0364029801a00f40398613092e104c0238028803f004c031803d000e0034039861300d2125c24c8035008e007a014c11121f1007e87c80af0221006601d80188027004c04f801300c601440b0801f015200d40488023815a2e7200fc00d00a2001c24b80230b8a01dc274401380ae096c02b80db00c6122414f96cb00aa0194009807b027204ec0148521003e414487e87e70e56053402280372ea24a82014c029262a116203dd01b2f7a148425284a70e8646046044013801a015c01e81370026033c036c07d0931019602b80b1028a04dc067801280af00f4bd14055800e1714289829f00aa18cc33b87e70e56051c02240558072271a00dd315003617540414013ac2602ea007c00b0bb600c400e808700221242005c00b01ba010a005c06d001e0154032800b0aca09fc2ee85df0c620d0405b932d01ee004c02b85130e9a1f2423384ab014201ac260400f80ca002c13f85dd0bbe01b48bd9003001d01b603285db010e00e402940658bae) (q (ReplayFast.packedGroup 3 0xe44e1400181ba0002001c0dd00a2000c000802700ea01ac02c823e8003003400480430bae00e40008003005640d2004c00d002200342b28043001609fc01c800508d2131c0098009001e1ca402d959b2b7e014a009c03d0112008401c8033138d001601c8004801f003cb3a9698802300f404480390baa2652006c0030086002c01080110072273402e800f2a761f9c3958702801700c400e80110072253a003c071011200ca002c04b000700f403c80050072001c06e850f0005001e8078005800e00142328016800f0014055803d003e17ea002c039001600d4003801b0042171400c800d000a0134023801520c1) (ReplayFast.packedGroup 0 0x1440008003000e002400284c700a200ac000823e8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39538 : (runProg 6 (evenMask 217) (s39538,get4 s39538 0) p39538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h64 h78 h79 h84 h102 h108 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39538 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4027 u12 12),Z7301,(R u1 Z4 1)⟩,⟨(R u84 Z1010 84),(R Z4957 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1830,Z5487,Z1830,Z1830⟩,⟨(R u57 Z2941 57),Z6262,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,Z4391,Z7531,Z269⟩,⟨(R u57 Z1242 57),Z5198,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5593,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3258 u125 125),Z6757,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4744 u12 12) u78 78),(R Z7794 u116 116),(R u79 Z520 79)⟩,⟨(R u84 Z1440 84),Z5291,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2342 u125 125),Z5691,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3472,Z6889,Z3472,Z3472⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R Z4838 u12 12) u102 102),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1659,Z5384,Z1659,Z1659⟩,⟨(R u54 Z2573 54),Z5810,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3710,(R Z7043 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4099 u78 78),Z7399,(R u65 Z32 65)⟩,⟨Z1077,(R (R Z4980 u78 78) u102 102),Z1077,Z1077⟩,⟨(R (R Z1869 u108 108) u116 116),Z5520,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6394 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4473,(R Z7616 u116 116),(R u7 Z336 7)⟩,⟨Z1296,Z5221,Z1296,Z1296⟩,⟨Z2189,Z5615,Z2189,Z2189⟩,⟨Z3321,(R Z6791 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z580,(R Z4782 u12 12),Z580,Z580⟩,⟨(R Z1496 u125 125),Z5319,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2413,(R Z5720 u102 102),Z2413,Z2413⟩,⟨Z3546,Z6924,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),(R Z4859 u12 12),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5418,Z1712,Z1712⟩,⟨Z2634,Z5846,Z2634,Z2634⟩,⟨Z3757,Z7107,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4247,(R Z7445 u28 28),(R u65 Z64 65)⟩,⟨Z1110,(R (R Z5004 u78 78) u102 102),Z1110,Z1110⟩,⟨(R u54 Z1943 54),(R Z5540 u102 102),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z3047 121),(R Z6542 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4567,(R (R Z7695 u28 28) u116 116),(R u65 Z418 65)⟩,⟨Z1358,Z5241,Z1358,Z1358⟩,⟨(R Z2238 u108 108),Z5638,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3376,Z6830,Z3376,Z3376⟩⟩,⟨⟨(R Z625 u15 15),(R Z4800 u12 12),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1560,Z5342,Z1560,Z1560⟩,⟨Z2454,(R Z5752 u102 102),Z2454,Z2454⟩,⟨Z3591,Z6962,Z3591,Z3591⟩⟩,⟨⟨Z899,(R Z4883 u12 12),Z899,Z899⟩,⟨(R Z1760 u102 102),Z5437,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2690 u20 20),Z5998,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3824,Z7191,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4313,(R Z7486 u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1148 7),(R Z5027 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u56 56),Z5564,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6716,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z476,Z4671,(R Z7749 u28 28),Z476⟩,⟨Z1421,(R Z5263 u102 102),Z1421,Z1421⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5666,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3427,(R Z6854 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z4818 u12 12),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1606,(R Z5363 u102 102),Z1606,Z1606⟩,⟨(R Z2506 u108 108),Z5777,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3642,(R Z6996 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z941 u20 20),(R Z4936 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5462 u102 102),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6142,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3875,Z7240,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4059 u78 78),Z7314,(R u1 Z9 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4964 u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1834,Z5493,Z1834,Z1834⟩,⟨(R u121 Z2949 121),(R Z6310 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4423,Z7540,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u57 Z1251 57),Z5202,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2136,(R Z5599 u102 102),Z2136,Z2136⟩,⟨(R u126 Z3291 126),Z6764,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4750 u12 12) u78 78),(R Z7810 u116 116),(R u79 Z526 79)⟩,⟨Z1464,Z5297,Z1464,Z1464⟩,⟨(R Z2347 u125 125),Z5697,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3500,Z6893,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z791 79),(R Z4842 u12 12),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u1 Z1674 1),Z5391,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2596,Z5821,Z2596,Z2596⟩,⟨Z3729,Z7059,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4195,(R Z7413 u28 28),(R u1 Z36 1)⟩,⟨(R u54 Z1083 54),(R Z4989 u78 78),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1893,Z5524,Z1893,Z1893⟩,⟨(R u57 Z3019 57),Z6418,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4515 u102 102),(R Z7641 u116 116),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5225,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2198 44),Z5619,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3333,Z6798,Z3333,Z3333⟩⟩,⟨⟨Z589,(R Z4786 u12 12),Z589,Z589⟩,⟨(R u126 Z1530 126),Z5326,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2426 u15 15),(R Z5726 u102 102),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3563,Z6933,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),(R Z4866 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z5422,Z1729,Z1729⟩,⟨Z2656,Z5862,Z2656,Z2656⟩,⟨Z3763,(R Z7131 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4263,(R Z7450 u28 28),(R u65 Z68 65)⟩,⟨(R Z1125 u118 118),(R (R Z5010 u78 78) u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1987 7),Z5544,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3057 121),(R Z6566 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4599,Z7707,(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),Z5248,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2244 44),Z5652,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3385,Z6836,Z3385,Z3385⟩⟩,⟨⟨Z644,(R Z4804 u12 12),Z644,Z644⟩,⟨Z1571,Z5346,Z1571,Z1571⟩,⟨(R u44 Z2472 44),Z5756,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3613,Z6970,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z904 84),(R Z4889 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1764 u102 102),Z5445,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u117 Z2761 117),Z6046,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3835,Z7206,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4327 u102 102),Z7504,(R u84 Z183 84)⟩,⟨Z1196,(R Z5034 u78 78),Z1196,Z1196⟩,⟨(R u57 Z2086 57),Z5570,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),Z6722,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z486,Z4691,(R Z7754 u28 28),Z486⟩,⟨Z1426,Z5269,Z1426,Z1426⟩,⟨Z2308,Z5672,Z2308,Z2308⟩,⟨Z3443,(R Z6861 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4824 u12 12),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5367 u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5789,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3651,Z7004,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z4941 u78 78) u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1818,Z5466,Z1818,Z1818⟩,⟨(R u117 Z2862 117),Z6182,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3883,Z7258,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4071 u78 78),Z7348,(R u1 Z15 1)⟩,⟨(R Z1046 u53 53),(R (R Z4968 u78 78) u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u44 Z1838 44),Z5508,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2955 121),Z6338,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4439,(R Z7589 u28 28),(R u7 Z305 7)⟩,⟨(R u121 Z1271 121),Z5209,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2169,(R Z5603 u102 102),Z2169,Z2169⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6774,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z535,(R Z4771 u12 12),(R Z7840 u116 116),Z535⟩,⟨(R (R Z1472 u30 30) u61 61),Z5305,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z5709 u102 102),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3506,Z6898,Z3506,Z3506⟩⟩,⟨⟨Z811,(R Z4848 u12 12),Z811,Z811⟩,⟨(R u65 Z1694 65),Z5398,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z5827,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3735,(R Z7072 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4209 u102 102),Z7428,(R u1 Z40 1)⟩,⟨(R u54 Z1092 54),(R Z4993 u78 78),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1925,Z5530,Z1925,Z1925⟩,⟨(R u57 Z3029 57),Z6462,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4531 u102 102),Z7652,(R u7 Z344 7)⟩,⟨Z1328,Z5233,Z1328,Z1328⟩,⟨Z2226,Z5625,Z2226,Z2226⟩,⟨Z3352,Z6809,Z3352,Z3352⟩⟩,⟨⟨(R Z596 u108 108),(R Z4790 u12 12),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1541 126),Z5330,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2433,(R Z5733 u102 102),Z2433,Z2433⟩,⟨Z3569,Z6939,Z3569,Z3569⟩⟩,⟨⟨Z882,(R Z4870 u12 12),Z882,Z882⟩,⟨Z1740,Z5426,Z1740,Z1740⟩,⟨(R Z2662 u116 116),Z5962,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3787,Z7138,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4279,Z7458,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5014 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z5550,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3069,Z6602,Z3069,Z3069⟩⟩,⟨⟨Z450,Z4623,(R Z7734 u28 28),Z450⟩,⟨Z1381,Z5252,Z1381,Z1381⟩,⟨(R u44 Z2250 44),(R Z5656 u102 102),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3412,(R Z6841 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z657,(R Z4808 u12 12),Z657,Z657⟩,⟨(R u79 Z1585 79),(R Z5352 u102 102),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2489,Z5762,Z2489,Z2489⟩,⟨Z3618,Z6975,Z3618,Z3618⟩⟩,⟨⟨Z909,(R Z4903 u12 12),Z909,Z909⟩,⟨Z1788,Z5452,Z1788,Z1788⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6110,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3858,(R Z7213 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4347,(R Z7512 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5040 u78 78),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2097 57),Z5576,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3211,Z6733,Z3211,Z3211⟩⟩,⟨⟨Z490,(R (R Z4736 u12 12) u78 78),Z7771,Z490⟩,⟨Z1430,Z5276,Z1430,Z1430⟩,⟨(R (R Z2319 u46 46) u61 61),Z5678,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3451,(R Z6867 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z4828 u12 12),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1643,Z5373,Z1643,Z1643⟩,⟨(R u121 Z2547 121),Z5796,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,Z7019,Z3670,Z3670⟩⟩,⟨⟨(R u84 Z997 84),(R Z4946 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,Z5474,Z1822,Z1822⟩,⟨(R u120 Z2924 120),Z6202,(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨(R Z3983 u12 12),Z7293,(R Z3983 u12 12),(R Z3983 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4089 u78 78),Z7363,(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R Z4973 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1857,Z5512,Z1857,Z1857⟩,⟨(R u121 Z2962 121),Z6366,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4463,(R Z7594 u28 28),(R u7 Z312 7)⟩,⟨(R u121 Z1279 121),Z5214,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u108 108),Z5609,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6786,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z574,(R Z4775 u12 12),Z574,Z574⟩,⟨Z1484,Z5314,Z1484,Z1484⟩,⟨Z2404,(R Z5715 u102 102),Z2404,Z2404⟩,⟨Z3524,Z6919,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4853 u12 12) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5406,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,Z5838,Z2620,Z2620⟩,⟨Z3752,Z7084,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4223,Z7438,(R u1 Z44 1)⟩,⟨Z1104,(R Z5000 u78 78),Z1104,Z1104⟩,⟨Z1931,(R Z5534 u102 102),Z1931,Z1931⟩,⟨(R u57 Z3033 57),Z6522,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4559,(R Z7688 u28 28),(R u1 Z396 1)⟩,⟨Z1338,Z5237,Z1338,Z1338⟩,⟨Z2234,Z5632,Z2234,Z2234⟩,⟨Z3359,Z6821,Z3359,Z3359⟩⟩,⟨⟨Z609,(R Z4794 u12 12),Z609,Z609⟩,⟨Z1554,Z5338,Z1554,Z1554⟩,⟨(R u79 Z2440 79),(R Z5741 u102 102),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3575,Z6951,Z3575,Z3575⟩⟩,⟨⟨(R u84 Z891 84),(R Z4876 u12 12),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1753,(R Z5432 u102 102),Z1753,Z1753⟩,⟨Z2669,Z5978,Z2669,Z2669⟩,⟨Z3799,Z7158,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,Z4289,(R Z7466 u116 116),Z141⟩,⟨(R u7 Z1141 7),(R Z5021 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,Z5554,Z2035,Z2035⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6682 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z462 u12 12),Z4649,(R Z7741 u28 28),(R Z462 u12 12)⟩,⟨Z1390,(R Z5259 u102 102),Z1390,Z1390⟩,⟨(R u44 Z2259 44),(R Z5662 u102 102),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3420,Z6848,Z3420,Z3420⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4814 u12 12),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1592,Z5356,Z1592,Z1592⟩,⟨(R Z2502 u108 108),Z5769,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3633,(R Z6990 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z932,(R Z4929 u78 78),Z932,Z932⟩,⟨Z1794,(R Z5456 u102 102),Z1794,Z1794⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6126,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3863,Z7230,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z258,(R Z4377 u102 102),Z7517,Z258⟩,⟨(R u120 Z1223 120),(R Z5046 u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2117 121),Z5589,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6750,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R (R Z4740 u12 12) u78 78) u102 102),(R Z7780 u116 116),(R (R Z514 u12 12) u15 15)⟩,⟨(R u84 Z1435 84),Z5283,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2326,Z5682,Z2326,Z2326⟩,⟨Z3458,Z6885,Z3458,Z3458⟩⟩,⟨⟨Z773,(R Z4832 u12 12),Z773,Z773⟩,⟨Z1655,Z5377,Z1655,Z1655⟩,⟨Z2560,Z5802,Z2560,Z2560⟩,⟨Z3692,(R Z7034 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R u84 Z1002 84),(R Z4953 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 Z1826 44),Z5480,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6242,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨(R Z3995 u12 12),(R Z7297 u28 28),(R Z3995 u12 12),(R Z3995 u12 12)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4043 u12 12),Z7308,(R u1 Z5 1)⟩,⟨(R u84 Z1013 84),(R Z4958 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1831,Z5488,Z1831,Z1831⟩,⟨(R u57 Z2946 57),Z6294,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,Z4399,Z7532,Z270⟩,⟨(R u57 Z1245 57),Z5199,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z5596,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3259 u125 125),Z6758,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z522,(R (R Z4745 u12 12) u78 78),Z7798,Z522⟩,⟨Z1443,Z5292,Z1443,Z1443⟩,⟨(R Z2344 u125 125),Z5692,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3489,Z6890,Z3489,Z3489⟩⟩,⟨⟨(R Z782 u15 15),(R Z4839 u12 12),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u1 Z1663 1),Z5385,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z5816,Z2576,Z2576⟩,⟨Z3713,Z7044,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4115 u78 78),Z7400,(R u65 Z33 65)⟩,⟨Z1079,(R Z4981 u78 78),Z1079,Z1079⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5521 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6406,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4477,(R Z7625 u116 116),(R u7 Z337 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5222,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2194 44),Z5616,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3322,Z6794,Z3322,Z3322⟩⟩,⟨⟨Z583,(R Z4783 u12 12),Z583,Z583⟩,⟨(R Z1497 u125 125),Z5320,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2415,(R Z5723 u102 102),Z2415,Z2415⟩,⟨Z3547,Z6925,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),(R Z4861 u12 12),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z5419,Z1723,Z1723⟩,⟨Z2637,Z5852,Z2637,Z2637⟩,⟨Z3758,(R Z7118 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4251,(R Z7446 u28 28),(R u65 Z65 65)⟩,⟨Z1113,(R (R Z5005 u78 78) u102 102),Z1113,Z1113⟩,⟨(R u7 Z1981 7),(R Z5541 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),(R Z6550 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4583,Z7697,(R u65 Z421 65)⟩,⟨(R Z1362 u28 28),Z5245,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2239 u108 108),Z5641,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3380,Z6831,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z637 79),(R Z4801 u12 12),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1562,Z5343,Z1562,Z1562⟩,⟨(R u44 Z2459 44),Z5753,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3593,Z6964,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z901 84),(R Z4884 u12 12),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1761 u102 102),Z5441,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6002,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3825,(R Z7192 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4315,(R Z7491 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1149 7),(R Z5028 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2073 120),Z5565,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3200 126),Z6717,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z480,Z4675,(R Z7751 u28 28),Z480⟩,⟨(R u84 Z1422 84),(R Z5266 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5667,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3428,Z6856,Z3428,Z3428⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4819 u12 12),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1614,(R Z5364 u102 102),Z1614,Z1614⟩,⟨Z2507,Z5778,Z2507,Z2507⟩,⟨Z3645,(R Z6998 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z942 u20 20),(R Z4937 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1815 u67 67),(R Z5463 u102 102),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6162 u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3880,Z7242,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4061 u78 78),Z7315,(R u1 Z12 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4965 u78 78),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 Z1835 44),Z5494,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u121 Z2951 121),Z6314,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102),(R Z4427 u102 102),(R Z7568 u28 28),(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102)⟩,⟨(R u121 Z1265 121),Z5206,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2140 44),(R Z5600 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6765,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z529,(R Z4768 u12 12),(R Z7815 u116 116),Z529⟩,⟨(R (R Z1469 u30 30) u61 61),Z5298,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z5701,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,Z6894,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z794 79),(R Z4843 u12 12),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u1 Z1678 1),Z5395,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5822,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3730,Z7061,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4199,(R Z7421 u116 116),(R u1 Z37 1)⟩,⟨(R u54 Z1086 54),(R Z4990 u78 78),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1894 u53 53),Z5525,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3020 57),Z6438,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4519 u102 102),(R Z7643 u28 28),(R u7 Z341 7)⟩,⟨Z1319,Z5227,Z1319,Z1319⟩,⟨Z2202,Z5620,Z2202,Z2202⟩,⟨Z3339,Z6800,Z3339,Z3339⟩⟩,⟨⟨Z593,(R Z4787 u12 12),Z593,Z593⟩,⟨(R u126 Z1533 126),Z5327,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2428,(R Z5730 u102 102),Z2428,Z2428⟩,⟨Z3564,(R Z6936 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z864,(R Z4867 u12 12),Z864,Z864⟩,⟨Z1734,Z5423,Z1734,Z1734⟩,⟨Z2658,Z5868,Z2658,Z2658⟩,⟨Z3764,(R Z7134 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4269 u102 102),(R (R Z7451 u28 28) u116 116),(R u65 Z69 65)⟩,⟨(R Z1126 u118 118),(R (R Z5011 u78 78) u102 102),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1990 7),Z5545,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),Z6570,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4615,Z7718,(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),Z5249,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2245 44),(R Z5653 u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3386,(R Z6837 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z4805 u12 12),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1580,Z5347,Z1580,Z1580⟩,⟨(R (R Z2478 u46 46) u64 64),Z5759,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3614,Z6971,Z3614,Z3614⟩⟩,⟨⟨(R u84 Z905 84),(R Z4892 u12 12),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,Z5446,Z1765,Z1765⟩,⟨(R u117 Z2764 117),Z6054,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3837,Z7207,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4331,Z7506,(R u84 Z187 84)⟩,⟨(R Z1203 u20 20),(R Z5035 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2089 57),Z5571,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),Z6724,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4731,(R (R Z7766 u28 28) u116 116),(R Z487 u78 78)⟩,⟨Z1427,Z5270,Z1427,Z1427⟩,⟨Z2310,Z5673,Z2310,Z2310⟩,⟨Z3445,Z6863,Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4825 u12 12),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5368 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z5790,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,Z7006,Z3661,Z3661⟩⟩,⟨⟨(R u84 Z952 84),(R Z4942 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1819,Z5467,Z1819,Z1819⟩,⟨(R u120 Z2912 120),Z6190,(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨Z3885,Z7262,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4079 u78 78) u102 102),(R Z7353 u28 28),(R u1 Z16 1)⟩,⟨(R Z1049 u53 53),(R Z4969 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1845,Z5509,Z1845,Z1845⟩,⟨(R u121 Z2956 121),(R Z6342 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4441,(R Z7590 u28 28),(R u7 Z306 7)⟩,⟨(R u121 Z1274 121),Z5210,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,(R Z5606 u102 102),Z2171,Z2171⟩,⟨(R u126 Z3302 126),Z6779,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4772 u12 12),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1475,Z5306,Z1475,Z1475⟩,⟨Z2401,(R Z5710 u102 102),Z2401,Z2401⟩,⟨Z3517,(R Z6899 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4849 u12 12) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5401,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z5830,Z2613,Z2613⟩,⟨Z3737,Z7073,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4211 u102 102),(R Z7432 u116 116),(R u1 Z41 1)⟩,⟨(R u54 Z1095 54),(R Z4995 u78 78),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u54 Z1927 54),Z5531,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z3030 57),(R Z6494 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z387,(R Z4535 u102 102),Z7655,Z387⟩,⟨Z1331,Z5234,Z1331,Z1331⟩,⟨Z2230,Z5626,Z2230,Z2230⟩,⟨Z3353,Z6815,Z3353,Z3353⟩⟩,⟨⟨(R Z597 u108 108),(R Z4791 u12 12),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1544 126),Z5331,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u79 Z2434 79),(R Z5736 u102 102),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3570,Z6948,Z3570,Z3570⟩⟩,⟨⟨Z884,(R Z4871 u12 12),Z884,Z884⟩,⟨Z1741,Z5429,Z1741,Z1741⟩,⟨(R Z2663 u116 116),Z5966,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3789,Z7146,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4283,(R Z7459 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5015 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z5551,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6618,Z3071,Z3071⟩⟩,⟨⟨Z457,Z4627,(R Z7736 u28 28),Z457⟩,⟨Z1387,Z5256,Z1387,Z1387⟩,⟨(R u44 Z2253 44),(R Z5657 u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3413,(R Z6843 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z663,(R Z4811 u12 12),Z663,Z663⟩,⟨Z1586,Z5353,Z1586,Z1586⟩,⟨Z2495,Z5766,Z2495,Z2495⟩,⟨Z3619,(R Z6980 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z910,(R Z4922 u78 78),Z910,Z910⟩,⟨Z1789,Z5453,Z1789,Z1789⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6114,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3859,(R Z7217 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4363,Z7513,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5041 u78 78),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u57 Z2100 57),Z5586,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6738 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4737 u12 12) u78 78),(R Z7774 u116 116),(R Z491 u78 78)⟩,⟨(R u84 Z1431 84),Z5278,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5679,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3452,(R Z6876 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z754 79),(R Z4829 u12 12),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1644,Z5374,Z1644,Z1644⟩,⟨(R u121 Z2548 121),Z5797,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z7020 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z998 84),(R Z4950 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u44 Z1823 44),Z5475,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6206,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨(R Z3985 u12 12),Z7294,(R Z3985 u12 12),(R Z3985 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4091 u78 78),Z7367,(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R Z4977 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5514,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2963 121),Z6370,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4467,(R (R Z7595 u28 28) u116 116),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),Z5215,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u108 108),Z5610,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3306 126),Z6787,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z575,(R Z4776 u12 12),Z575,Z575⟩,⟨Z1487,Z5315,Z1487,Z1487⟩,⟨Z2407,(R Z5716 u102 102),Z2407,Z2407⟩,⟨Z3525,Z6920,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4854 u12 12) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5407,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z5841,Z2623,Z2623⟩,⟨Z3753,(R Z7085 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4227,Z7439,(R u1 Z45 1)⟩,⟨Z1105,(R Z5001 u78 78),Z1105,Z1105⟩,⟨(R u54 Z1934 54),(R Z5535 u102 102),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3034 57),(R Z6526 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4561,(R Z7689 u28 28),(R u1 Z398 1)⟩,⟨Z1339,Z5238,Z1339,Z1339⟩,⟨Z2235,Z5633,Z2235,Z2235⟩,⟨Z3372,Z6823,Z3372,Z3372⟩⟩,⟨⟨Z618,(R Z4797 u12 12),Z618,Z618⟩,⟨Z1555,Z5339,Z1555,Z1555⟩,⟨(R u79 Z2443 79),(R Z5742 u102 102),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3577,(R Z6957 u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u84 Z892 84),(R Z4877 u12 12),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1754,Z5433,Z1754,Z1754⟩,⟨Z2674,Z5986,Z2674,Z2674⟩,⟨Z3800,Z7179,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4291,Z7469,(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1143 7),(R Z5022 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,Z5557,Z2041,Z2041⟩,⟨(R Z3119 u116 116),(R Z6702 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z464 u12 12),Z4651,(R Z7742 u28 28),(R Z464 u12 12)⟩,⟨Z1391,(R Z5260 u102 102),Z1391,Z1391⟩,⟨(R u44 Z2263 44),Z5663,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3422,Z6849,Z3422,Z3422⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4815 u12 12) u102 102),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u79 Z1595 79),Z5357,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2503 u108 108),Z5772,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3635,(R Z6992 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z935,(R Z4930 u78 78),Z935,Z935⟩,⟨Z1799,(R Z5457 u102 102),Z1799,Z1799⟩,⟨Z2825,(R Z6130 u28 28),Z2825,Z2825⟩,⟨Z3864,Z7232,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z261,(R Z4379 u102 102),(R Z7520 u116 116),Z261⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5056 u78 78),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2119 121),Z5590,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3237 u61 61),Z6752,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4741 u12 12) u78 78),(R Z7785 u116 116),(R (R Z515 u12 12) u15 15)⟩,⟨Z1436,Z5285,Z1436,Z1436⟩,⟨Z2330,Z5686,Z2330,Z2330⟩,⟨Z3469,Z6886,Z3469,Z3469⟩⟩,⟨⟨Z774,(R Z4833 u12 12),Z774,Z774⟩,⟨Z1656,Z5380,Z1656,Z1656⟩,⟨(R u54 Z2561 54),Z5805,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3696,(R Z7036 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u84 Z1004 84),(R Z4954 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 Z1827 44),Z5481,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6250,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨(R Z3999 u12 12),Z7298,(R Z3999 u12 12),(R Z3999 u12 12)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4047 u12 12),(R Z7310 u28 28),(R u1 Z6 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4959 u78 78),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 Z1832 44),Z5489,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u57 Z2947 57),Z6298,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4415,Z7533,(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u57 Z1248 57),Z5200,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z5597,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3260 u125 125),Z6759,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z523,(R (R Z4746 u12 12) u78 78),(R Z7801 u116 116),Z523⟩,⟨Z1447,Z5293,Z1447,Z1447⟩,⟨(R Z2345 u125 125),Z5693,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3495,(R Z6891 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z4840 u12 12),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R u1 Z1666 1),Z5388,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2579 54),Z5817,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3715,Z7055,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4119 u78 78),(R Z7401 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u54 Z1080 54),(R Z4984 u78 78),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1871,Z5522,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4479,Z7635,(R u7 Z338 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5223,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2195 44),Z5617,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z3323,Z6795,Z3323,Z3323⟩⟩,⟨⟨Z584,(R Z4784 u12 12),Z584,Z584⟩,⟨(R Z1498 u125 125),Z5321,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2418,(R Z5724 u102 102),Z2418,Z2418⟩,⟨Z3548,Z6926,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z853 65),(R Z4862 u12 12),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,(R Z5420 u102 102),Z1724,Z1724⟩,⟨Z2651,Z5855,Z2651,Z2651⟩,⟨Z3759,(R Z7128 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4255,(R Z7447 u28 28),(R u65 Z66 65)⟩,⟨Z1114,(R (R Z5006 u78 78) u102 102),Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z5542,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3055 121),(R Z6558 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4587,Z7700,(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),Z5246,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2240 u108 108),Z5642,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3382,Z6832,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4802 u12 12) u102 102),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1564,Z5344,Z1564,Z1564⟩,⟨(R u44 Z2461 44),Z5754,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3595,Z6965,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z902 84),(R Z4887 u12 12),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1762,(R Z5443 u102 102),Z1762,Z1762⟩,⟨(R u117 Z2757 117),Z6018,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3830,Z7203,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4319,Z7501,(R u84 Z181 84)⟩,⟨Z1182,(R Z5029 u78 78),Z1182,Z1182⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5566,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3202 126),Z6719,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z481,Z4685,(R (R Z7752 u28 28) u116 116),Z481⟩,⟨Z1423,(R Z5267 u102 102),Z1423,Z1423⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5670,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3430,Z6857,Z3430,Z3430⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4820 u12 12),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5365 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z5782,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,(R (R Z6999 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z943,(R Z4939 u78 78),Z943,Z943⟩,⟨(R (R Z1816 u67 67) u103 103),Z5464,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6174,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3881,(R Z7246 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4063 u78 78),(R Z7322 u28 28),(R u1 Z13 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4966 u78 78),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u44 Z1836 44),Z5497,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 Z2952 121),Z6318,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),Z4431,(R Z7578 u28 28),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨(R u121 Z1268 121),Z5207,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2151 44),(R Z5601 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3293 126),Z6768,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4769 u12 12),(R Z7825 u116 116),(R u79 Z531 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5301,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z5707,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z6895,Z3503,Z3503⟩⟩,⟨⟨Z803,(R Z4844 u12 12),Z803,Z803⟩,⟨(R u65 Z1689 65),Z5396,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z5823,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3732,Z7068,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4203,(R Z7424 u28 28),(R u1 Z38 1)⟩,⟨Z1088,(R (R Z4991 u78 78) u102 102),Z1088,Z1088⟩,⟨(R u117 Z1914 117),Z5526,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3021 57),(R Z6442 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4523 u102 102),(R Z7649 u28 28),(R u7 Z342 7)⟩,⟨Z1322,Z5228,Z1322,Z1322⟩,⟨Z2204,Z5623,Z2204,Z2204⟩,⟨Z3341,Z6801,Z3341,Z3341⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4788 u12 12) u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1535 126),Z5328,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2430,(R Z5731 u102 102),Z2430,Z2430⟩,⟨Z3566,Z6937,Z3566,Z3566⟩⟩,⟨⟨Z873,(R Z4868 u12 12),Z873,Z873⟩,⟨Z1735,Z5424,Z1735,Z1735⟩,⟨(R Z2660 u116 116),Z5954,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3776,(R (R Z7135 u28 28) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4271 u102 102),Z7455,(R u65 Z70 65)⟩,⟨(R Z1127 u118 118),(R Z5012 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1992 7),Z5546,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z6590,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,Z4619,Z7724,Z436⟩,⟨Z1369,Z5250,Z1369,Z1369⟩,⟨(R u44 Z2247 44),(R Z5654 u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3388,(R Z6839 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z653,(R Z4806 u12 12),Z653,Z653⟩,⟨(R u79 Z1582 79),Z5350,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2482,Z5760,Z2482,Z2482⟩,⟨Z3615,(R Z6972 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u84 Z906 84),(R Z4893 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,Z5447,Z1773,Z1773⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6062 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3841,Z7209,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4339,Z7507,(R (R Z189 u67 67) u72 72)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5036 u78 78),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2091 57),Z5572,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3209 126),(R Z6729 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4734 u12 12) u78 78),(R (R Z7768 u28 28) u116 116),(R Z488 u78 78)⟩,⟨(R u84 Z1428 84),Z5271,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5674,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3446,Z6864,Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4826 u12 12),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1633,(R Z5371 u102 102),Z1633,Z1633⟩,⟨(R u121 Z2542 121),Z5794,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7007 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z958,(R Z4944 u78 78),Z958,Z958⟩,⟨(R u44 Z1820 44),Z5471,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 Z2913 120),(R Z6194 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3886,(R Z7263 u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4083 u78 78),(R Z7355 u28 28),(R u1 Z17 1)⟩,⟨Z1054,(R Z4970 u78 78),Z1054,Z1054⟩,⟨Z1848,(R Z5510 u102 102),Z1848,Z1848⟩,⟨(R u121 Z2957 121),Z6350,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4443,(R Z7591 u28 28),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),(R Z5211 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,(R Z5607 u102 102),Z2180,Z2180⟩,⟨(R u126 Z3303 126),Z6781,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4773 u12 12) u102 102),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1478,Z5312,Z1478,Z1478⟩,⟨Z2402,(R Z5711 u102 102),Z2402,Z2402⟩,⟨Z3519,Z6900,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4850 u12 12) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5402,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2614,Z5831,Z2614,Z2614⟩,⟨Z3739,Z7075,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,(R Z7434 u28 28),(R u1 Z42 1)⟩,⟨(R Z1097 u30 30),(R Z4996 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1928,(R Z5532 u102 102),Z1928,Z1928⟩,⟨(R u57 Z3031 57),Z6498,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4547 u102 102),(R Z7658 u116 116),(R u1 Z389 1)⟩,⟨Z1336,Z5235,Z1336,Z1336⟩,⟨Z2232,Z5630,Z2232,Z2232⟩,⟨Z3355,Z6818,Z3355,Z3355⟩⟩,⟨⟨(R Z598 u108 108),(R Z4792 u12 12),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1547 u78 78),Z5333,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u79 Z2437 79),(R Z5737 u102 102),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3572,(R Z6949 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z885 u20 20),(R Z4874 u12 12),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1746,Z5430,Z1746,Z1746⟩,⟨(R Z2664 u116 116),Z5970,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3795,Z7147,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4285,Z7461,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5016 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z5552,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u44 Z3079 44),(R Z6622 u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z459,Z4643,(R Z7738 u28 28),Z459⟩,⟨Z1388,Z5257,Z1388,Z1388⟩,⟨(R u44 Z2254 44),(R Z5658 u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3415,(R (R Z6846 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z673 u30 30),(R Z4812 u12 12),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u79 Z1589 79),Z5354,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2500,Z5767,Z2500,Z2500⟩,⟨Z3620,Z6983,Z3620,Z3620⟩⟩,⟨⟨Z915,(R Z4925 u78 78),Z915,Z915⟩,⟨Z1790,(R Z5454 u102 102),Z1790,Z1790⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6118,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3860,Z7227,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4367,Z7514,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1219 84),(R Z5042 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2112 121),(R Z5587 u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6739,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4738 u12 12) u78 78),Z7777,(R Z492 u78 78)⟩,⟨Z1432,Z5279,Z1432,Z1432⟩,⟨(R Z2321 u61 61),Z5680,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3454,(R Z6881 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z758,(R Z4830 u12 12),Z758,Z758⟩,⟨Z1653,Z5375,Z1653,Z1653⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5800,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3690,Z7021,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z999 84),(R Z4951 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1824,Z5476,Z1824,Z1824⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6222,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨(R Z3987 u12 12),Z7295,(R Z3987 u12 12),(R Z3987 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4095 u78 78),(R Z7368 u116 116),(R u65 Z23 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z4978 u78 78),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z1867 u116 116),Z5515,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6378,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4469 u102 102),(R Z7596 u28 28),(R (R u7 Z317 7) u15 15)⟩,⟨Z1282,Z5216,Z1282,Z1282⟩,⟨Z2187,Z5611,Z2187,Z2187⟩,⟨Z3318,Z6788,Z3318,Z3318⟩⟩,⟨⟨Z577,(R Z4777 u12 12),Z577,Z577⟩,⟨Z1490,(R Z5316 u102 102),Z1490,Z1490⟩,⟨Z2409,(R Z5718 u102 102),Z2409,Z2409⟩,⟨Z3531,(R Z6922 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4857 u12 12) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5411,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,Z5842,Z2626,Z2626⟩,⟨Z3754,Z7086,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4231,(R Z7442 u116 116),(R u65 Z62 65)⟩,⟨Z1107,(R (R Z5002 u78 78) u102 102),Z1107,Z1107⟩,⟨Z1937,(R Z5536 u102 102),Z1937,Z1937⟩,⟨(R u121 Z3045 121),(R Z6534 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4563,(R Z7692 u28 28),(R u1 Z402 1)⟩,⟨Z1340,Z5239,Z1340,Z1340⟩,⟨(R Z2236 u108 108),Z5636,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3373,Z6824,Z3373,Z3373⟩⟩,⟨⟨(R Z620 u15 15),(R Z4798 u12 12),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1557,Z5340,Z1557,Z1557⟩,⟨(R u79 Z2446 79),(R Z5745 u102 102),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3579,Z6959,Z3579,Z3579⟩⟩,⟨⟨(R u84 Z894 84),(R Z4881 u12 12),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,Z5434,Z1758,Z1758⟩,⟨Z2680,(R Z5990 u28 28),Z2680,Z2680⟩,⟨Z3821,(R Z7186 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4307,(R Z7472 u116 116),(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5023 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z5558,Z2052,Z2052⟩,⟨(R Z3120 u108 108),Z6713,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z469,Z4665,(R Z7743 u28 28),Z469⟩,⟨Z1392,(R Z5261 u102 102),Z1392,Z1392⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5664,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3424,Z6851,Z3424,Z3424⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4816 u12 12),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u79 Z1598 79),Z5361,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2504,Z5773,Z2504,Z2504⟩,⟨Z3637,(R Z6993 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R Z938 u20 20),(R Z4931 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1805,(R Z5458 u102 102),Z1805,Z1805⟩,⟨Z2842,Z6134,Z2842,Z2842⟩,⟨Z3866,Z7233,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z267,Z4383,(R Z7522 u28 28),Z267⟩,⟨Z1235,Z5196,Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z5591,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3242,Z6753,Z3242,Z3242⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z4742 u12 12) u78 78),Z7788,(R (R Z518 u12 12) u15 15)⟩,⟨(R u84 Z1437 84),Z5286,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2332,Z5687,Z2332,Z2332⟩,⟨Z3470,Z6887,Z3470,Z3470⟩⟩,⟨⟨Z778,(R Z4836 u12 12),Z778,Z778⟩,⟨Z1657,Z5381,Z1657,Z1657⟩,⟨(R u54 Z2567 54),Z5806,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3707,Z7037,Z3707,Z3707⟩⟩,⟨⟨(R u84 Z1007 84),(R (R Z4955 u78 78) u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1828,Z5482,Z1828,Z1828⟩,⟨(R u57 Z2939 57),(R Z6254 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4007 u12 12) u102 102),Z7299,(R (R Z4007 u12 12) u102 102),(R (R Z4007 u12 12) u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4055 u78 78),Z7312,(R u1 Z7 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4960 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u44 Z1833 44),Z5492,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6306,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102),Z4419,Z7534,(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102)⟩,⟨(R u57 Z1250 57),Z5201,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2131,(R Z5598 u102 102),Z2131,Z2131⟩,⟨(R Z3261 u125 125),(R Z6762 u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4749 u12 12) u78 78),(R Z7806 u116 116),(R u79 Z525 79)⟩,⟨Z1461,Z5296,Z1461,Z1461⟩,⟨(R Z2346 u125 125),Z5696,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3498,Z6892,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z790 79),(R Z4841 u12 12),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u1 Z1672 1),Z5390,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),Z5818,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3725,(R Z7058 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z35,Z4191,Z7405,Z35⟩,⟨Z1082,(R Z4985 u78 78),Z1082,Z1082⟩,⟨Z1873,Z5523,Z1873,Z1873⟩,⟨Z3018,Z6414,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),Z4511,Z7638,(R u7 Z339 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5224 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u44 Z2196 44),Z5618,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3326,Z6797,Z3326,Z3326⟩⟩,⟨⟨Z586,(R Z4785 u12 12),Z586,Z586⟩,⟨(R Z1499 u125 125),Z5325,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2423 u15 15),(R Z5725 u102 102),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3550,(R Z6930 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R Z4863 u12 12),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,Z5421,Z1726,Z1726⟩,⟨Z2655,Z5856,Z2655,Z2655⟩,⟨Z3762,(R Z7130 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4259,(R Z7448 u28 28),(R u65 Z67 65)⟩,⟨(R Z1124 u118 118),(R (R Z5007 u78 78) u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1986 7),Z5543,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3056 121),(R (R Z6562 u28 28) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4595,(R Z7703 u116 116),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5247 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2243 44),Z5646,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3384,Z6833,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z641 79),(R Z4803 u12 12),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1566,Z5345,Z1566,Z1566⟩,⟨Z2463,Z5755,Z2463,Z2463⟩,⟨Z3596,(R Z6969 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z903 84),(R Z4888 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1763 u102 102),Z5444,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u117 Z2758 117),(R Z6022 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3833,Z7204,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z182,Z4323,Z7503,Z182⟩,⟨Z1184,(R Z5030 u78 78),Z1184,Z1184⟩,⟨Z2083,Z5567,Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z6720,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z482,Z4687,(R Z7753 u28 28),Z482⟩,⟨(R u84 Z1425 84),Z5268,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2295,Z5671,Z2295,Z2295⟩,⟨Z3441,Z6858,Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z4821 u12 12),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5366 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z5788,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z7002,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z945 84),(R Z4940 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5465,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u120 Z2856 120),Z6178,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3882,(R (R Z7255 u28 28) u116 116),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4067 u78 78),Z7323,(R u1 Z14 1)⟩,⟨Z1023,(R Z4967 u78 78),Z1023,Z1023⟩,⟨Z1837,Z5498,Z1837,Z1837⟩,⟨(R u121 Z2953 121),Z6326,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4435,(R Z7588 u28 28),(R u7 Z302 7)⟩,⟨(R u121 Z1270 121),Z5208,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5602 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3294 126),(R Z6769 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4770 u12 12),(R Z7830 u116 116),(R u79 Z532 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5302,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z5708 u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,Z6896,Z3505,Z3505⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R Z4847 u12 12),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨(R u65 Z1692 65),Z5397,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u118 118),Z5826,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3733,Z7069,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4207,Z7426,(R u1 Z39 1)⟩,⟨(R u54 Z1089 54),(R Z4992 u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5527,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u57 Z3022 57),Z6458,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4527 u102 102),(R (R Z7650 u28 28) u116 116),(R u7 Z343 7)⟩,⟨Z1326,Z5229,Z1326,Z1326⟩,⟨Z2207,Z5624,Z2207,Z2207⟩,⟨Z3351,(R Z6808 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z595 u108 108),(R Z4789 u12 12),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u126 Z1539 126),(R Z5329 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u79 Z2431 79),(R Z5732 u102 102),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3568,Z6938,Z3568,Z3568⟩⟩,⟨⟨Z881,(R Z4869 u12 12),Z881,Z881⟩,⟨Z1736,Z5425,Z1736,Z1736⟩,⟨(R Z2661 u116 116),Z5958,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3784,Z7137,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4275,Z7456,(R u65 Z71 65)⟩,⟨(R Z1128 u118 118),(R Z5013 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1993 7),Z5549,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),(R Z6594 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z440,Z4621,(R Z7733 u28 28),Z440⟩,⟨Z1375,Z5251,Z1375,Z1375⟩,⟨(R u44 Z2248 44),(R Z5655 u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3390,(R Z6840 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z654,(R Z4807 u12 12),Z654,Z654⟩,⟨Z1583,Z5351,Z1583,Z1583⟩,⟨Z2488,Z5761,Z2488,Z2488⟩,⟨Z3616,Z6973,Z3616,Z3616⟩⟩,⟨⟨Z908,(R Z4897 u12 12),Z908,Z908⟩,⟨Z1787,Z5448,Z1787,Z1787⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6102,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3854,Z7210,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4343,(R Z7510 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5037 u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2095 57),Z5575,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6732,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4735 u12 12) u78 78),Z7769,(R Z489 u78 78)⟩,⟨(R u84 Z1429 84),Z5275,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5675,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3449,Z6866,Z3449,Z3449⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z4827 u12 12) u102 102),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1639,(R Z5372 u102 102),Z1639,Z1639⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5795,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3665,Z7016,Z3665,Z3665⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z4945 u78 78),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1821,Z5472,Z1821,Z1821⟩,⟨(R u120 Z2914 120),Z6198,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R (R Z3975 u12 12) u78 78),(R Z7276 u116 116),(R (R Z3975 u12 12) u78 78),(R (R Z3975 u12 12) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4087 u78 78),(R (R Z7360 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R Z4972 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1851,Z5511,Z1851,Z1851⟩,⟨(R u121 Z2961 121),(R Z6362 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4447,(R Z7592 u28 28),(R u7 Z310 7)⟩,⟨(R u121 Z1277 121),Z5212,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u108 108),Z5608,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6785,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z573,(R Z4774 u12 12),Z573,Z573⟩,⟨Z1481,Z5313,Z1481,Z1481⟩,⟨Z2403,(R Z5712 u102 102),Z2403,Z2403⟩,⟨Z3522,Z6903,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4852 u12 12) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5403,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,Z5837,Z2619,Z2619⟩,⟨Z3741,Z7083,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4219,Z7436,(R u1 Z43 1)⟩,⟨Z1103,(R Z4997 u78 78),Z1103,Z1103⟩,⟨(R u54 Z1930 54),(R Z5533 u102 102),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z3032 57),Z6502,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4551 u102 102),Z7679,(R u1 Z392 1)⟩,⟨Z1337,(R Z5236 u102 102),Z1337,Z1337⟩,⟨Z2233,Z5631,Z2233,Z2233⟩,⟨Z3357,Z6820,Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z4793 u12 12),Z599,Z599⟩,⟨Z1553,Z5334,Z1553,Z1553⟩,⟨Z2439,(R Z5738 u102 102),Z2439,Z2439⟩,⟨Z3574,Z6950,Z3574,Z3574⟩⟩,⟨⟨(R Z887 u20 20),(R Z4875 u12 12),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1752,Z5431,Z1752,Z1752⟩,⟨Z2668,Z5974,Z2668,Z2668⟩,⟨Z3797,(R Z7150 u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4287,Z7462,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5019 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5553,Z2030,Z2030⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6646 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z460,Z4647,(R (R Z7739 u28 28) u116 116),Z460⟩,⟨Z1389,(R Z5258 u102 102),Z1389,Z1389⟩,⟨(R u44 Z2256 44),(R Z5661 u102 102),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3417,(R Z6847 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4813 u12 12),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u79 Z1591 79),Z5355,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2501 u108 108),Z5768,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3632,Z6987,Z3632,Z3632⟩⟩,⟨⟨Z917,(R (R Z4926 u78 78) u102 102),Z917,Z917⟩,⟨Z1793,(R Z5455 u102 102),Z1793,Z1793⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6122,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3861,Z7229,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z247,Z4371,Z7516,Z247⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5045 u78 78),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2115 121),Z5588,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6746 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4739 u12 12) u78 78),Z7779,Z493⟩,⟨(R u84 Z1434 84),Z5280,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2323,Z5681,Z2323,Z2323⟩,⟨Z3456,Z6884,Z3456,Z3456⟩⟩,⟨⟨Z772,(R Z4831 u12 12),Z772,Z772⟩,⟨Z1654,Z5376,Z1654,Z1654⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5801,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3691,(R Z7025 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u84 Z1001 84),(R Z4952 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1825,Z5479,Z1825,Z1825⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6226 u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨(R Z3991 u12 12),Z7296,(R Z3991 u12 12),(R Z3991 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4097 u78 78),(R Z7375 u116 116),(R u65 Z31 65)⟩,⟨Z1076,(R Z4979 u78 78),Z1076,Z1076⟩,⟨(R (R Z1868 u108 108) u116 116),Z5519,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6390,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4471 u102 102),(R Z7610 u116 116),(R u7 Z335 7)⟩,⟨Z1288,Z5220,Z1288,Z1288⟩,⟨(R Z2188 u108 108),Z5612,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3319,Z6790,Z3319,Z3319⟩⟩,⟨⟨Z578,(R Z4778 u12 12),Z578,Z578⟩,⟨(R Z1495 u125 125),Z5317,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2412,(R Z5719 u102 102),Z2412,Z2412⟩,⟨Z3545,Z6923,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4858 u12 12) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨Z2632,Z5845,Z2632,Z2632⟩,⟨Z3756,(R Z7097 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4235,(R Z7444 u28 28),(R u65 Z63 65)⟩,⟨Z1108,(R (R Z5003 u78 78) u102 102),Z1108,Z1108⟩,⟨(R u54 Z1940 54),(R Z5537 u102 102),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z3046 121),(R Z6538 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4565,(R Z7694 u28 28),(R u65 Z415 65)⟩,⟨Z1341,Z5240,Z1341,Z1341⟩,⟨(R Z2237 u108 108),Z5637,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3375,(R Z6827 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z621 u15 15),(R Z4799 u12 12),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1558,(R Z5341 u102 102),Z1558,Z1558⟩,⟨(R Z2448 u103 103),(R Z5746 u102 102),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3589,(R Z6961 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z897,(R Z4882 u12 12),Z897,Z897⟩,⟨(R Z1759 u102 102),Z5436,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2689 u20 20) u56 56),Z5994,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3823,Z7188,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4311,(R Z7481 u116 116),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),(R Z5024 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u56 56),Z5560,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6715,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z470,Z4667,(R (R Z7746 u28 28) u116 116),Z470⟩,⟨Z1393,(R Z5262 u102 102),Z1393,Z1393⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5665,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3425,Z6853,Z3425,Z3425⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4817 u12 12),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1601 u87 87),Z5362,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R Z2505 u108 108),Z5774,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3641,(R Z6995 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R Z940 u20 20),(R Z4935 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5459 u102 102),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2843,Z6138,Z2843,Z2843⟩,⟨Z3868,(R Z7236 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z268,Z4387,(R (R Z7529 u28 28) u116 116),Z268⟩,⟨(R u57 Z1239 57),(R Z5197 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z5592,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3255,Z6755,Z3255,Z3255⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4743 u12 12) u78 78),(R Z7789 u116 116),(R Z519 u15 15)⟩,⟨(R u84 Z1438 84),Z5290,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2336,Z5688,Z2336,Z2336⟩,⟨Z3471,Z6888,Z3471,Z3471⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z4837 u12 12),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1658,Z5383,Z1658,Z1658⟩,⟨(R u54 Z2572 54),Z5809,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3708,Z7038,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z1008 84),(R Z4956 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u44 Z1829 44),Z5486,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u57 Z2940 57),Z6258,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4023 u12 12),Z7300,(R Z4023 u12 12),(R Z4023 u12 12)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39538 ok39538)
