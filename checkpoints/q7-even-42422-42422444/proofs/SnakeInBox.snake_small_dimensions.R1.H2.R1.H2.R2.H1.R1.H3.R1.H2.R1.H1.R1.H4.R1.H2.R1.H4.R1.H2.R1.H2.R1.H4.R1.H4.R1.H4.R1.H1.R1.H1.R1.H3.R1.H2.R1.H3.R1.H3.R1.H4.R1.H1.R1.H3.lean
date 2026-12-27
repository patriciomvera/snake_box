import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s17285 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954857684640268332) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 828755799320117260) (lf 26941055131685) (lf 26941055131685)) (lf 8120868937) (lf 3359079)) (node (node (lf 614411) (lf 1116992771199664182) (lf 614411) (lf 614411)) (lf 9002857885867424759972) (lf 1071983720075411622) (lf 819754091852234763)) (node (node (lf 10256777044238822162438) (lf 1026938369496236104) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 96114251522628260181950494) (lf 17114800375) (lf 126452897726536)) (node (node (lf 11476983971) (lf 1103463281961631756) (lf 11476983971) (lf 11476983971)) (lf 57729259970569) (lf 3227925) (lf 1116991673835913268))) (node (node (node (lf 1204359) (lf 9150548925446248644652) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 8191102048734865047574) (lf 3288719403) (lf 3288719403)) (lf 53332690034775) (lf 3424633)) (node (node (lf 253963) (lf 963872580610621498) (lf 253963) (lf 253963)) (lf 101717107859607) (lf 15168258218) (lf 1144013269854748683)) (node (node (lf 828750302635278484) (lf 1144050653250650184) (lf 828750302635278484) (lf 828750302635278484)) (lf 175926223028272) (lf 2105589) (lf 1117009263874179083)) (node (node (lf 11611185285) (lf 7305586267904576503816) (lf 11611185285) (lf 11611185285)) (lf 7449731143) (lf 3309863) (lf 105563317403712))) (node (node (node (lf 2483200005) (lf 954862082686779444) (lf 2483200005) (lf 2483200005)) (node (lf 12819226791) (lf 765702103586127908) (lf 12819226791) (lf 12819226791)) (lf 6913024067) (lf 10201653320)) (node (node (lf 1543675923) (lf 9150620990736868098106) (lf 1543675923) (lf 1543675923)) (lf 12953526425) (lf 1958065) (lf 102263641669690)) (node (node (lf 12684845197) (lf 8486484176279750525014) (lf 12684845197) (lf 12684845197)) (lf 13624713411) (lf 1153061708850118846) (lf 125353386082400)) (node (node (lf 10847144912193109417990) (lf 909828288926007304) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14698569875) (lf 3424567) (lf 1117009266021957716))) (node (node (node (lf 581639) (lf 9371972909123995729972) (lf 581639) (lf 581639)) (node (lf 3959857203) (lf 999903577860980798) (lf 3959857203) (lf 3959857203)) (lf 125909316706469) (lf 837764092583575563)) (node (node (lf 10268876947) (lf 9371909865326282195008) (lf 10268876947) (lf 10268876947)) (lf 855786745484361882) (lf 1728691) (lf 963875882702389312)) (node (node (lf 6375858207) (lf 1035953265466703968) (lf 6375858207) (lf 6375858207)) (lf 56630687899719) (lf 3547567) (lf 1144050653854679160)) (node (node (lf 101166211170440) (lf 7231790286609372577804) (lf 101166211170440) (lf 101166211170440)) (lf 122609976533143) (lf 3162439) (lf 810742495758942252)))) (node (node (node (node (lf 155659) (lf 1026915279751938092) (lf 155659) (lf 155659)) (node (lf 3020251173) (lf 8191120057635816423436) (lf 3020251173) (lf 3020251173)) (lf 1558297154224275530) (lf 3342697)) (node (node (lf 1663115) (lf 963870382258569270) (lf 1663115) (lf 1663115)) (lf 1499191) (lf 66527500755045) (lf 954862082686615563)) (node (node (lf 118209782161559) (lf 119853210615880) (lf 118209782161559) (lf 118209782161559)) (lf 106115691372719) (lf 17114783975) (lf 136348770959432)) (node (node (lf 1351717) (lf 134700107366420) (lf 1351717) (lf 1351717)) (lf 1663171) (lf 3277079) (lf 981884784526180406))) (node (node (node (lf 1335435) (lf 9150566939844758159404) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 891795196571336726) (lf 3154468903) (lf 3154468903)) (lf 69825498701855) (lf 3219847)) (node (node (lf 647215) (lf 1144016568389795898) (lf 647215) (lf 647215)) (lf 12416639157) (lf 69826438291503) (lf 100060390408203)) (node (node (lf 1269787) (lf 9150548947436481200212) (lf 1269787) (lf 1269787)) (lf 106115691389105) (lf 2089087) (lf 117656804655190)) (node (node (lf 15369281669) (lf 7305604282303086018568) (lf 15369281669) (lf 15369281669)) (lf 6107603027) (lf 3260715) (lf 1026926278358106176))) (node (node (node (lf 11074084997) (lf 1035926877187407924) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605713) (lf 8191246172719034187814) (lf 35737416605713) (lf 35737416605713)) (lf 15369789635) (lf 117657945825366)) (node (node (lf 5570224147) (lf 963875879145504832) (lf 5570224147) (lf 5570224147)) (lf 1531963) (lf 811059) (lf 963872583899070522)) (node (node (lf 103364831690900) (lf 1117010363385905238) (lf 103364831690900) (lf 103364831690900)) (lf 14161600707) (lf 17249067257) (lf 126450683084811)) (node (node (lf 15503646887) (lf 7453376393276635529224) (lf 15503646887) (lf 15503646887)) (lf 134154714497172) (lf 3391803) (lf 1117010365533585494))) (node (node (node (lf 1630343) (lf 7896044233139708969014) (lf 1630343) (lf 1630343)) (node (lf 12148170915) (lf 999907975907491910) (lf 12148170915) (lf 12148170915)) (lf 134155788124324) (lf 94562832187403)) (node (node (lf 10268876933) (lf 9371972915721065496640) (lf 10268876933) (lf 10268876933)) (lf 12953559221) (lf 2007253) (lf 1116998269764829248)) (node (node (lf 1297089471455674384) (lf 1144050653250650208) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 98531217821735768159698950) (lf 3227913) (lf 94568201125932)) (node (node (lf 90067113590792198824411146) (lf 666609717644263436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1108007568553951382) (lf 3342663) (lf 9371756731943835041836)))) (node (node (node (node (lf 548883) (lf 7896161321232462676012) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 909828289194442764) (lf 97318390292645) (lf 97318390292645)) (lf 122610245066907) (lf 3342703)) (node (node (lf 11610988677) (lf 1116992771199860790) (lf 11610988677) (lf 11610988677)) (lf 11437260579116744491030) (lf 1621353597059760200) (lf 98962489376775)) (node (node (lf 963870385950048390) (lf 125351037239368) (lf 963870385950048390) (lf 963870385950048390)) (lf 140200551866543) (lf 16577781943) (lf 981901273039798283)) (node (node (lf 55528894275589) (lf 1103490773510832196) (lf 55528894275589) (lf 55528894275589)) (lf 1663117) (lf 3277083) (lf 864793393237590074))) (node (node (node (lf 1597603) (lf 9150620983040286703660) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 855785094605422618) (lf 7449600047) (lf 7449600047)) (lf 14967062742) (lf 3408255)) (node (node (lf 11678072966) (lf 963872581281824826) (lf 11678072966) (lf 11678072966)) (lf 136902151184567) (lf 1958119) (lf 100062001020939)) (node (node (lf 12550627475) (lf 1035944469373648980) (lf 12550627475) (lf 12550627475)) (lf 9445602264933595545776) (lf 1720444884563509310) (lf 1035945568885194763)) (node (node (lf 8412526040113556504708) (lf 7305649318299359805448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14430150867) (lf 3211569) (lf 10201333832))) (node (node (node (lf 13221601413) (lf 963869282746941492) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 891809490222497840) (lf 11879702701) (lf 11879702701)) (lf 1859779) (lf 125354526933003)) (node (node (lf 12013723795) (lf 1116998268757803072) (lf 12013723795) (lf 12013723795)) (lf 1414164371814563866) (lf 2007267) (lf 1026922976333217803)) (node (node (lf 2214846491) (lf 9371972927815693402198) (lf 2214846491) (lf 2214846491)) (lf 15369543875) (lf 17249018049) (lf 139646433230859)) (node (node (lf 11208532105) (lf 5682263784414951669772) (lf 11208532105) (lf 11208532105)) (lf 6376054855) (lf 3244351) (lf 1144034162321113178))) (node (node (node (lf 9740205138888510980100) (lf 7896071254737473241142) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12282388627) (lf 57731273252903) (lf 94564442800139)) (node (node (lf 117110136316053) (lf 981901273039798344) (lf 117110136316053) (lf 117110136316053)) (lf 1548469) (lf 8121147495) (lf 116557292929096)) (node (node (lf 2617548835) (lf 1103463281693196296) (lf 2617548835) (lf 2617548835)) (lf 1035945575395639430) (lf 3195149) (lf 94568201322540)) (node (node (lf 11745468587) (lf 6272586616372495335436) (lf 11745468587) (lf 11745468587)) (lf 6510272597) (lf 3490139) (lf 8043618180232095678508)))) (node (node (node (node (lf 1138821) (lf 9371900847131911159852) (lf 1138821) (lf 1138821)) (node (lf 846773498580123788) (lf 7453250299084138692628) (lf 846773498580123788) (lf 846773498580123788)) (lf 122060489244826) (lf 3424627)) (node (node (lf 139275) (lf 7896071256936496496698) (lf 139275) (lf 139275)) (lf 11437512784544503480342) (lf 16040681643) (lf 1026919677798285323)) (node (node (lf 101715631349909) (lf 1117018059967332424) (lf 101715631349909) (lf 101715631349909)) (lf 1144019871287689390) (lf 140754200477940) (lf 116557561462868)) (node (node (lf 15369281699) (lf 7305541231908302716936) (lf 15369281699) (lf 15369281699)) (lf 5302214727) (lf 3162407) (lf 102264782716986))) (node (node (node (lf 1409359877) (lf 837768493180338228) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 8191264180520473935898) (lf 16040468655) (lf 16040468655)) (lf 139652943790294) (lf 100065759780918)) (node (node (lf 2214731785) (lf 8412697184591615311930) (lf 2214731785) (lf 2214731785)) (lf 12953526453) (lf 17114718383) (lf 1116992771199516683)) (node (node (lf 981886983751221386) (lf 9150611997831264501844) (lf 981886983751221386) (lf 981886983751221386)) (lf 4765294659) (lf 140204310388959) (lf 1144031961552699403)) (node (node (lf 56628540203047) (lf 7305703361494888349704) (lf 56628540203047) (lf 56628540203047)) (lf 14698602707) (lf 3424565) (lf 139648178307144))) (node (node (node (lf 1105927) (lf 1026919677798645812) (lf 1105927) (lf 1105927)) (node (lf 12953460909) (lf 108864000032838) (lf 12953460909) (lf 12953460909)) (lf 6778806309) (lf 139648178380926)) (node (node (lf 7748434236364146507923) (lf 963875879816708160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855787295844221098) (lf 2023635) (lf 105562176553024)) (node (node (lf 4228112411) (lf 1144034160576036954) (lf 4228112411) (lf 4228112411)) (lf 15369543813) (lf 3252619) (lf 1117018061242564708)) (node (node (lf 12416491657) (lf 6272559594774731063308) (lf 12416491657) (lf 12416491657)) (lf 47834326425623) (lf 3408193) (lf 1035953268822163556))) (node (node (node (lf 1138699) (lf 963870381587365942) (lf 1138699) (lf 1138699)) (lf 29140480991253) (lf 108203214782563847118798886) (lf 1116987273641295883)) (node (node (lf 7822230218758660702340) (lf 1117009263874179144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 69823350956091) (lf 8523800663) (lf 117657073008712)) (node (node (lf 11208532131) (lf 134702523547656) (lf 11208532131) (lf 11208532131)) (lf 4899528713) (lf 3244303) (lf 98966247637044)) (node (node (lf 12550791339) (lf 6272613637970259607564) (lf 12550791339) (lf 12550791339)) (lf 8120967255) (lf 3490145) (lf 7896071249239915102252))))) (node (node (node (node (node (lf 155653) (lf 963864884029227052) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 7010528436916257636364) (lf 26941055131661) (lf 26941055131661)) (lf 8120967241) (lf 3424615)) (node (node (lf 1155211) (lf 1144014369366540342) (lf 1155211) (lf 1155211)) (lf 9002857885867424759956) (lf 1108012517094375590) (lf 837768490630152203)) (node (node (lf 10256777044239291965446) (lf 1035945568885194824) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 106115691405495) (lf 16712130791) (lf 126450682888203)) (node (node (lf 12013887651) (lf 1103472078591655956) (lf 12013887651) (lf 12013887651)) (lf 7047028745) (lf 3162391) (lf 837769596450062390))) (node (node (node (lf 1335431) (lf 9371909854331165917228) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 999900282413105174) (lf 3288719399) (lf 3288719399)) (lf 69825498701915) (lf 3449251)) (node (node (lf 385035) (lf 102261024423994) (lf 385035) (lf 385035)) (lf 135802102669463) (lf 827437) (lf 837769590141796363)) (node (node (lf 828746454143238280) (lf 8043744303011894837332) (lf 828746454143238280) (lf 828746454143238280)) (lf 175926223028256) (lf 2105533) (lf 1144030862645379156)) (node (node (lf 15369347237) (lf 8191029983444245594120) (lf 15369347237) (lf 15369347237)) (lf 7449862223) (lf 3326247) (lf 954868684320047168))) (node (node (node (lf 4630683653) (lf 963869282075738164) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 792723701350400036) (lf 16040452263) (lf 16040452263)) (lf 13060754226330580041762) (lf 10201137163)) (node (node (lf 1812111379) (lf 9371981919621785370682) (lf 1812111379) (lf 1812111379)) (lf 16711688377) (lf 2105521) (lf 102259413696523)) (node (node (lf 12684894357) (lf 9371927891819419615318) (lf 12684894357) (lf 12684894357)) (lf 14161584323) (lf 1153061708849987774) (lf 125351037239307)) (node (node (lf 88859811120685952352403462) (lf 101164197412872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1744981) (lf 3473719) (lf 117657945505878))) (node (node (node (lf 1122439) (lf 9150620987438333214772) (lf 1122439) (lf 1122439)) (node (lf 3959873587) (lf 891820485338775620) (lf 3959873587) (lf 3959873587)) (lf 134155788370116) (lf 864785690750451723)) (node (node (lf 117108257235091) (lf 8412697187890150195264) (lf 117108257235091) (lf 117108257235091)) (lf 12953559227) (lf 1108019663920054450) (lf 981890277923356683)) (node (node (lf 1318945) (lf 1117018059967332448) (lf 1318945) (lf 1318945)) (lf 98531217785703672605851654) (lf 3383707) (lf 1144050653250650123)) (node (node (lf 101166882275464) (lf 7305577262904345001996) (lf 101166882275464) (lf 101166882275464)) (lf 135804116066455) (lf 3227975) (lf 8043591158634331406380)))) (node (node (node (node (lf 286731) (lf 1035922479140896812) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 765688909446594572) (lf 26941055082509) (lf 26941055082509)) (lf 1558297154224275482) (lf 3244399)) (node (node (lf 9887652990688889487364) (lf 8486466144289054965814) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 30239992635415) (lf 57731273498697) (lf 963869285364187188)) (node (node (lf 819738705199775878) (lf 1026940568519524424) (lf 819738705199775878) (lf 819738705199775878)) (lf 140200686117047) (lf 17114783959) (lf 139647037456456)) (node (node (lf 55528894275619) (lf 134703329247300) (lf 55528894275619) (lf 55528894275619)) (lf 1794251) (lf 3293463) (lf 1026920780799967286))) (node (node (node (lf 1597579) (lf 1035922479141093420) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 999881587628425238) (lf 4228243499) (lf 4228243499)) (lf 69825364451415) (lf 3416479)) (node (node (lf 81605370723245044590002182) (lf 8043735281518988918842) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 101717107974297) (lf 1648378493358686254) (lf 954863185621057590)) (node (node (lf 10404224882845061103626) (lf 981901273442500692) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 106115691389089) (lf 69826438225983) (lf 117654187327499)) (node (node (lf 99517413499013) (lf 828750301493461000) (lf 99517413499013) (lf 99517413499013)) (lf 5704933443) (lf 3391789) (lf 1144019868669952064))) (node (node (node (lf 13221568645) (lf 1116991671688036404) (lf 13221568645) (lf 13221568645)) (node (lf 11215908654132681342992) (lf 891803992664358950) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15369789603) (lf 119856968712199)) (node (node (lf 10134659219) (lf 105559559307328) (lf 10134659219) (lf 10134659219)) (lf 34638576050203) (lf 679987) (lf 963872580610506763)) (node (node (lf 103364831690892) (lf 1144031961552781398) (lf 103364831690892) (lf 103364831690892)) (lf 15235342531) (lf 2105599) (lf 136348502524000)) (node (node (lf 127005875298467) (lf 8191246156226359771144) (lf 127005875298467) (lf 127005875298467)) (lf 1098995421161226388) (lf 3440955) (lf 119856968761434))) (node (node (node (lf 1122313) (lf 8412553067204515938358) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 1071965570348154950) (lf 12148170899) (lf 12148170899)) (lf 1892455) (lf 954857684640038923)) (node (node (lf 12147957909) (lf 9150620994035402981440) (lf 12147957909) (lf 12147957909)) (lf 12953559213) (lf 2007221) (lf 1116998268757737483)) (node (node (lf 10625756967207516225552) (lf 9150621013826612281444) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 117661100425350) (lf 3260681) (lf 954857689203769388)) (node (node (lf 10994466657705893576714) (lf 8781316788803793485836) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1108003719927611542) (lf 3195211) (lf 819749695013699628)))) (node (node (node (node (lf 548899) (lf 8043735273822407524396) (lf 548899) (lf 548899)) (node (lf 103915460059277) (lf 7453340366678639755276) (lf 103915460059277) (lf 103915460059277)) (lf 122610245001371) (lf 3482023)) (node (node (lf 1155205) (lf 9371972910223507357750) (lf 1155205) (lf 1155205)) (lf 11437512784544503578662) (lf 1621361843598311496) (lf 98965106982964)) (node (node (lf 101715094462613) (lf 126450683084872) (lf 101715094462613) (lf 101715094462613)) (lf 140200551833775) (lf 16577650871) (lf 116554675683335)) (node (node (lf 10773348923200854310916) (lf 134703328591940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 13624713357) (lf 3211553) (lf 102264782520378))) (node (node (node (lf 7158066364012550996100) (lf 9371981911925203976236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 909828290133966874) (lf 11879702699) (lf 11879702699)) (lf 139652943790294) (lf 3441023)) (node (node (lf 1140957193) (lf 8486466146488078221370) (lf 1140957193) (lf 1140957193)) (lf 12416639129) (lf 2089199) (lf 1026920777309929483)) (node (node (lf 14698111123) (lf 1117009263874277460) (lf 14698111123) (lf 14698111123)) (lf 9445602264933595545760) (lf 1720444884026638398) (lf 1117010364392734806)) (node (node (lf 1368103) (lf 828753600028393480) (lf 1368103) (lf 1368103)) (lf 14698586323) (lf 3244337) (lf 125354526933064))) (node (node (node (lf 11074183301) (lf 8486466143189543338036) (lf 11074183301) (lf 11074183301)) (node (lf 1450159) (lf 891817192172601406) (lf 1450159) (lf 1450159)) (lf 1859747) (lf 126454038577163)) (node (node (lf 14161207443) (lf 1144019866924679232) (lf 14161207443) (lf 14161207443)) (lf 1414162721943142426) (lf 2007251) (lf 1116994971229945914)) (node (node (lf 2214846487) (lf 9371981935014948159574) (lf 2214846487) (lf 2214846487)) (lf 125908377182403) (lf 2105537) (lf 1035953265466703883)) (node (node (lf 12416589991) (lf 5903624713299868942348) (lf 12416589991) (lf 12416589991)) (lf 6376054807) (lf 3277119) (lf 125354526933088))) (node (node (node (lf 1188989884648439812) (lf 8412580088802280210486) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 12550824099) (lf 61029808365607) (lf 94567328907308)) (node (node (lf 12147925125) (lf 116554675683400) (lf 12147925125) (lf 12147925125)) (lf 1548461) (lf 8121147479) (lf 117653516124167)) (node (node (lf 2885984291) (lf 1103464381204840456) (lf 2885984291) (lf 2885984291)) (lf 4899528773) (lf 3244301) (lf 1026915283241828396)) (node (node (lf 102815948431523) (lf 7453178237092054122508) (lf 102815948431523) (lf 102815948431523)) (lf 5839167561) (lf 3539291) (lf 9150422824656682041388)))) (node (node (node (node (lf 1204357) (lf 8043744281021662281772) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 891794097059708948) (lf 846771849111306380) (lf 846771849111306380)) (lf 122060489179290) (lf 3252619)) (node (node (lf 253969) (lf 8412580091001303466042) (lf 253969) (lf 253969)) (lf 101717107957911) (lf 15973761226) (lf 1116991672695062580)) (node (node (lf 101715094446217) (lf 1144039658134208584) (lf 101715094446217) (lf 101715094446217)) (lf 1144019871287656622) (lf 1153058410315284664) (lf 1026937269984591883)) (node (node (lf 99517413499043) (lf 7305577260705321746440) (lf 99517413499043) (lf 99517413499043)) (lf 6375989323) (lf 3211559) (lf 1026922979823222842))) (node (node (node (lf 2483101701) (lf 7896071253637961613364) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 855771897110446112) (lf 11745452199) (lf 11745452199)) (lf 6510338081) (lf 102264782405643)) (node (node (lf 3288473609) (lf 9150566947541339553850) (lf 3288473609) (lf 3288473609)) (lf 106115288703129) (lf 17114718439) (lf 1144014369970962486)) (node (node (lf 10805797005) (lf 9150621005030519259220) (lf 10805797005) (lf 10805797005)) (lf 5033746499) (lf 140204310257855) (lf 1026940568519524363)) (node (node (lf 10846928735012479320070) (lf 855785093397463048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14430134467) (lf 3473717) (lf 963886878691082324))) (node (node (node (lf 73735) (lf 1035926877187604532) (lf 73735) (lf 73735)) (node (lf 1581233) (lf 122058139566174) (lf 1581233) (lf 1581233)) (lf 7047258149) (lf 139648178307083)) (node (node (lf 1220629) (lf 8412679173491640680512) (lf 1220629) (lf 1220629)) (lf 855787295844221082) (lf 2023603) (lf 954868683179196480)) (node (node (lf 6375596059) (lf 9150612001129799385178) (lf 6375596059) (lf 6375596059)) (lf 1026937276495052932) (lf 3260675) (lf 1144039658134208523)) (node (node (lf 12416589961) (lf 6493920523659648335884) (lf 12416589961) (lf 12416589961)) (lf 52232641372183) (lf 3440961) (lf 1117018062114979940))) (node (node (node (lf 106507) (lf 100062001168438) (lf 106507) (lf 106507)) (lf 169328347856932) (lf 108203214755541699262988326) (lf 1116987274916986924)) (node (node (lf 1237015) (lf 1144030862041055304) (lf 1237015) (lf 1237015)) (lf 69823350956087) (lf 8523800631) (lf 9060483144)) (node (node (lf 11476967587) (lf 1103489669972656136) (lf 11476967587) (lf 11476967587)) (lf 57729259986953) (lf 3293455) (lf 954862087250280500)) (node (node (lf 12550758563) (lf 6272631652368769122316) (lf 12550758563) (lf 12550758563)) (lf 8120885321) (lf 3514795) (lf 8043645201829859950636))))) (node (node (node (node (node (lf 286725) (lf 981879282807144492) (lf 286725) (lf 286725)) (node (lf 3288703019) (lf 7305676342096147333132) (lf 3288703019) (lf 3288703019)) (lf 1794139) (lf 3457383)) (node (node (lf 1269899) (lf 954863183003811894) (lf 1269899) (lf 1269899)) (lf 9002857884217955877012) (lf 1108016365720617126) (lf 864790088797028363)) (node (node (lf 84023517546408279781031942) (lf 1117010363385823304) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115691405487) (lf 16712130775) (lf 126453166161992)) (node (node (lf 15235113123) (lf 1103489670777962516) (lf 15235113123) (lf 15235113123)) (lf 1663051) (lf 3211543) (lf 864791194214334518))) (node (node (node (lf 1597575) (lf 981879283209945132) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 855766399552307222) (lf 4228259887) (lf 4228259887)) (lf 69825498701911) (lf 3539321)) (node (node (lf 647179) (lf 1026922976333332538) (lf 647179) (lf 647179)) (lf 9076653869361651925142) (lf 1957999) (lf 864791188308672523)) (node (node (lf 828750302635278472) (lf 963886874932985940) (lf 828750302635278472) (lf 828750302635278472)) (lf 175926222913568) (lf 2007229) (lf 1144030862041055243)) (node (node (lf 12148056197) (lf 675614717875765256) (lf 12148056197) (lf 12148056197)) (lf 1728595) (lf 3162411) (lf 963875883574804544))) (node (node (node (lf 9463472261) (lf 98962489540660) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 891802893152731172) (lf 16040583343) (lf 16040583343)) (lf 15504023779) (lf 10201686088)) (node (node (lf 5570207763) (lf 9372062984415078187066) (lf 5570207763) (lf 5570207763)) (lf 16711622809) (lf 17181819056) (lf 954865384644313146)) (node (node (lf 12684894349) (lf 1026938369496318038) (lf 12684894349) (lf 12684894349)) (lf 15235326147) (lf 1153061708313116862) (lf 125353654517856)) (node (node (lf 12282290339) (lf 7305766411889671651336) (lf 12282290339) (lf 12282290339)) (lf 5704818709) (lf 3522871) (lf 1026938372986011734))) (node (node (node (lf 1237127) (lf 9371981916323250487348) (lf 1237127) (lf 1237127)) (node (lf 12282405043) (lf 999906876395864132) (lf 12282405043) (lf 12282405043)) (lf 134155788370084) (lf 94562832187399)) (node (node (lf 12147925139) (lf 9150566950839874437184) (lf 12147925139) (lf 12147925139)) (lf 12685107373) (lf 2040053) (lf 105559559241739)) (node (node (lf 53330676293663) (lf 1144039658134208608) (lf 53330676293663) (lf 53330676293663)) (lf 98531217821732469624815622) (lf 3178761) (lf 837764098891923500)) (node (node (lf 101166882259080) (lf 7453151215494289850380) (lf 101166882259080) (lf 101166882259080)) (lf 1108007568553951430) (lf 3260743) (lf 810742497369554988)))) (node (node (node (node (lf 548875) (lf 1116987273641525292) (lf 548875) (lf 548875)) (node (lf 3288703013) (lf 8781415867995595816972) (lf 3288703013) (lf 3288703013)) (lf 1558297154224209946) (lf 3285391)) (node (node (lf 1206973497100812292) (lf 9150548930943806783542) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 34638307581975) (lf 66527500755017) (lf 963869282075574283)) (node (node (lf 963853893275631750) (lf 1117012562409111624) (lf 963853893275631750) (lf 963853893275631750)) (lf 105015911309487) (lf 17114783927) (lf 139646433034251)) (node (node (lf 29140078338053) (lf 134703463465030) (lf 29140078338053) (lf 29140078338053)) (lf 14698504387) (lf 3195163) (lf 1035927980054724662))) (node (node (node (lf 1335443) (lf 1116987273641721900) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 7453205266386399789082) (lf 4228243495) (lf 4228243495)) (lf 69825364451407) (lf 3359103)) (node (node (lf 1433739) (lf 954865382027067450) (lf 1433739) (lf 1433739)) (lf 12953526455) (lf 1648386740299874350) (lf 963870384875814966)) (node (node (lf 10404368998033136959498) (lf 8412697198885266473044) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 106115288670369) (lf 1720444884563640414) (lf 1026938369496236043)) (node (node (lf 125905692565637) (lf 7305631303900850290696) (lf 125905692565637) (lf 125905692565637)) (lf 6107619411) (lf 3457325) (lf 116558433779784))) (node (node (node (lf 10000375941) (lf 954862083492184116) (lf 10000375941) (lf 10000375941)) (node (lf 1369121227842879504) (lf 792726999885283370) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1892579) (lf 10201653344)) (node (node (lf 10403094675) (lf 1026926274868215872) (lf 10403094675) (lf 10403094675)) (lf 1414164371814629418) (lf 1666396739890462770) (lf 981886979388424203)) (node (node (lf 103364428988556) (lf 8486529212276024311894) (lf 103364428988556) (lf 103364428988556)) (lf 1613893) (lf 17249067201) (lf 136347495694347)) (node (node (lf 8486322024707295297670) (lf 999873891047030792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 134154714382484) (lf 3506491) (lf 1026940572009267290))) (node (node (node (lf 1188959098322862084) (lf 9150422830154240180278) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12550856883) (lf 61029942616135) (lf 981879282806915079)) (node (node (lf 14295441557) (lf 9372062987713613070400) (lf 14295441557) (lf 14295441557)) (lf 1581245) (lf 2023543) (lf 1144019867529101376)) (node (node (lf 12953329817) (lf 9372063008604333998182) (lf 12953329817) (lf 12953329817)) (lf 126457193447558) (lf 3293449) (lf 963864888458526764)) (node (node (lf 10994520702000933650442) (lf 6272568601973985820684) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1108007568553853078) (lf 3391835) (lf 9150404810258172526636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857685445673004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580123812) (lf 891789699013197836) (lf 846773498580123812) (lf 846773498580123812)) (lf 120410684874907) (lf 3359091)) (node (node (lf 11610988677) (lf 9372062982216054931510) (lf 11610988677) (lf 11610988677)) (lf 11437512784544503578646) (lf 16040878283) (lf 98962489376779)) (node (node (lf 101715631349911) (lf 136347495694408) (lf 101715631349911) (lf 101715631349911)) (lf 864796144299327662) (lf 2039929) (lf 116557293027412)) (node (node (lf 11611185315) (lf 5460866824533992112136) (lf 11611185315) (lf 11611185315)) (lf 1613965) (lf 3244321) (lf 954865385785163834))) (node (node (node (lf 1089541) (lf 9372062976718496792620) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 7453340374375221149722) (lf 11879702695) (lf 11879702695)) (lf 17047478490) (lf 3506559)) (node (node (lf 2214731789) (lf 9150548933142830039098) (lf 2214731789) (lf 2214731789)) (lf 16711622839) (lf 1958063) (lf 1035927978913873974)) (node (node (lf 14698373275) (lf 1144030862041153620) (lf 14698373275) (lf 14698373275)) (lf 9445602264933595480224) (lf 141304358887647) (lf 1117010363385823243)) (node (node (lf 30239724199971) (lf 7305658325498614562824) (lf 30239724199971) (lf 30239724199971)) (lf 14295916739) (lf 3375413) (lf 126454038577224))) (node (node (node (lf 13221666949) (lf 8412697181293080428596) (lf 13221666949) (lf 13221666949)) (node (lf 12953460909) (lf 104465953521726) (lf 12953460909) (lf 12953460909)) (lf 1876069) (lf 136349643497592)) (node (node (lf 12013756563) (lf 954868680561950784) (lf 12013756563) (lf 12013756563)) (lf 105016045559963) (lf 2007219) (lf 1116994970222805003)) (node (node (lf 6375612447) (lf 9372062999808240975958) (lf 6375612447) (lf 6375612447)) (lf 15369674949) (lf 3187075) (lf 1035953267949748324)) (node (node (lf 12416508041) (lf 6051198665889813790732) (lf 12416508041) (lf 12416508041)) (lf 5839052823) (lf 3350935) (lf 126454038577248))) (node (node (node (lf 1188989885118226438) (lf 9150449851752004452406) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 12550824083) (lf 61029808136231) (lf 1026915282369413164)) (node (node (lf 14295408773) (lf 1026937269984591944) (lf 14295408773) (lf 14295408773)) (lf 1564735) (lf 8121147447) (lf 117656804573256)) (node (node (lf 2886000675) (lf 1103472077786349576) (lf 2886000675) (lf 2886000675)) (lf 40136939708425) (lf 3162383) (lf 1116987275789402156)) (node (node (lf 11611234467) (lf 693631315408535564) (lf 11611234467) (lf 11611234467)) (lf 8120885333) (lf 3277151) (lf 9371783753541599313964)))) (node (node (node (node (lf 1597573) (lf 963864884700430380) (lf 1597573) (lf 1597573)) (node (lf 846773498580074636) (lf 7453178242589612261398) (lf 846773498580074636) (lf 846773498580074636)) (lf 120410617757850) (lf 3375481)) (node (node (lf 385041) (lf 9150449853951027707962) (lf 385041) (lf 385041)) (lf 105015777091751) (lf 15973761194) (lf 1116991671687872523)) (node (node (lf 101715631349897) (lf 1117019159478976584) (lf 101715631349897) (lf 101715631349897)) (lf 1581121) (lf 1153058410315284664) (lf 1035944469373550603)) (node (node (lf 125905692565667) (lf 666607518621007880) (lf 125905692565667) (lf 125905692565667)) (lf 7449731147) (lf 3227943) (lf 1116994972370796602))) (node (node (node (lf 4630585349) (lf 8043645206227906461748) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 891800694129475616) (lf 12819226795) (lf 12819226795)) (lf 193520556818464) (lf 105563317919808)) (node (node (lf 3288604689) (lf 1116994970223116346) (lf 3288604689) (lf 3288604689)) (lf 12416622745) (lf 17114718383) (lf 1144014369366392843)) (node (node (lf 12684894363) (lf 9372062998708729348180) (lf 12684894363) (lf 12684894363)) (lf 5570617411) (lf 140203773386943) (lf 1117012562409111563)) (node (node (lf 10847144907794593103878) (lf 882806691161735176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14430134419) (lf 3359031) (lf 981901277200597076))) (node (node (node (lf 188423) (lf 1116991671688233012) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 8191246185913173721150) (lf 1466419) (lf 1466419)) (lf 57731139018789) (lf 810742494416699403)) (node (node (lf 46732801122323) (lf 8486466149786613104704) (lf 46732801122323) (lf 46732801122323)) (lf 855787295844155546) (lf 1859795) (lf 963875882433953856)) (node (node (lf 4228112407) (lf 9371972930014716657754) (lf 4228112407) (lf 4228112407)) (lf 1630279) (lf 3318163) (lf 1117019159478976523)) (node (node (lf 101166882275492) (lf 828743704692031500) (lf 101166882275492) (lf 101166882275492)) (lf 122609976631495) (lf 3522881) (lf 1144039659879252068))) (node (node (node (lf 221195) (lf 1026920777310076982) (lf 221195) (lf 221195)) (lf 169328347856916) (lf 1108016365720846534) (lf 1144008871808172043)) (node (node (lf 10256632915856606773254) (lf 981902372551442504) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 69823216705591) (lf 7986798647) (lf 125353386082376)) (node (node (lf 12013838499) (lf 1103490769484300296) (lf 12013838499) (lf 12013838499)) (lf 7047028805) (lf 3178773) (lf 963869286505037876)) (node (node (lf 6862972516324592599178) (lf 738667311682322444) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6510256201) (lf 3228003) (lf 864785692898099244))))) (node (node (node (node (node (lf 548869) (lf 94564443029548) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 7453250294686092181516) (lf 24741897609229) (lf 24741897609229)) (lf 52232909840411) (lf 3309929)) (node (node (lf 1400971) (lf 9150539923744552026166) (lf 1400971) (lf 1400971)) (lf 9002857885867424645268) (lf 9076870067985174806694) (lf 98965106786356)) (node (node (lf 118207768879251) (lf 1144031961552699464) (lf 118207768879251) (lf 118207768879251)) (lf 140200686117051) (lf 16712130743) (lf 136348502523976)) (node (node (lf 8338730055520019054755) (lf 1103490770289606676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1486230763019452426) (lf 3227927) (lf 100065759264822))) (node (node (node (lf 1204363) (lf 8486484153190006341676) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 8191246163922941165590) (lf 7449485359) (lf 7449485359)) (lf 69825498701903) (lf 3187075)) (node (node (lf 647199) (lf 1116994970222919738) (lf 647199) (lf 647199)) (lf 9076626847213796245654) (lf 69826438291535) (lf 100064618414134)) (node (node (lf 828750302635262088) (lf 8486466160781729382484) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115691421881) (lf 17181868220) (lf 981902375571374166)) (node (node (lf 15369412773) (lf 828747002958528520) (lf 15369412773) (lf 15369412773)) (lf 5839167571) (lf 3195179) (lf 981890282084319296))) (node (node (node (lf 10000343173) (lf 1026919677798449204) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 999900283486847014) (lf 1450033) (lf 1450033)) (lf 1876195) (lf 116558434197588)) (node (node (lf 1812127763) (lf 954868679756546112) (lf 1812127763) (lf 1812127763)) (lf 9150449853405433594008) (lf 974899) (lf 954865381221548043)) (node (node (lf 12684796045) (lf 1035945568885276758) (lf 12684796045) (lf 12684796045)) (lf 13624729795) (lf 1148553160883421374) (lf 126452897726560)) (node (node (lf 15503581351) (lf 7305793433487435923464) (lf 15503581351) (lf 15503581351)) (lf 134154714497220) (lf 3359035) (lf 1035945572240769110))) (node (node (node (lf 1368199) (lf 837769591081353270) (lf 1368199) (lf 1368199)) (node (lf 12550840499) (lf 909835983359918150) (lf 12550840499) (lf 12550840499)) (lf 1099004218327990436) (lf 94567060275244)) (node (node (lf 14295408787) (lf 1116998268757999680) (lf 14295408787) (lf 14295408787)) (lf 1548475) (lf 2007269) (lf 1026926274868150283)) (node (node (lf 53330676293649) (lf 1117019159478976608) (lf 53330676293649) (lf 53330676293649)) (lf 98531217821735768226848774) (lf 3211529) (lf 864785696656195628)) (node (node (lf 1400875) (lf 8191020978444014092300) (lf 1400875) (lf 1400875)) (lf 999917328870719638) (lf 3293511) (lf 9150395803058917769260)))) (node (node (node (node (lf 286739) (lf 1144008871808401452) (lf 286739) (lf 286739)) (node (lf 11068262641749675245580) (lf 792710507210866700) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1558295504352788506) (lf 3309935)) (node (node (lf 1206988890263601156) (lf 9371909859828724056118) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 65424633159703) (lf 66527500738633) (lf 981883680853491723)) (node (node (lf 963870386017198214) (lf 1144034160575987784) (lf 963870386017198214) (lf 963870386017198214)) (lf 140200551866551) (lf 16577781975) (lf 963886877550231636)) (node (node (lf 55528894341157) (lf 16443179112) (lf 55528894341157) (lf 55528894341157)) (lf 1663173) (lf 3244315) (lf 1144014371111813174))) (node (node (node (lf 1597587) (lf 1144008871808598060) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 7453250302382673575962) (lf 7449468967) (lf 7449468967)) (lf 105785658223678075989245982) (lf 3383707)) (node (node (lf 1433735) (lf 9150539925943575281722) (lf 1433735) (lf 1433735)) (lf 106115288719513) (lf 13503584176538181550126) (lf 100064618610742)) (node (node (lf 85232590957989897410068490) (lf 1026937269984690260) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 141300197695649) (lf 1720444884563640382) (lf 1035945571099918422)) (node (node (lf 125906229436549) (lf 720650714149552136) (lf 125906229436549) (lf 125906229436549)) (lf 5839151171) (lf 3178801) (lf 117657945423944))) (node (node (node (lf 11074117765) (lf 9150539922645040398388) (lf 11074117765) (lf 11074117765)) (node (lf 1369129474381430800) (lf 891806191687614506) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 15504007331) (lf 10201686112)) (node (node (lf 10403111059) (lf 1035933474257174592) (lf 10403111059) (lf 10403111059)) (lf 1414164371814629402) (lf 2023669) (lf 102263641866298)) (node (node (lf 103364831641740) (lf 9150611998930776129622) (lf 103364831641740) (lf 103364831641740)) (lf 14295802051) (lf 2105593) (lf 139647037456480)) (node (node (lf 12416508069) (lf 5534689831825006821388) (lf 12416508069) (lf 12416508069)) (lf 1761367) (lf 3522875) (lf 1035947771264024666))) (node (node (node (lf 9740205138888510980100) (lf 864791188845625398) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12282388643) (lf 61029942616103) (lf 981879282806915083)) (node (node (lf 117108257235077) (lf 963886874261880904) (lf 117108257235077) (lf 117108257235077)) (lf 12685058221) (lf 8523817079) (lf 1144019866924613643)) (node (node (lf 12886220952) (lf 1103458883646619656) (lf 12886220952) (lf 12886220952)) (lf 126458200121478) (lf 3178765) (lf 981879286968041516)) (node (node (lf 102816082665643) (lf 6125012663782550487052) (lf 102816082665643) (lf 102816082665643)) (lf 9076798001593970114710) (lf 3440987) (lf 837764093523214380)))) (node (node (node (node (lf 1106053) (lf 9150539918246993887276) (lf 1106053) (lf 1106053)) (node (lf 792728653582860428) (lf 909804097522712588) (lf 792728653582860428) (lf 792728653582860428)) (lf 122060489244874) (lf 3391859)) (node (node (lf 1417357) (lf 864793387868880954) (lf 1417357) (lf 1417357)) (lf 11437512780695877238806) (lf 16040878251) (lf 98965375418420)) (node (node (lf 101715094462601) (lf 139646433230920) (lf 101715094462601) (lf 101715094462601)) (lf 1144019871287689398) (lf 206716307161192) (lf 116554675683339)) (node (node (lf 12148056227) (lf 828739306377019400) (lf 12148056227) (lf 12148056227)) (lf 13557596300) (lf 3195173) (lf 963872585039921210))) (node (node (node (lf 872488965) (lf 819754094670823476) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 891797395594592282) (lf 12819243183) (lf 12819243183)) (lf 17047478486) (lf 3539327)) (node (node (lf 3288473613) (lf 9371909862027747311674) (lf 3288473613) (lf 3288473613)) (lf 136901614297241) (lf 17114718439) (lf 1116992772206690358)) (node (node (lf 120409073868947) (lf 8486529211176512684116) (lf 120409073868947) (lf 120409073868947)) (lf 9445602263833815416992) (lf 141304358887615) (lf 1144031962157006934)) (node (node (lf 56628540137507) (lf 7305676339897124077576) (lf 56628540137507) (lf 56628540137507)) (lf 14295916691) (lf 3391797) (lf 136349643374664))) (node (node (node (lf 13221798021) (lf 9150566944242804670516) (lf 13221798021) (lf 13221798021)) (node (lf 1450157) (lf 999907981276201030) (lf 1450157) (lf 1450157)) (lf 57731139264549) (lf 136349643374603)) (node (node (lf 14161240211) (lf 9150539929242110165056) (lf 14161240211) (lf 14161240211)) (lf 105015911211163) (lf 2023651) (lf 1144016568389681163)) (node (node (lf 2080595991) (lf 1026940568519573594) (lf 2080595991) (lf 2080595991)) (lf 14295801989) (lf 3227907) (lf 1117018059967332363)) (node (node (lf 12416589989) (lf 6124985642184786214924) (lf 12416589989) (lf 12416589989)) (lf 52232641470487) (lf 3375425) (lf 136349643374688))) (node (node (node (lf 83572078723204) (lf 954863182198407222) (lf 83572078723204) (lf 83572078723204)) (lf 1482805) (lf 108203214782563847118798918) (lf 1035922479140667403)) (node (node (lf 14295670933) (lf 1035944469373550664) (lf 14295670933) (lf 14295670933)) (lf 35738356244535) (lf 8523800679) (lf 117653516124171)) (node (node (lf 3422871587) (lf 1103478674856214536) (lf 3422871587) (lf 3422871587)) (lf 7047028807) (lf 3211535) (lf 1144008873553674284)) (node (node (lf 12550774955) (lf 8781343810401557757964) (lf 12550774955) (lf 12550774955)) (lf 6510272585) (lf 3318163) (lf 864785691287486508)))) (node (node (node (node (lf 1138823) (lf 8486466138791496826924) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 8191075027137100775446) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 3408249)) (node (node (lf 647185) (lf 954865381221662778) (lf 647185) (lf 647185)) (lf 105015777091735) (lf 15973564586) (lf 1116991672963498036)) (node (node (lf 720660063086346376) (lf 1144040757645852744) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738356162593) (lf 140754200461496) (lf 1117009264881107028)) (node (node (lf 12148121765) (lf 828744803935240200) (lf 12148121765) (lf 12148121765)) (lf 6375989319) (lf 3260711) (lf 1144016570135068730))) (node (node (node (lf 1409392645) (lf 864790090944610356) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 7453250307880231714852) (lf 16040452267) (lf 16040452267)) (lf 6913040483) (lf 10201137159)) (node (node (lf 1204243) (lf 9371972912422530613306) (lf 1204243) (lf 1204243)) (lf 16711622837) (lf 2105583) (lf 864793387331960843)) (node (node (lf 10403094669) (lf 8412697199984778100822) (lf 10403094669) (lf 10403094669)) (lf 13356277955) (lf 1153061708850118878) (lf 1144034161180262490)) (node (node (lf 10847144912192639614982) (lf 891813890416492552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14698569923) (lf 3408183) (lf 116558433878100))) (node (node (node (lf 319495) (lf 1144013269855109172) (lf 319495) (lf 319495)) (node (lf 3691421747) (lf 891817186803892286) (lf 3691421747) (lf 3691421747)) (lf 13134550210374361710628) (lf 819749693805658123)) (node (node (lf 1243039678052057092) (lf 9150548936441364922432) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 846779546229620890) (lf 1859763) (lf 963875879145439243)) (node (node (lf 6375596055) (lf 9372063002007264231514) (lf 6375596055) (lf 6375596055)) (lf 47834058006599) (lf 3449251) (lf 1117019160754192486)) (node (node (lf 96768164659336) (lf 7010429357724455305228) (lf 96768164659336) (lf 96768164659336)) (lf 118211661586583) (lf 3547567) (lf 1117019161626607718))) (node (node (node (lf 352267) (lf 1035927976699035702) (lf 352267) (lf 352267)) (lf 169328347742228) (lf 1108016365720846502) (lf 1144008872681259052)) (node (node (lf 10256777031044682629126) (lf 117654187327560) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 96111964126363120197550110) (lf 7986667575) (lf 125353654517832)) (node (node (lf 15235063971) (lf 134699302060040) (lf 15235063971) (lf 15235063971)) (lf 4899512329) (lf 3195157) (lf 98966247833652)) (node (node (lf 1417261) (lf 6272640659568023879692) (lf 1417261) (lf 1417261)) (lf 8120967253) (lf 3391845) (lf 9150449846254446313516))))))
set_option maxRecDepth 524288 in
private def p17285 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6c2314c3e106e1189e29e82450635186e110861a8b4b0cfc1ad434580fe08040b985a486870d141a184e28a6f091429b831a87db15241f64623844208040b9861b95da07aa30cc54f1509011602280768b4b08842d2461580be2b2a055c05f0155184e0408b1a8aab01842aa461182a62b6a180c05f0601183e1128ad2885f0e8c217460d91b229b2304c153164d181e03480b080e7016c039406f80b601ba0ddc05f0375023e03d808e83d701fc0f5412d80fa04b2097c07d025d0d96030836486c701841b1408b80f6022a1c3c081070d0da6030836886cf01841b341bf80be06fa0e1c05f0385070602f81c0820b017408240ff80ba03fa080c05d0201040e02e810281fb017407e408d80f602320f6c07f03d9146627285188c07188c30c45fb8c46180a2e0c6230b8116ae31585aa8887186c22145578c36155a2c0c61b0b01177e3138ae48bbb177c2ee45cf8bbe173a2fcc5fb0bf117c62fd85f08c0b184c30244cd8c5e1332300c62f0c0117562ea86108bfb175430445f78bee183a2fac5f70c0d165e30685f48ab718a42cb44cd8c2a1332221c5fd088500562ad80148aaf155c00a4b1f80be2c7a095c15102552a4e0438a928a3f139428f446589ce1192142c4eb0509073603381cc83fb021c0fe4a7b810e29ea1e4c4e907910db6034836c821f0194087411180ca0442086c065021911a6273846888cf139c23343cd89d20f321e3c4e9078d0f2e27483ca850713ac141428789d60a1a140c4eb05011476272851c86df01a41b74b298a062aca574c347151129be0338a6e9593091405845a58b4a07aa095c07d025516ee22880328217019408545ad8b76184c2d645b181762ba228cc5050a31169e2d885a680db016c036437180d20dc22e8c435086e0ee420e459d8966152c2a242ff845a017c0ac82ff0b3a2b22180c22d02b20b2c56483010b3b167430d85d09037109440d4b27818203f2592c0850161012e0258076837b017c0de412b818604aa589c05f16252c8e03f8af4964317842b2459984a602c2055c59901552c7e1148ac88bd718a42f54575810e08cc058407180b602ac2ba86270aca01c40028aca885f14ac2174ae181562b8407f4b1d80ce08d4058457b851a1682257c0ab0af617dc30784ae963702ec1cc85e2963314ac18045e386f6016c2f14ae58aea02aa565cacb0379185e315861709990bfe16582fe80eb016c03a4ad3863e093a2d0c05b15ca17dc2d081bb001e00145694ae580b615b42c58ae48b3316640e045d38c1a174a589c0c702ae01fc165828d02562c4c58bc5870b1d2c560bd82188bd317542f44ad5859602ac56a812a9627031c07e4b11884225920f4c07f03d12c3e17c8320961b18c42e4c62b0b912c2e2c385949613090418c4b078c42176a582c4ef0a2d2ab631885ed8c5617b22e3caad0b8d18863118620960715ec0554a8d84c209f22d2c5a5151a092a2b1c3210ac6171a580c4f9084a14c257fc26104f52bf612d833095f7098c17e82ce8c5b18bc3168ac095f3091c0f1429f80ca0a7c0854af384c22bca2bbc1eb015615dc2d34af78c3616722b4c61b0ad12ba602f8ae895eb01740558ae102092bce13d8aa3059d2bc631785c68ab316742ac860b09552bbe13d8abd957a145a576c5a70b620932574c03900d92afe55f851695bf02f457345718c5215c256ec6290b4d166656f859c8abb017c57445558b3216842aa855d0aca179c56e45798af202aa2f1c0ab0aea15e42aa85590aca178c56ecadd00e12bae30d85e295d305d40de4ae7815615d42aa85af04992b96036800301f916c631485b095c7022405845878c36161a570c58715bf186c2bc4add800e0d8a2c1c6270b052b6e02e803b01722b1e03680ab158e15922c8c60d0b212b46568859895b3189c2cc458d8c5216322f0c6270bc12b5e0558ad58b1a15de31485768b131624306859e95a703f4036858315a3189c2b2457f8c5215fa567c25b066d2b362ae85a095971684055855d0af504e60428138959305d40dd4139819e04e2563c6270ae92b16042813894f313bc53c45c58a9612dc2a045618ac21712551caa30b8d2b0e08482a6958313bc2984a9d953a171a55fc27d157b187c2dbc62b0b6d157e310855f0bb60c8255dc24706412ae61788526956f153c2838a9a8aa3036c13e42b18a0e13942a882b10a39146e272854f0a352ad62898ab389ca153c28c4ab182fa00ca2b1c5630bad2abe27d8530955b158c2eb83229557175c2dec62f0b792aa627282c50a392a9e27483b101da0f222dcc5b90646157c2ed4aa58c5a2a8e31785b49543097c13e46198c32133254fc5010a812a76317861c9537139428c4a998abe170414a4a978c4616e254ac4d114f92a4e11e81fc88c7139c2314a9189f60bec14943dd87c20f7406c4a8f849a1664546c6270b5d2a2e17282de86d701a41b6850f06d505fe306858882fb05f40bf84e2951301a41b54a8789ae13741f4451f8aa2147a21ec42308792a16272851e87db1394280851c87cf0fb426c83e6950701a419f836c80ef018c03b4a8185e6149a53fc4d314fb0bb42934a7b830207f22ffc62b0bfd29e628b852f0c3a29de317862c94eb0ed41db803294e7131c13d4a7184c60bdc1664a6f830208ec0e648d991b20fe41fd88ca91b3232420188d894db237c47383f711a1) (q (ReplayFast.packedGroup 6 0x299c1d1822f0c2126be20f829900d201940318143135e270e4d089ad07a610ec39449af883e0a644d1c06307a20ddc394843b135d26464df8377138515b62b6852116691d1e1bf838314c515b60348527004a15b41bc874186fe2642357c1750c291576114855c8c5b18b4582456d80d2018c4be837312f50096012801709d2139c1ad44858ada0de43498bef09261d2c3578747091a1212357cbdb0e52268c52484368d272fbc24986930e9515b65f784930e961a4c2b6806900c61abc4e3837d09091abe1c184848adb2fbc249874b0ada1a4e20087148adb2fbc249874b06aa1d04247848597de124c3a5848507f6193439480f1144e15b4349874f0a262c14357861f0b6e2a82242cbf300c601a4242899a97e70de4031899d86ee26725f8c4cd0c392fbe249840307fa0fdc38f8655154e1cca5f6c44508c92fae26e84d707d52fa62758ab88c2302043084bdb8a1e15b25e3c553178d286e1bc8a1a97b316dc13f4a1b80d212161c18a1a8903121426b8480974301a452cc38306f229625b0cb3503c52c862a58b6095b713bc2964a7d8716126a52ec55314f9295e0b88bd8949314245ed4a2b85f22b02513c50b0ad9288e00980051641186616286189443097c56d4a1f943e0fc41fe86f4943f1bec1f987288927124c059c51d016601a40328437174210d22fac64d0c820fdc324456d80d201941d883ea8a3b14145f44493944614745248a57058a268c0328069144e0de40b78a1f017201940348a2700ce288428a8075145615b423885f50925295e161851c949314741618a2307aa147452382b500d2019c52484e5015e18e41468a5d06360c542a48b4c948f0b1428e49a380d2019403189a307aa272a511c06500d20f9c28e82c50c911cbe28080b28a3b1474032806907ce019c52b8a23148e0f5428d85030e5e11c452d451d80d2019428e8549086e10d42828ba187720faa28ec51d17422fa6280843697cf070c2c4810497cb0bb40b74be385f62abc5f0c32117bf177431b475d85e61d725eec189048e077a5edc06900ce12dc2424bd9844618522aac55503792f5e0b88bd5845e06f25e9c3c701f12f4653a83ca979f14342a0441188222b1258cc407025d08c60b0823116312f360ab80c702092f2e11481c297930574082462f82ae031c3174bc785c6149a5e2c4b70a1214fa155c3b10a26138a132c2ab04c92f0e1c58396978311142314bbf806629d407383c8977b108c2044bbb85e6025c10c4bb985f60c8a59fcb3f00dd2ede044808709ae12822e2c5090b892ed6044808508351d162518744962f02240438b1697670bb45b3c4e916cd12be1ce84ae9763187c2db8afe975f020c0438218975b153c5d04ba985d6020c0438ba8975702240438b369753095410c4a99953218ca5bcc4eb16f12e9e211840a974b020c042814a9747020c042814c9743141428e4b9f8c0618ca0c1c183030a138a5cec39d067611d41b44b9b89ee14ba108c233042205ec0fe4049809201da5ccc4a3106118b6316861c8533019414c4b9787722da25cacae10162021416f429980d20f9a148c291098e0a625c9c05301f102ce2a48a9a806f02cc01b808c95c3021c11e80b08b4f0354562424b80ba2b820f4c2210496169c0f44b8f874211b41b1426584ca0bc41414b8d85ae08f418a4acb952e176a3aec097029d147e161851e857703c415d82828e630ee420c471d878e13742314677847a0c6a329c6530eba153c33b4703868e0db233bc6770e062b2c398871d078e13645c64acb8ca62b2c3ae4b8d8ca62a6c3ae4753812e087233bc753171a19da3a9c703171e0d543a94b9183462d525c6c2f317191d4e2518752971f1c743988b8d8ca61d745c5c4e51713153c2934b8783122d523a4ca9b09ae1192398c5230ca61d7454d850507e61cc2329c6530e921c741e483b10e060fec3984b8587660f223a4c3ff0e912e0e1d983ca97030be416842a58a260a925bfc55304b613125bec25f05f60a525bdc3b107912de6174852696ef107c560446786aa119a329c6530e912dd62e58a9715192dce289810905492dc60fb8a8a96df111c24d4b6d85ea0b6a329c65307fe1c725b5c38b082d194e076865296d304d420c440d88461032567c553159d2d9e2a9852696cb03d41e54b63889611240194b6189ce149a5afc4b901612d76583832296b703dc1424b5981da0f225abc1f709392d56223846496a707dc16c4b5184c20b4a5a7c255066114ee29d82da969b0b9c2934b4b8752103a2a3c50b0a8d2bae02f85e715d62b342bc800b03792d26040839d0bbd2c865908362968f00f405d838100dd2d16226849a96432c840374b4382ba0a3407e4b41828a149a2ddc4530b752b5622984a086970d2c1a484e2845701fc1158ad495bb0bc414041ed95ba07b259fcad103792cf61d883c6967708e40584b39888e118a59bc4b3093d2cc618c831b05ce2cc259ac4c30a4d2cce2a68540966309b416f4b2f846e02c2596c5d50b452cae0658110964f01945644b1b844611bc255436f87c20dba58bc44709412c2e2c481c095db09841664ae595fe2a8c1664adb84f616dc2ec8320802b03fc0bf801495a70e0c03a4acb89ca149a547c43b07a605a458580fe950b088c2378a6d951e06f246cc0ff0b0615f2317c0ff162e04b2256c5f7095918ae250844708a6) (ReplayFast.packedGroup 6 0x2352420c4f110c91216242884b10ba0ff44274485918e12142018840918f2114200884c8f83100c4634647910a100443d46418fae1edc1fe87c08adb008c320401f810a007c54f43f587ea15b4323892887eb2afc1fa8948957f249449983fb11e50fd61fa840111fd252648a83f3129124a649483f711f12aee201877895470fe4421477d8ef20fdc3be4a9f85b60b7404382748f5f0fe420187ae951f05bc5d24a7b8f620fec3e1427584e609d401945438a9a0c1c2a144458a220724222847e8aa30e94265855094d72f842974a67888a0db2531c4e7169915462a883ca94b308344d949b78a9226da528c35508c5266e211899a949f10ac211894894972a9c480471d86aa1c72523c26d055529162158944947b137c16c4a3787f62512514c44b03321192513c3b3078d288e28784e28277144409d4a1b958204a45b6455f8abe145a50ac31b05b1272e17d8a20864b091c19249c980ae0d6a4e3c25717751806300861c938b097c27e84cc93870bd455d49c19366083419049bf831211924dec505156526e61738b8a864b058c19249b78a0214fa4d3c4f1134d26d60c789b384be09ea4d8c4d30a4d26a612f89a8935f0e8c57349ad84ae08524d5c2470429269612b89a49353062413d49a78912145a4d2c1a30429268e01186fa9343142c271499f8fa6267620187b29337109449f499986ae2d924cbc5490add26461aa83c692fb008c38346d980461b62491c12916a12366265840e8e8f058c0a5474184ae0872394c4fb05f614ba38ac0db02520532378caa315d91a4e17c8b05153a2bb22efc5df0c651a2e552852e8d0f140c23e464d88461094491464787f2100c4774621877a138a307c4230c5918265508acb064917d62118be28bd72d445518afe8bbf188458245b185f22bca2c9c0230d0d16361fe83ff123115f61ff83f1011515ce0d184648ae3008c378456f8a02150a2b6c3fd07fe0fc4482456787fa0fc43d74555961a14ba242c3fd07fe212a241c155151d08ae0ac822a885f056c58c42ab89d20aaa20ac0bd0c1d0ba60b0842e85770ba415d441185f62aba196c54d065909960758264880f152c5e243e78a922a7a1e2c23b14f50e5602781b0870f0ccc368434388ea0a2a19dc13508350cce03e807f16a10cbe11f80b0865b0c2c5e743278a162cca16ac4df09050a3e19c83648517288c2aa41b582ea2f2a0bcc0d7082105162c481028277138c1a1844f006504ae19f8a888233035c20a8ac4816f104c21a40b5819e0a7a059c4510712126a047c179039902360fb821480b305b4176854d0665010e021871507f21c3a021c3ff07ea1ca201fc43f09122fc428b40398c9a01a403283f107fe192432a80b307cd009623a8bd48047008c012837900ca018c1bb89a4806f152c29f40258232008c1ea802501b600dc01c872908060b14399403980d201941f38b7b083e1a4a01bc06900ca19241f3841f0c9a124c2018654804b018c011828b0232018c0328ba1133e019c4d98979004601641ca8997071e27041cc833b004a26ac01c8585006e055c4d3813d16c100e62f58386806f2e84031811900ca267c01180c107aa03fa012c03f00f603040a9808d016a15cc2b785870aae177c0da80fc8047010c0348a590072010c0348023051e0464021808f00d2019c0958383149616c42b38571006d008e0128b3505e601a419680af00ce01940118b35027a2f9417382b303fa0c541c18a4b1452293c51b8b1314bd009603480250e8100e6021806900720e0c51e4039816e010c08c80b9007201a403685670ae20234095c383142902de021808f80d20e543a3404380d2018c08c89bf0bea010a046c0b50119022e14c87328087010c0348063078a271c20083fd00ca268406080db015e008c1ca8999007e04ac04589a9029a055c17382f301fe07f42c289b70ae2023404780b7090904ae03180691332036c4d6814f016a04aa045c06300d225f409e8527065e022c20f8299143d022e0b78a470e95010e031806900ca036c193808b1332010c4d4813b05a9010e06d832700c601a403289a10182055c07f85850afe1634045899901b6037c0968043138e0e4c4e484071396051416ac11f0c8e2dec324414580c601a44be81450a4e152c21a408b80c601a403289a10182022c4d4815711b20b52045c03f00c601a403289a10182019c4da8021158a037c2be85810b0615cc5a180ff138a026c16b808b0ada26da193c06900ca2e1438783e7083e124c38a84030e3d0b5601f80de8257018c03480651342054c0608067136a02bc02c81690b2a164c2c3858d0c122d0c14489c5064e0c5416482d5025626a22fac06300d201942fa89a08c2313741e545f587a60fdc1fd84930e9516861d883ca8adb080c242c2071372075c4d8437380d2019c287848285170de41b989bc823304641bc811900d2019c145838314950a2e08c806900ca0a2c1c18a28851715b408c806905160a3e1c18a508517088c08c80bb090a057c2fa841f05321684147828b07060f4c32482c5057a1ccc55f868a8beb2e8408cc06900c626443088485083e0a642fa8119134601a40328063138518460348063133515b603480630ada18444cdc99d1335184650d856d890a15b403489af14b2075c0a184c106f201a43a3838f070601a4033806514d629145258a29147a))) (q (q (ReplayFast.packedGroup 6 0x5b41768aac8d77015c0d846b7973e14c2356c77107fe1daa355c44d08fd0ef61de83ea866b0bac12c855306691a6e02b8bf88cb32a9c21b465589f62a64557418583fa061424d4649888e127231ec4b3098918e65f785d88afb12cc24e456f8a9a1066176808b89d2149a021c0bb00dd00e62268b56802f268c0328063002e00e409180430caa2d74249404380ca018c09183f90c9100e65da89a3008600e421284188073005c39984930d922e1438782c50071010e32c8043058a1d82021c11f0e6d005e021801701da1962021c0170e46268a00bc9a30086005c21284930add005e0108017008603e44d1808b0e1e15f41ff851b0d7515f64d18437092615f2021c04301da1922021c0430d92047c24980ed0ca9047e1fc89a28087047c02189a307f21066249897c8087124c1d980430e65047e4d1802316a5022e4d184d90116124c2808505023e2d645ae411f8116141428084930d92136428e841902522da44d185070d5a10ec59885150dba1c8c3628afb0b9217645f8408b9346022c1ff8b3109b2010c31c850b023d18e636d8aa70c79010e4d183f900862d64324411f9346022c1ff85130532107c08f86390d36164a31cc6ab154e18e234dc06700c61ba208fcbe1154e1962045cb3109b613644d1806500c61b7434d8c1702c610ec32a8c130dda047c3b0808b0e66036c21a851316661adc369841118332a945464c1796621b7426d84d918261d84376808b0e66107c21a851316661adc3698411182b2f7c5f84c1389b2142c39986ed8caa2d642b7453b89b6136409a8b6905ce14ea374cbe317ba2bca36ec9a30dd2124c28085050dda109436e4c11870a126a5f7c5c90e4d2ed64d183f900461bd2393c261059d1b264d186c9084a108c3934b5d8cb210943244b538dea10943854b31899e297235dc761084a1cca356c6ad084a1aea533c26109991f0e2a58bce8e97098c17b82928e3f154c12c84c48ae30b945a9456f879e010c38f83f10e9514fe04b8396811b0b9404644498a921122257c081095d121e0a980c08893140429f82450add0ae60238076855312dc2e2428196ba145a0d7c7c317e1069e2118aae820f12741e2848681cb041c17881a70502119415c82bd0552137426f84d7089206bc14280e501ee299c5d38a8f0ae22fba083cb91020d24a60418089072d191e24287c112562bcc32346218e9e1882443c085011217445da486589b2136c06c435986b224a2083c107088e118c232838f17b519de2738a5c820f111c231835106b20d542738bc7020e15b400f844705ce28a42738275006604c41fa86210ced041e2738bc7088e118c1ac835108ca06241aa8a2907ea007c083806710ca0acc443401f85ce021404380ad1662007a083c2750066038409883bd020d0d4e224835308c51e0e17c8782943f144c08483ea90cb164c36c80230e161a9c4d182fb15e6097c21d85b88c8f191c4324571943e15c25facbf511d9041e08380d8910f09b444343bb8a260eea345c2f90d162bfa37dc57100460ffc37d4c0f86c22552606c20106410fbe1b6843507dd302e258849c981308045764c07878a2ff2602c085010e0b7a5fcc08917f1300e29184c498030be41674bff85e20394099814c97fb12042878ae897f708cc11c849c97f30d04019489f913e228c20088ac913f0ffc44f40c1818203fa3cac3ff0f29191e323840310ed16e62dc827a97ef03ac0914b7d89f62df25fac8c505ee22525f8c2f906452f6e2238b6f094205ec5f8487790ee21ec1ff88808c9b2f6c3264bf385f2219a53dc8bd084a22d23d7c7af14f5227e201889e91af235c17c88ae8c43144c310428188ca137c1404bf1894212d40fe4bef88ca137c224844b050a2f96072803284d7201c1ff880084d309a413580328e9f09bc3a74817901a20b41fe881690eb0ee420b474f84e200ca39fc7ad07fe1ec2326c89d05fa21d22b3c64d0acd1b3e17c8531161a0b42364c74f0e7e108439b46c58d8a1b3c1f886c88e471c8c1f8873697c31c8c3b083ff0e9d2b0e28983bd04e2138a49ec41f0bbd24ae49e889192562242443c5131585155617c855505a121a617c82fb10d1219643288868f831f0446888d707fa239a3e0c7c108020ffc465493d924224f41fe8968925710041ff8916924b0be4166479f85ee1e7a2b3c925085624aa2a2c5670a892f6e17d82f910d914ce17c82cd161a14ca5eac8e50846239a5e5c5c10c651bc657f82f90de12ec65d88b049083145c5828840978b07dc4d2c2f31349177e2ef8ada860b0c14058450f8a1e11fa5d3c10b07d52e9609a841c97430cfc1b84b6d97be14ba5b2c4a310512d861fc87c496a310ac2054a1b8752102e30f861d0bda29dc50d840a96870ab457ec55315f92cce17381350ced2c660cb81a500652b3e12f84fb0c052ab61608ace9293108c4a48aad155d12de2a584b7165e131227fc4fb09fe252a589c093029d146e162851a9037108c40d4af388222a944d947c3959609f23ddc04d01f115163dd87ac87e70fcc3d843278a9a0c9c218854487770eec27143f387e61f0a3ddc3f70f7506be07981af05092afe028814c8cef0b7c33b82da953f13dc48145438a16150a02cc2c100b125261d48ba6925306a423448c787fe10043d84891926a100c47d486591220ff4440484f84be13d414947c18f82) (ReplayFast.packedGroup 6 0x275c05d82cb00be05cc0c989e30c52279c0e989e5085e0e6c56b4193853a01c44f5824313ae08fc4ec8175024e064c58181bc83270a7403889eb0486275c06789d1048a277c11f89d9059605d4093822482e70a7403889eb0486275c11f89d9048a277c06789d108d60bfa038c29d00e2276c119823513b2275c0b9859b032611ac2ae419382e6166c14e807113b608d44eb823313b205d4449829d00e2276c11a89d7019e274411b89df0466276416580d105c21294017837107ba151c4f389e90a5611bc4614173819e274414e807113b608dc4ef823313b20b2c11a89d702ea049c0f6407180e2275c0b9899500b6033c4e8829d0482277c11d89d9017602fc0e38193045505ce06789d1053a01c44eb824113be08ec4ec82cb13be00744e9831f017605cc0e889d480e302ec0ac80cf13a201f403889e7074608bc4ca85e50176295c19c422f82b208bc1c189e8845f08bc4f44071805e01c41d089e307c22a22038c159017601c44f44159853a033c4e881270042009c04d80a702a205644e989df1592007412089eb132a275c19789e306cf0de41a1432f821e27a217fc12702ea0b2c2ae822583da166a0e9c371092a0f8a0c9c0d1019e0e8c1d0839d13ce278c4f283dd0bf9049e10f819313d600b409381d3096207320e9c12702de276c11281d28327064c093429d8042009c0584193844e064a093c021024e275a147c5a315b217a42b28363000e01ca0a2c28d028a07020dacacd0369093e1ea89ce845f08bc00040bb817a02ec4e9801d1329076e113824e83a70a744ef41c387b60d9a0c9c9db02df074c4ee410f80d216440588ae1043e090411b89d913ae276c0ba81c3037a168c2ea8b1a803b0074024c1d513b9007624889e90b22018c00e832f13b100764eb89e9003a278c2388491161627841be859100c602c412289df11d201242ae89cf0b4617a414783cf021e03e414489d102de0c7417f4049851a2c7c2d185e907aa0a3a00ec9d709222b444ec817513d22c2c474804900ee275422e801d006a0db4235855d0b36156c4ee819303b61d62248c491161723a4025449193d2275c4f589e106fa07644ea845d0921040e585810295a3018c38741c38b2211bc56489ea801f057402e828d15a215e457a8af7001e070a568c00900162f9a2c4c21f046a08dc4eb89df02ea0a340e185891799189e568806e8bcf0ca431345e588de27a219cc1d913a90046008801301fe16240de42a3973a0ce44f2838f13c10a862f285e702fe2b3407f800f0379045e08b829b822a2772093c2230452276c2ba89d8822f042403282891302045c4ca812705420a8c14d89d7165a278c1a5c34b15112cb604f80a906f20e641d089e513d60224058823f13b205d42ac81ba960711c44f448e9823a2772463c9db03b6277214ec29d13b91abe03f86ae917f2b242fbc59113d1156656c856500e901c6237822300e2002c2ac81bc80e3088c02f8b030bee12aa000c46f000201c20ecc1d913b90006000800b167d15ee2bd89ce91372cb40de4893804a278a08bc11713b90ce623a833907420da239fc50d0a960c3c5cf46418c821cfc46384030f7d21ce44988e905ee22fa3d5c7ab10e60bf444d47ab85f60be4435479f8f061e7c3d5478f811e07923c1c7830f1d19363268bf48d5b1ab43ba43e387c6138a3c2c0bd0c4501c61178070805300a410d46ab89621aaa3c1c7830f09238612b8189011914762a7851d1535221e21a8887016122de17d8bf2911f22dc44782f711c12fee5fd8a989817075c5aa4a9f89f22a7a2c8cb170b21288e1d88a228eab03dc3aa4591810e1ccc2c8475585e22e8a382c0eb174516462c887050dfe12343aa4c0586aa24a2014c019005230125bcc55316f11c162c8848f09121c12376c6ed0821301612b81b08a47148c5474bef84ae13125dbc4db09be11f20d7c261035d18461368c048b232c5c308412d8b2204b2308cbb70c210b5626d82d4976f2edc55947598402276a22ec9d508ba2782308c759010e1ccc308875e97c3021c04282e305b91846245870888970d543088466833b112c0ce846696db0be45b68bf097af091424e417782e205dc13d41bf82e206fa55ec4f5157a26ca5dcc4010ef12ed60fb8218973f12cc2a04b698a4213125a9c4f505012cce27584e509d212142738817031e24e649c858d12c5287e2008a1e966324442c688f495cb12d40584aad89a22a2e04380890941287e201892e93e327c450f8a8b0a422ab40584adb89721312556c253153312d42624a1f81b6287a545c4cf09a6019403483ea943f14945d149f189ca13a41fa49af889a12724d5c2f714e20c840f389aa926f13a4540464f84c22b92310c54d05d60c2c5a741f383e62a2a154c64f13460aa2284c62100650cee1c5833a88ff142425d847e8ed70ec450f476188462b6a39bc2fd04c60b32399c44d181509362d9824c8e4712c45a2470f810e0cba0e0c22d03810d0e1d083428ac729c417b85628ddb2f7c5dc46e9830607f236ec18315250b3e13182ce83d301fc03e89f082e705cc10081e8868b276c4ea834513b103e6067810c808f011c07c46db92c224dc1ff896a8bfb0d1c1b8449188de2f5c2d185fd09211b4e00680130c291b2611089ae852f017402f82968aaf0bac12a8214875f161c2ab83af018110761c5841c8d8b)) (q (ReplayFast.packedGroup 6 0x4400989d7044600744ca80bb000a01ac4ef8ae113b2001c01089eb1506278401e806d0aca27a456c846f0ab9008600189e300d2001c008801313ae088c05d801d132a001403589df15c226ba003c0110026275c11180bb003a2654002806b13be000c4f18069117d001600189e300d200744ca80110026275c0108981000a042c086828907be0f844f383a3073627ac4f289e90bee0d1c5718383047e276458f8ad90aca010c5a3803513c21d3c09d8a82800b029c00189e3003a265400880bb0042045c08883e113ce0e8c4f589e90bee0e0c593807313be16544ee8115005d000e0108007014e000c00283cf021a045c08840078026275c5818011044600744ca80bb06f20a2a002c00300ca001c1cc800513c9001e008801313ae088c05d80be800b00744ca8ae306f2004400989d7044600744ca80bb068627ac4f4823f08e227642ae85a315b217a42b28365000e010a001c35d0022004c4eb8223003a265405d89cf000a11ac01d89eb13d216441bd8025073e279c1ea800313be14f4564843717d60dca001c28d0382167c56c817f0aca2f240018042807700744ca80110026275c11180bb06cd0016008801313ae088c00e89950176016c01d89eb08ea0e8432980050c2900ee008801313ae088c00e8995017627a4238837b0c26279424c89d90ab21572009c0130476276400880bb01a5004e03380d113d100464ed89e902b200442c8846f08e227ac4f182390c0d004600e8995009201940338069139e00444eb89e306f601c403a86b5051a277c4ee81d713aa05c401d806f0aca178456c8013037a27ac05485e70386279a03ac049003a265403489e306f6019c4eb806500220a2403a89d503ae2772038c01d132a012403489e306f6019c4eb806500220b5403882890a220a9c0eb89d500eb06fc01d862680e32774024807100d2019c24080af0bce0ca4203831a80e300744ca806713ae019400889df045a01aa024c591003a265402489d70aea02c44ec80710aba2b642b28075003a0e0c4ca40498b222c72012c37b0515007646381d913d200944f5859100c602c44ea804913d2087c05d801d13a611bc0b881bd150a2bdc10085b313b2105411e89de804b27a42c88063016202ec123801d13a608fc12289df063e07641a2401395b217840128013171d01ce05d856900e901ae4e7815d0af500462c8806b00e2181c4f189cf07aa273c2c8806b00e2181c4f1837b013e026c04e80b100ce275c238801105420d8a038c9950176276c04f8239046a08cc4f589d713b211bc2ae807113c60dec1474071932a02ec4ed823513ae08e44f5846f046627642ae859f0b2e174c11b89df0172274c039829b0042043408583cf07c20a244f3852b04620ba418082c9080a01c2039c9cf0176276c11a89d7046e277c146823913d611bc11989d90aba2b642b2859f02fe026c0a280fd079e000c039838102562782068c591016101c656289d0805f274c21d831f02d500864c0802f13c600844e880d501ae01c41d0839f073227ac4f389e5092a138c29c80b6817f2c0c0684071853a040406c89d7005e278c03889cf024e02fc09789eb08ea003c4ef823d13b215742d185e9054502fe08080d913ae00bc4f18071139e02fc04d80bb13b6040c11c8233020a27ac4ec858b08ea06d2097c10101b2275c03889cf024e02fc122823f13be27640ae828d1645036603889cf005e278c1ea829d046a276c05d8071139e09044ef815d0476276403f80d8820300bc4f18071049d036609380bf0495034657586d306d10086068810113d600840138b3a81a3276c14e80bb020227ac06c89d700e204a443289cf02ae00bc4f18127017e091411f89df13b20a3416580d102de04bc1cf840513ce12f41de8438820303644eb8071139e055c01789e3024e11d41d0829d02e6276c05d8101051a06ec4ef4173853a00bc4f180d913ae11d403889cf046627641ea8588800b00145634101805e278c1d08071139e055c093807d01b2275c23a80aa81b3009c06c80bb163a276a06cc17300e2273c0ab807d005e278c09380d913d627740ea89e9132a11b42f140d980fa01c44e78157024e03640b9802f13c602fc0168243039a0a240804173805e278c0108027074227ac12180b082df00bc4f18071139e01f40ab80bf024e04061ea8af481b301c4017812901b2090c14e40d990ca2edc23e84dd01b100be0b7802f13ae071c14e402f832626540b7846b02020a2403889cf051a00bc4ef89dd0136054c0ab89d313a20cac5c689d90aba2b642b28172805f009c03889cf02020a344ef812702de11ac0178607037708dc11e89db13b202ec357402f805e26540c9c10100e2273c0c989df051a012602489d6832705bc010802701622b8412289ae805f00bc04f8172805f00bc05f80a700e2273c2b2858301fe0f3c544410380e2273c0108027020505be017836c82072cbc4ef8b1d051a275a080c071139e049c0178a8906da0f3c2358101132a007414e89d302a6071c08189d6820305bc4ed80bb005e2a24080817f0ad605ce56989e882df00bc1b68021004e2cec2ba89ae820301c44e780bf079e04020acc16f13ad034e4ee81cf0c462752068c58f15ee05d414681ba80e3049c05f802f1302033c06880d313a201f414e815900e227ac11c8245047e090c4ed89df13b2) (ReplayFast.packedGroup 6 0x128c401419b859e0f22034c2ef079601a41db83b50356066c019436d958a05321b4c9b31542062406d832486cf2a8c42243258eba0c94032436585e626b21b1c91307f2240a1aec35d12310c9e2748ab886330c1c5f0854d064e14ec18c8540864f0c1c5f08319064d0d76488834587f2240200bc01717a1081e00b820681c7005c07141b5802e06d2029c01700a5071e00b81c682ff005c0bf4343802e2b22054c01701510ce600b85988173005c05c432f802e2b92196c01715c50cae00b869a8653005c5b1431f802e221a18dc0170e1d0c6600b8b5e860b005c5fc4301802e0c1217fc017177d09a600b826884eb005c13a42e9802e15d2170c01715c10b5e00b8b9485ab005c59740b1802e02c2019c01700650b3e00b8a748597067c5ab42bb956e21e2038c4b3071601c453e818509ae0ae611e815c80c7005c04b806285570c840f382471775088e3978222854f10fc13082f709fa271430185b50bae172c4d9832106461e1416642a5956e21f2151c6c50c810a8644f88a6853b128c3f0429b89462032118c2311149088e11188f50532128c40042238532088c251858d12210a6600b82f304ae2ebc5dd81f10161041e226810680570724015428f812e0532129c253039d0a362598b7e8517005c25981cf1756126c59784d702b90a1612b81ce84a7005c5978bce8407005c223838b094207ec1298359040508e6172823884a7005c5b5838b110e2b940fc849e849f005c20e838b05ae2b2424f424583ee28f4009424189c6067e00b85ba824b04ac24d4123869e0f1a08fc01701e62f92033c017012e01941288063964a053200bc01704b6018c00b82c10ad9018e033806303c501a6034828481e3020403e8a1c80d313841e5402f833e00ba00bc0170ad9008e17b8c0d14e1008612b8064802f005c15980170046008416287068043005c07880230d4e097c36c84f500ce018c03481df031226cc2da8a770b7a073c38582fb0822008420f82990de901a600b80230d4e302c01186fd00d2128c333825709ea1b6428b861f0b922af40c48023011a1b0417b8a710abe1e145a9406980461b64034806700c612243808a4909021c2c25280490312063c0ef82570ccd03c615e859280cb0bcc3a94017802e25f4011806900ca15b4078876b023e1bd2078c0170df625f2032c06500c603c4092856c81e315b40b180230d4e005c4be806500c6048c37d80db0db2019c03180f10b262be4304401787da2eb44d1849316ba005c032806317ed005e5d683ed002d08fe53e84dd16d508ee02a8abe847307dc5b882dd09aa137c13685270a6e2d5a11bc0f1057613841e442338936128411f86e88463128c3f7422f84c6098441b422d8a9e1d22115c2f3042908962a984c48447075c40b421f80f602044f9421b85ca0b62103c3bb0a11080e1e083bf006507ae0ba822903d507b622981f5093907a61728bb483b72a1c28741d9948a25920ebc40107fe201a0eac07f044215e20e9c7af0f6d074603f807b1409073e2a5863c839707dc32441c789c20ed41db8b19005d070e4c884dd08cd068609481a0830f114c0c340d781ae0c8a0e0c1e705a106fe17b85c702e5042608482b30549038e1d88b7b0ed6038c19f83c6837722dc45441b58e9e00cc22982aa83270be40c941a18c720c8a0cac2450631064e1918b07160905fe0ca81a1006505ce17b82ce81a30bdc13180d1082105c660c8a2a82df06242d8416b8f5621ca0b4c2fd160103be17e8aae81c7038c077803282c313a45114145828a17120aec54b173d056615686208057113423f401f8056007a0abc07b03d100fe278803e828b292425b401f8032007a09dc8fd121e1094484412f8f1e078a095c4130861014e0298ab0824f046c15c41178b820a4a08ac2f3171504460e58186821f13e417c8b0f17be14c2086c2eb0aa62d3a085c54507e61efa082c07f0aed040e1f580cb174d0406282851a81fb06cc54840d983f6061a06bcaab05250356181826d16e5010e17a804281a70ee45b540d18caa18c42e4862f180102fe17c8b008177248448b83f9120d02e62dd84a0815f054c0b440ab8a9e2fba054c54d06622cec2a040a789660cb204fc2f705fa234a04ec053009e053204dc4b30a16152c2a0407590d221c2039c4a10726086a018c03103fa08fc059407187162cda037c2d702f101b60fb82e5043501ae0d0874080b7152c1298ada809326cc5528728807312c401c404383ce0b32001c003141e27f41008a0a807b0ec44c8403b841e16b413d4035875a2d42017c2f116b500965c3827a80430a541e98aae803b128c417401383ee1282008c34f0795003e173808a800f068c5f640058f061e7c17d82fd0f21000e0018a4d040e290a001c20b04062902000c0050006278c03480110026275c111801d132a02ec02d800113d21644058823f13b201fc00385790d5e15a42358b4715062782003c0010006278c03489e90b2202c41228006800327a400089e5010227ac00189e3000a004400989d7044600744ca80bb00b611bc08789df000e12bc5a480ab05f616bc0ed400793be05740b089cf13ce0dbc1f085c5086d000600189e30e0611ac009800313c600444f5800713be00144eb8223003a265405d8ae9079e003c4e783e113ce05844f483830001001e00189e3065e001600189e300d2)))) (q (q (q (ReplayFast.packedGroup 6 0x52405943bb826a0eea0a4c13101c2052218dc2ed16ce0fcc12a8bbb06361c7a059c0b3093a07ec01940e981d22c4a23fc38b174911f60cb849c86770e2c19d81350ba111c65e18ac4866f1e543cc42c185da0b0419b42b9857215f21f6c55305d60fb2217c34d08bd0256036842f012a09d21cfc729073e1042236c1f71429117620f823e87db149c268832f14f9093e3b083ed177909161c58013048a1374127445794fa2dac252893c84e712c438f40d984e60362227c26d085d10e654e89a6885f15c44e1808c885716fc2db845b13650ed60db861a84072c5c10140d988a60362031c2f300c50446227811086df11441b74123876a048a135c05d04d510565d180b0880f154c00743f38a2a0bc21f6c4a518210f8e0e280d887bf14340ae43dd85da0abc19bc16d066d0436156810c86170c2c1fc8403120d0c2e1858916822309bc088430b87f6252a054c30b0a1a02a21dec3bd154e2aec3bf43bf896619221dec3bd08062a8a1dec85107f621120fac4ad0b1501ce0fa807287770e2c20e841b09ba14d453e43b989662cdc24d84d705710ebe25f80b2857f303c49042b985720afa1d3c04b03bd0afe18a815c857b0cbc24e4031833e00c401940b980660e3405c41db8672073a079c1db01e60af415f86408743129c573439f883e129411f439d95d22d12178c4a304d103ce17880f287372cf40e940f396f20e6c1ce80f287370e6c059439d8e0a2a3a1cdc4bf17d10e26228803180620dba03ac075111d045e27d852f022e18ca03ac07505fa21a444c42359662287c49c41e583ca08d40f043818fb60dee251877486eb1ccc22687230962301a1b8cb1112b90dbe1c484a08693128c4ad4161889a0582083c4b1020d074e0e987af06910d9e24e849f0112067a1a9c05506b50a865d482a086931f5c1fb87c8835b180428b419d88960d540ce81ad002d00a6043808300520862188c40307f6251a186cbb90ef50b5e186885e8553049447d4235846a0732143c37106920f1a04fc515013d019e1798066848b0b941224283824a246a10fc07d043d00461da801084d703241d74269902e075e13581d708062052131ca6514d20dd44e6424388060aa2112c31105ad078e13182d283931f743c582fb0f5106964cd81c8832f07e4058411f95fe26cc435408f84b607940f1808f04860892079c0f3034a065c08f40f385e22b7414380f304d1047e178811f04d20a0a1a8cb2101c90d3e1a982fe868b01140ef434385e626aa0d7c4a5035d094e0aa8ade8377094c0dd4313862612e43e14329945206a4019432789ce111c561430d90720be441f41bb83760c0e28a80e485c700cc194835108c50a8638f83430219094e2a585910966094a147c3ff124d06ee14781bb0542123448842a784ae02320ddc2e3051e2d8415382a1091a0a3c1e781ba85c70a84246828f068a2a9c153c2a1091a0a3c28a8b3085430a3c15081ab12c21f641fc8aa712990a8614781ab0a2a1b6a14dc25703ee2eea147c1ab0912123c3da81ab091e1224489848f091206ac1fc890307fe2a9c47b421b83ee0bd410d422385c60c0c5a141c983b2255a0c2c185093d071e18680b0835f091c26241ab83921444355417195fe2b2c587413b81ce00ca090c0e7002d03461138ade80d312940c48048805f00bc04f8881114e24645bc884b05360964092892105fa2eec03281e70312193a017c09f122a049449088d1114e220448c802f109601a447c80d1121a0ecc5b586590f6d034617e81a7084618c43768be315e617240b3862314e101a617e84a3101a0bcc04b8121121a0e2c391891d054e0e941d380d116d500be04f8915024a248446888a712322204384813b11f203dc251880d00d20d5c1a78269005d04ee17882fd0e12128c4068be9012e04844868bff097e130c0f680b300ca06ac01941219292108c09487470dd903ae2588b7e8177128c407409f813e2ecc151809f824a027c19380eb0176048409d88cb07f2232455387a08277098c27a8125051e05c40768aa716b22e141d281af06ce04ec111862c827704ec211842b11fd06be5ac8755038d05c60e98b7b01b603dc3d8877902e210ec0d7428f922206fe1fc81bb94961eca090c0eb11460fe44508aa70f2502ee09280bb154e1ee2075c327024a027c1b782a116621f0413181bb11e60fe43d688ef037e18b432a86ed01f6058c075845b0c8d03ae0758120837f107c21d8423037e23c4094873083770ffc32083f5051e21141bd863116ee06ea1bdc5b70b9226d457f8737100e06240f38364851f098c17880eb051e195437680fb02c6048615e8120851f0ffc131841f03761724600812909460a3c40341bb84c613d42df861f0c621d2c14a89a70a5e06cc07d81bb1225034620f80d086df0494495435d812e052a193c87710f60fe43c38aa710f1088e35b845715e5076e3aa80f706dd06ee25281da813f06ec43781bb013e225a0ddc1bb05ee22dc44141258e5e088a04dc4b3013605742ce84db09ae049416d4223864e24642a58223094624dc4064327864e152c0078222864f0c9c111837b06ba128c1cc87e10fde01c41308805154e200c1c083ad007e202a1ccc54b126d0e06218840686bb0dec1118aa706b90dee2a5822306f624dc3b4437b89461eca1b9c4a30ed10dbe0e383c8864f088c2a5832685df) (ReplayFast.packedGroup 6 0x1fcc41a82f90ffd011e0228046835b0ea4127414d851604c61c78b38821b137423083ca81a30bcc04b814d06c901a627881ad08f10096012881500d2034439782e315521efa068c54f00d301a4497802517222052034c9330136015e499805711aa1c64034809f126901a60dd8069115a064c17c81fd02aa05d458286250bba0c84389802507461c5c0684069804a205438c806c80af015c11188ac80af009440a805704e624c202bc93309e206ec28b861f026217242db8025102a098457f81890aae079c16682f502190096012888500ae2354075893100d224cc18d892f088e08e2034c0570a3e235202bc057004a24cc44284a3125e111c11c893106ba1c8a02bc025110a1c64079884d0e5e24d4251892f16aa01a40d24025956e0094456873f126a009445684a3125e0c3c49981bb03fe1c6429485df0406015c2b3430f894624bc01288ad03fe129432481fb061e03921aec38f08c5009655b8933004a04c6079884c804b06ec16481ff04c2128c4978131126213c428b861f0b6e0092171c2a10a0e2214079884d126a235405584a50e520aae31886370b6e17741b4423981e621342328189157a1234479420985f629aa102c9890a4d08065c580e4829b05340f38922838304d411c412985e62c140c982f90c3e18940b185c90bba0d741908247025207045dd41fd837618b2099c1330782107202dc05b106207f4072836280b7016c14d88c083fb152c02d88c103fa298c4b541fd8a96016c4608b4d00b6230425984d116ae2e62084c26d0211068617b816f82de036c54685b50b6e2bc42ec82ab15d905be04b82f30eba05340b181a080b7016c0b7896d0732259c1cd893a80b720c41b1816f12da0b243af82e3005a016c0fe83be82df0dc41008aff0b6e05ba100c39511d60be41008aed0b9205be2ec816e84030624102824703ce08041158830840b0e5447582f9064205c42ec81890b922bb40f3820906ca20c20b7c39511d62c3c10286f1041a05ba102c39511d62c3c102816f90620bcc0b741ef85f2025c0b785d90b6e172454687150e4d05be5f88b0f02c6091c1ae8065025205ba09bc1ef043102e609b80b887370ff448e43958d8a1f7a1b8c0f310c50d8e251896a86b3006c399416b8c9a026c0b54343880a10ca195c01b08c90bbe28a83bd09090a36604855e830313ec1498bcb155d053e60a80be80870604021814f051a2322021c0431202053c464851f01c9053e0a789070966010c4808649088e053c483854b05de15cc021890106562d52177c043120219240e582bb80362d520a7c04312021be4294814f094a03940d2c54f067213120a7c52900862404072814f00920aea0a7c1a51142053c54f818905de29ac123808d041a200a177c2fb10f214a40218901035f2adc07241a5829e2a7c13082f9034a1a2c29781890c6218dc2e485dd124a2c3c0f38247040208ac40141a58086240425284470c92079c4df86f08087053c48186f70de611540928907153e0694450804305d624142a782ef031e1a2c0d7817085df200c37986f7029e240c22a8125120e2a7c0d288a100860bac4828ab7015621e425280490e52062431886370b9217741a142eb85f212240c98693094629e4316855f017a05543644043834a2284130814f08aa04944838a9f120623241778905005e122428b8bb10946187c0c48803055a17241758afd0086155a177c4a310060a8616182a0834b053c22a8125120e2a7c48186f9034a241424484a310060a9c0c48aef157a097443c81c70ae1069622a8125120e06944648ab70a9e21e417d82291006063c02481af144108a6153821180d202aa0d2c31b120a13945e3418181e6210a0a7c4b10e46053c1c78bc0829f053c2268901035600bc5ab82ee829f11341ce86868033006403b410f884a043a0a5c2110989011e0a7814b019a011a0bdc44d151612c43918733062606045fe409d845206944a8401b86b205ec079836303fa084425a805b180603940d886bb072a006c238809c86c707e404380b086b3153c4dc832b82f607f41088a98836305ec07981b083b72eac0ed42d585aa0572127c61f0c3a17b453b824e845306941b840a9855a02a20bac1bb14f104160ba822902090c9e27285491501015e51484e7088e015c19340a981520392171ca2906b20b8a193ca2916aa0c9c5ed832b16710c3e286815d077e0c3c54940a985da02a2103c4f309e2251a02bc26d08c6119402b820686630a0c211890a861318dc58041318a221ccc1e286aa81230bb41988309016101b61368b7103ee0af42288131033e05fc048806c847703d411d83ca830f09bc0e2817d0306061a17fc99905fd0c4e09182ff06ae03d41e6431184da15c215fc26d061e15c215cc2bf12d9089613683e2820f1c8c574810683c30c441b140e181c2105204fc3130161026e14c80f30636145422a809b013e007c1f9800f097e0894163839b071e0d5c025872303c108965ac84dd08f9027e2408455013e100c1f983fb154e123a04dc54b05720b9c5a6809b09aa089215cc31b05720ee41c783c707e50ae626c84dd0571120622a8491013d0796173848083c303cc24981e103ca29bc56a407388a601ca0f8c1f11775124e0d8817b0c55124620184a30ee10eee1dd833a891f128c40e447f87fe20921ddc2e7077626c423f448181d2)) (q (ReplayFast.packedGroup 6 0x60c39a804f0d7217bc1d48acf087e03943ab418380e6147c09f83f10e4105f6040807d0116147c39e813f0e422d2c2f985cf066602120b5c08100fa022c039851f0e7a04fc3908b4b0be6173c20f842108461cd43b1854301e61b54199869c827f147c09f808b00e6147c32b82370d3a1cf403e8081081a17cc2e78333080e1b5209fc56f0ec5040e5ba83328117147c04540f7826a0bb403c8bc709aa064a045c6770eae128c06a8678810b03cc34e407787761b52039c51f0e99006e00d864880a713a432040438086212a009cb7b07620f1c1798aa7010a08ec03b80f701ce014c1cc806b09d20d440ce8937026e0bcc014819f00260c5c04581a502d60dac039408b868206ba009c19f002606fa029cb3d154e2dec03583b10a0a040c19f80e70a3e0bcc042823b09d224dc29181a500a6060c1b2408584ae2dec073813f01ea0bcc0e582190116021401981f7071a2b12045cb7b05e603d407380850116067c0d7407382fa01ca009c3410025072e58a821c837f00cc13a81f2833b154c49b406b876203cc0ce826f04e22dec03581bf01120c1401983470ed62f4a0dfc19d05e613a429384df035f12fc24d406b96f60134179806a833b06745bd41a5951e00ca0cec51301ce095c17983b109d22ebc07a824083270c0416d405186b6014410e417181e6214a0b5c02f02d6093a0adc023080628dc01141518a9e2a020a5caff06b905261ae811f0a9e2a6c282879707ee031a09bc0f3058d047e08f879b09460a643b2412f8376145a08fc79d0e3a0cda07eca9705c5031e063802301fa074c01e864081fb031c01180fd05622ce4223854f17f603ac12d82c3009604ba07ec0c700461cbc3dc86450f4203cc55b828b0f0e03f425281a4818f0dcc06387a1023e0c6c3db411f818e0a843d040c781e60dcc063811f0f6e115409287b903fe04dc3c982e5171504de14586430c7e098417c817115fe1bc42d885b90b6a079c1108151017a29dc39987b507422e6a063c11f0f6e0c7422a81250f7218fc0c480f30516063c0c58769054e02ac55b8793000a12943c3826109f62db40638a6b017a186c299411f826e047c1668455024a1ee458286250bba06242518769054e1e4c0c98b0f0f0a1a4a09bc51508aa06ec244802f0f6a00e41b9411f88aa04943dc864501e60a2c2518bb1157a1da43c9806d0f0d03f627d825f00921ca410481890c66091c23485c101fa0e9a06acba907d9033e17381488173114c1124071877601c2046cc050339013e15780d48087008c0d78023110603942a784e716aa2e4428f818900360d64437864910fe129427b8b4d0d16219a011c023119a1b143d94023809e23d401188a50506010c43e826d0776023448580b9123202441738a1a8173010c152409183762c12046c023114a0eec19889108087008c452891100860eec19840438506010c4048be3041a03cc5798846809f008c45282e7171624440df89188087010c4668023114a1bfc02784df00262d5c25a832c809f0c042b840438122008c45286ff024a0c7408f8919007207dc48883f90086052c1b88b71096a094409b82bd03da023402784dd09ae114416580b9019e0fba0a5c023114a0244141887d09be099c5ab8847094a2384024411f812221f401188a5050603cc114884681232adc01188a504da246410d814a8047056c04882a5012213940118a5d1199008e04881eb05060a2416486310c6e16dc2e485dd023e29c458781890046072a0f5c283122205a44de804281230b2401786ff03d6024446641eb8506246427782c9005e06ec28b86250bba187c2e48bb103120be43498b0f051a072e0f38247045620220adc0f3108d052e14181fd1222107c1fc8331172e010a096c14b16a904161ca885d000e0c0c5c8831b10b1001e082885b0d2e001c594885d013e06ec082885b16522174181803906ba20fc094885e800f041442d84b10606001c42c809b01562172082c1cb020a06ec55b885c820b0c0c14281cb020a04b442c848b108904b6096885d0606068c116412d860612240fb812c820b217c41f835d04a60412096c9a510b1041641b87290c66170431885c914e213f418181ff04121d2c5b680bd0769031e39486310b9205cc0ad8a710c66170417d82090e962db414a80bd03d6031c08285a9085a04b2129c35d045e20fc41b885f05f613f40e583030d221a5425384a908de060417d81ff0e96035c2e081550bb62b7c58741cb88d620fc18181ff0d220da442f84f7072a2174420861f0c3a18942e48a770b7a177412988370e52104425284a703960d745f88b0f14e21d2c0aa80bd0209072e18181cb01362162129c46b072a0da442e88410c4a177430e8a7710be13dc41f830303fe1a4434a82d702ea2b041408321094e12a412942d786060bd418882d6872b18643bf437185ca11b21b4c72f10ba0c0c34b8b9110b2027c04d43038606217430c828a86070c0c3f284a310b20aee15d83be86071f9418184a310b10ab625d84448123154c048413785ca094409b4091855a096c0484363831201921aec36306ba227c45e43638c321e621aec79906ba186445e435d91460fec3cc8aa711610c3e2728a8085c726a45aa42cd81e60a2e3bf877d0ef20a2c4de87808517100c3bf427381e6212a127ca5306f226ea11cc4f714d5052e0a586488407) (ReplayFast.packedGroup 6 0x3cc05b81f7013606ec04b8a0a8273062403c8245027203de07980f6827301e4122838b0b9216dc2ff800d04ee09ec07c809b099214fc0dd842e8117020403e85ed1696045439d811901e6022a08cc00d00de09dc05b844f013504562e4800d00f2020403d838b048a03cc07c809b012e06ec50b40f78b9201bc03e807f0d062e040b982d10d421a0417a83de810b2e44038c07116aa062408a808500f616ac03f8189041e091c006851501ed045603885ab001a145403d807f0cd6083c12380f7839e0392038c07101ee01c42518085810a020403e85ed169619bc2e4833307761982038c5ed0b9201bc03e808100fe1c6c5a5873b00e20eec3ad8b810da103de251866a81df003401e80eb8e1a100439240a981e61a62053c0f30d0101be00680a901d60244053806f0aa6096c160865a81d701bc33b800d00de0c6c05480230d6613d4077848d01d6194a053c0a700dd03be28b800c815301bc30f80a901de03cc2e480f70636003207bc0f701f103be077861e82071acc4d9869881df17b407740f9870e1a6205bc5ed0b9201f4040808b01f20ccc05b40f98bda17243638333011503be006831b0aa601f4040873b1696106438d40a98152003428a831901c902a630f80ef001a145403c80a881e317b42db807d0102062413d84cb081e2f6c1c586cc81df17242db807d00fe03cc077833303c61a02077c0f30d060b8c35140b796961b32045c07d0102022a046c08d0d8d022e3448b4b0d1d01be006808b170e1b9c04d84a30cc603cc5c386e7001a01e403681ab00dd022e372800d00fa01fc04586e70136128c33180f30d0a17ac35f826d0e7e07042b886ef0dc60bd421181fc8117022c006851500fa01fc2f586bf016b0b9c1a8406f8ca610e4037408581e6197203bc4a3004501be34283330d7d013e0798688803703cc350400d809e1d3400d867901e61a74006873d00ee17cc2e7806f06661b52037c04f0e9a003439e801b0cf201ec03f806f0ec6108c0fb8435012e2822037c04f00de1ae400d82bf0cf101de03e80811696103439083990ec500360278077001a013c37580f30d3a006c33c807d00fe0ccc08185eb0b92036c0c485d90649006e027808503fe013c3a6806f0d7202dc39e80b50daa01f404081ab0e7e194c3b184f7081a108c2f88635094614b43ab84a500362d5205ac07d00fe02d205bc04f00fa01fc079869d07761b5405ac5eb0312063c5aa875680df013c042804f00de0a6433c406f801a013c375807d00fe01bc36a8563041a17aa037c2e7009e128c1a88756809f0034027405989461d6a027c9b900b2013c15a807d010201ec508816b14650166027806f00fa020403d831700b202dc36b86a305f602d205bc06f009e016418b84e500fa020403d80b70d7a0bdc51a8a1302822e2205bc06f009e016418b807d010201ec17c80b5946a05ac509405980fa020435f86ef0dca1a9417e8afb0b9a173c2f88637081a2abc0b486e3083e21d436f404f80fa02d420f80f1156e013c35f86a515f62c34077404f81e62adc07880b5083e01f403f80590d06013c3404059822a02d420f80f1156e01640378317016e01f407c86a305f628c4162863a81f301f403f86cf0bd613dc27d8189031e194c5f686b280b301f403f80590cc103c603780b5016e2adc36b86ef062e1af417b865b00fa0b1451840b580fe04f405a813900f605ac50440b5827a02d43998652816b04e40b58139027a03c407c850500de01ec03f813f14060c5c0b68119140202d41f4413f82f204fc0ae417985f60bf435f415d8d4a0be4351413f80f601fc0ae40f980de01ec03f816b01f204fc501815d02f104fe03d807f02ba0c5a07cc6d70dde01ec03f8a0d032a280c17b815d0d7903c6235813d027201bc2fe80f901e204fc39c816b07a2074209fc07d00fe109427b86cb0aaa1b7a07cc13d027201bc23585fd02d601ec03f81d108ea27fc07c8b09140503e603d807f027e05e41ed816d01f227b20bcc52b0dde1b5c17b86bc82d705045c5413d8932153c17484c4827304e424c8139022a0f1403e807b1652194c1c889ef13ee11bc4fa412b963611bc44d40f180fa01fc372875106ba155427b8b290ca501be078806f025604e61c881568257126417083e680df03c4280811509ca04ac24c89b707ce01bc36e412b81e2060c2a4852909ca0294051807b00fe05ac209812b02f204e456285a7079e26844f680cd0a4e1254000813d141a27e40fa848682d701ec03f899708920c540aec2b5140103c62a4811509ca05ac0be815d022a01f4040807f145e08f40c2808100fa01fc517811502ba2a4c016854902d6139404c80090a7a28e45a08a2d1466120c07882c5053d0576280815c83071524272817d8282149a0b5c50109ca020403d807f140e087c0b5899707ce05e424b823282d701ec040807f140e087c0b58b8c82db01ec03f82b7140105ae15a8a10827f1b7c39c82f90d95022e079868480e7173c18440598cbe013e27d86ce801b147c32b817d0daa00341838058801b147c042808100fa022c039851f0e7a04fc3908b4b0be218d43b1816b0cae05f436a81830e6a013c35c84fb0a5a069c17a85ef07522b3c0b68193066a0034005867909460694221860a834b029405184aa8327022c28f807d01021cf409f872116961d8c32b817d0daa))) (q (q (ReplayFast.packedGroup 6 0x1464e48050810b153c58b8749035228a41a789bd0c32042a040c54b05aa131203fc60d00d61f0203ec14b020901ee1cc82ba8017002c4a6807b0346002c5aa894c8017002c03e805b007a187c2db80f310a601ec12b8065012e062457f81e9116501f655b800b8016254c04d805b064e01ea005c947111603cc429807d00162374155807a80fb002c46e82fb073e069c4a0407b903e01f43e3881f0c3201ec02d407d89462532005c51f128e01fc03e800b129901fe147805a80fb016c0b884a3103e026c0ac825512a601f411188b280fb026c0dd84a3103e0d8c5d8407b8a2a07fc0164079829a0392039ca61087628ea038c7c10c321e8a037c7f9057e2262012c403004900f609784f109e600f40378bab00e20514147820680e300f4037873f0a9604bc27884ed03c224dc083406f837600f4582830a807b01bc038803d00e201ac0dd8b05003a100c05d8022803b00744b2407183762c14448406f829a01bc038802508020492038c14d03762c141ff8403055101be0a6806f08060492037c06b029a04bc278801500de05144b0406f894605ec41540158e8a19ca000c001002901a600082ea80b30004135404f8002092a026c00115cd00ee0398aec80731cbc006402b89461fea00dc1db0019005e40984a31259003648787d1001a257c080894307ee2562006c40312b1002e2b780e48013002c072800b001212cc2a5812c80171f6c14c837a80130b9c00587db001207dc1bd400b96420802004c9c70701001e06d80d080030034000861f000e04bc278865300120ab4004800d0002187c003812f09e6024407787388013002c00680010c3e001c048800900b1002e006800b0ce2100c334400b801a000430f8007025e13c4329802b00150026004812480170034000861f000e04bc27980910e7201ac0754009801a001c000861f0806100409784f10ca613cc28a824300ae2a9c3954007800e003435884030d51001e000863100de005c17d87290822129400480070035002600085bf0016002405280a1014612ac305858715ee06f414883d301fd006e00680010c3e13d428b85bf134e11bc42780a8802f0034000861f09ea145c01c8653134e123400b81db0eb5005e00b8bc5003600ec0ed867c8037076c00d403b96aa062403d807f04be00ec12381cf0e1900e6226801700f200e439981450cfa128c195875a802f0034037804d002e000430f86d70bb2013c19082f50a9612cc2e2812d0ca6269c368404f848e073a00bc06f00fe005c2b18247009e073c00d404f80fe01bc00b8a710b962a5c00685630002187c27a85bf0e96026400580a3009e269c4da8a6c809f01fc037801714e2172c07e8563048e073c3ad401781e61a0403f807d0bd606245aa8016809b0134027806f001a00043188a2b0bb22fc421d86b0809f01f403f806f001a13bc2aa80010c3e16fc00580a501461d2c2b1812b16090136000863100de1a8c39484a5001a026c368800782622dba000c0f3000e062402682a70002001c0c485c9001a2d5404d80f88003001c0c48071009a00042e4800d012204bc279804f06661b5c1cc86c6809f1a24035868c800f013c034804d0b6e2f140034069809a00042db800d057e02440978a730d41013e000800d009e17242db806f00fa01a2027c04f025d01c61e1804d16aa045415380b6809b0134038406980d205cc19980a680d31a0c4d986a2809f17242db807d00fe131c169827b0d0501360268001001a013c3a183f90e5a2a9c328404f801a269c0bd8652809b0034019c515005b0aec0724007801a026c081400181e6001c01680010cba003428a84a3016a1a62003c001009e01bc18e800d01e6001c00983f90d1900b607b80018b9209dc1998001005a198425180f901e22d52016c00104ee013c2e4802d031200cc0e180f88067013c00085c90666003404d806b0d960fec361402d8b920ccc0068277078617b42db85ff00fa020413f827b1366036c26484cb0d4602340dd80f908be0d34513840f0d990006045800d04ee013c2db807b00fe00040c489b3005a0d5c1aa84930362005c1c981bb141500b602785b70002062413f80db002209ec265807901160f2c5c183b7065200b2000c04f011616dc000835708d21544019838b005b17b403e8081005900ce2db83570aa217b403e8081072e01345c1802d810a128c207866e8003013c091804f012a00b403c800103f6066a016c079000207ec09d400184be132403c8001016601a40ab80cd00662d540168016816701e403e808100fe28bc25080cd033d01a603c839308d2005c016813a802f02cc006400184be13240068079089600040348393002e00b4059c09b0d6501a6040807f147e09e450c400180f601fc4fd8279000100b600681bb00f200b406c8453022202cc0d98653094a01a204ac04f0c3a29dc2db807904fa036c225809509ba0edc16780b303f6129405c806f001a026c35987290afa1d6a04ac04f0b6e09f406d83c8811701bc31285dd0b6e01e40fb836f012a01bc0c4827f04f6036c12e857105ea0c8c0b1875c810b01f4040840f0e75013e2e4807900e2021402786c7048a022c5c8871a809f0ccc027408b810a01c431285dd0e22013c2f685b700fa020408c818911b209ea042c0710c4a17742f6800d00fa020403d807f1696021404581390e76) (ReplayFast.packedGroup 6 0xd404f801d007e00341c58723106603cc21f84f10266128c01e861d0a2a1fa453383a500d200c44cc8268807f1ddc13287e904c206ac419803f074a0ea41d680691032038c411401d8a260fe44114015802a027c00e4017806a007c00b840306b9005e07982ef003e128c04d803d002e16dc1308aff008e100c3fe401788aa187c01e8016806b128c01a87710776003404d82e70c2209b40dd84a3006a1cfc3bb860f05ea024201ac09500de020417385150136128c02b81bb007a09b440c833b001a00d430780771021025617380ed1746013404d408b88ba0032037c401003d00be0048963046a2a9c4a7801187ee007a003c0070a9e004446d84a300a61fe2008c085000f001c00880e511b5004604a861f0b9216dc079883b0946022c3fc4007812a187c2e485b701e620ec46f87a50dc200ac00888db09461fe4003806e80230204076801116aa0434017409591be00f4015408b800e0a6c44c400795fe2a340c4800680f701ec072401980320d2a034c019030d014e00c8a80807300645a6403780322cd2019c0190a4d00ae00b8b910066005e04d8025002e267a00dc4b3006d005e553815a801b003430c80170f4e147c00640178036005c00680f3010a215200dc019001a054400b84a301e61f8a00bc0170c32003200bc00d007200ac00b87cd0f12111c528801a8057006400684a302a21dba00dc2fb0f961ef400d85d90c620c8c21d841080370bec2db85c913662a8400d818901ba00ac1908247041a1dbc1798215135607dc0a4402b82ce176c2eb85c114ee2df4241841080372a8406e89b30082062432582fb09f6097c37680d707e20c8c21481770bb617045be800107562b3c22c84410f9a2fb43e74017956e003600d852901ca005c4ab8529001a039400b83f9127e0ffc4968aa71339005e00b809b0019005e0158053001a14a4072801700d2128c1ff895680ef0bd4084406988fe0032015c053001a01dc01582e70c2209b4251882501220bd40fe881b154e1dba015c07700a60144015800d00ee05ec02984ef011619b43f8882700d21f8c132876e8117128c03bc52901ca003401e80770c3e16dc02888e301e622e442a8aff04c2011a03bc2e70c2201dc52383b108a6114417f40778a5203944ab800d07f224fa029c053172201b617980f3012d014e029829b001a0d741ff88aa80a701b4079805280db003401e861f00ab16dc57f8a8d0312036c0334053801a06ec02881291079012600c8bc6801b0034294804901ca256a028c01914b9012600c8a5d00a222ec00688e505f2128c414816f00910146006852901ca256c14d8b64809b0b9c13681c700d901260798856801b0a640068829029a0d22023c6250bba187c2e48bf1161e1e144924043817a0132016c0bd004705540264019812a00b401185250a42007c00c811b13e208141bb837d130e010c4c24019808e00b4011811d00320cba023c0230a4a13a42758046804b009400f402d931e007c0168377131900b600f80430091008e26784e909ca0fd42698051003e008c1bc8053005a0faa029c9f109d2139432083f507c2261c089898c8047008c03b89728047007c07d802300a625ea011c4e7099e139427484d307ea27c41f5802312e1014626784e509d2134c02883e507e9014600f808b005b00b4021c04309ce1494274833f06a62724028805513e2260a04ac04316d1022e26784e509d2134c03b83e907e901de03b804312ee149427284e909d627c44b880cb0f762e4c4b7821d12ea082c356407792f2044c4f8897080ab007c27480251665014e1be897e805b0e0c016404986fa262a021caad067100b61bf8992804701542d2401f80ee008c594801e8047012443f8043119e00b4011809501e62124251880b0092247c00f821100a501de55b801e80a7007c55b80ab04ae2e2c029821714de12640ee8397058a0e9a029c0ab096a2adc12b854f04260e4425084d708a62aa40e683448093007c2a7830f003e021401180950176008c0458053003e01dc332854f156e14743f58049094a131411f8247100e17d4402404985f6097c27b843f1736012431886330c6e06440c5845b0b6e185c2e085fb0bba11dc55080c516fa0c8c19e83d902a60002045c0f30539014e00f851f0fee01dc016c085003f01e4016808b005a01e403b8125003e014c04c829b03761f044958129113d02660eb802c80a700b401e81bb0aa62a5453f82ed0a4e026412c83dd00a502664078801100e115c0d68804803f2ecc01681250046007c0bd80f301320bcc04bc029012d028e12881f0812f025c17984e906262cd40e540a181da105204cc0f30046049401686650fc2203c40582310fee13bc034401f863609b400f81c701230b9c036c19705b100be2338355035206640908328805b00bc016806d101a1cfc072807680db00bc016870900d900be139802f00871b14063402f910201e4092892111a202640168091121a245421188e115e500b60168079005d00b603c802d101a049449082f3114e03cc42581ef11a2154c12c83dd018d00b603b802d051203cc0ff8455008500b60ff802d005d02460488099901a01e403b40438576010a048c091012b0534092409181aa23441dd88a7124203cc425808d85e607ba045c09b0045020604584b317560202012c4010049022e280850b07e9)) (q (ReplayFast.packedGroup 6 0x97c27b804308e606dc0208b7d008a2a5c30189b3154206340238be307ae057c06480c1000216141d5857f01bd011e01e8043008a2a5c52c404589ee12a4253803d08e601045be82fb04be176c3198323064210440aa8249041a09ec2da84cd07ae0324027404185f60102021c2fb04be2a44020c5bf0b8216dc2ed89c080770c8c01d8320807b129401e403f8dda00ec5f1403d8012006c0018772806b129401a403b82a6010a016c5610b8218dc2ed8531064600b4190401d887e097c17d84f7003a0a4c0c081550b86170430285db08f60c840308042806b00240108007003603cc001828b0f8a1db40c784c5048e272a00fc01f0792136401a401f8286007a01cc1b9044e045a011c43f0072062c0c880bd0076063c12f84fb0046017c03082970b86181422d847a804702f401180388077055412f84fb0746109c39486310c6616dc30b85c115422df402c8595015d00e621f82fb04be13ec57984110302195435b86ed0316063c0c886310372054c05e85b715420164126403780a201d2001c0ab000500160288004806b2acc00140339536000a018c505000500be2818002800f0144003402b80a20c5a014c0510f51009e0288766804b2ca400140218a9e000a00fcb8b0005006e30c80028033004c5d08286802f26f4001400d956e000e001800983b60172001c1db001a005c0068013001200641c48a890006076c1a1803103a62d6426c8107006629a200cc00d00260bcc05180a103a5000e0ed80190012012c001801b003e01fc0ed80090096000c00d801f001a004c04681ab00f9007e02a863100320034009807b007205bc01b8b0100a5006e004801b0356003400980630132016a00dc1db0012006402b800d002600d4001804b004e047c076808315e6062403340038006128c00c80090096076c006801301020114014801b007e011c030800d0786053c08780bf0076059405e86310b6e172457f8a8d0e4e010406180df003e16040ea4017802610dc04a801680332ecc00640178042005a006c0f3003200ac0128087001a00bc0468070805f00340798019005600940438097011a014a015c025010e00340ed803d005603cc0178036807b076c4958049007a06ac02d4049801a009404382c900ee0be404b8052807b13dc0798019004a021c006803d0a620154318403d811a01ba012c07905e2000a006c0790006128c012800d0051009614d8025012e0d7201cc00703420192017c1a10031007612f84fb01ad004e009802f137a0074019859107620584091899904ea0dd200ec9bd005e0074553800903b62ecc09b807b062e2952017c9bd00f1007655b8079156a2dec001800901ce03d40358389011606d2006c1db01ca00260178049053600f40ed8039008e00fc0068423008a0b9c026801d082218d42fc843d02c6002407480cf033e12fc034404d853600f4026400d8126076c0368089015a0c7c006406d81620b9c0fc82df05ba137c5eb400d81260032025c0f30031005600a838f0e45005600a8355006500562a78519010a076c036828901e61864025808f002a1f143ee81c905161ea43e9825f084a06045798be303662f7200ac015001600443ea406d956e01b2047c2c3011d01b630c80850f16005455b86190f1900ce02d8015000500c60368031084200ca00fc35f003d02661b0801e812f0ff400f400d8836003204ac38b0019024e09a800c80bb0214072400180ba0002034ca8b03c9006603c8003094600640518069016101be029841f00de1094069800681230f54512408b894600f2043c19d054500be2518003800600ba041c00314f5002600180088103000c101405b8006016a03ec003057101ee001864c80ef000c46b406f80062f52036c003149d01a6001869e80cb000c4464063800622d202bc0031139014e00188e6808f000c416404580061ffa01fc003106900f6001867a806f000c476403580062312019c00312a900c600189688057000c44a402980061fca013c00310d9009600188ae803b000c3f6401b8006208200cc0030fcd0056245801e800700ac00185130029000e012800307620056014801502b5000e012802900da0094015801906ae03cc01480690d760c4c014802b037600540438027010619d41b384c1000500660128b3d003a006401283c7076600c41cb838500661364218801a806700941e383b3001a0e940148015005600f430f85ed013a1022018c025028e0f3200cc02512520f1c015801901260b3c0e2803703be07741598044803300941e3803312521364270801907660edc014802b0376007c00a854b08660274026826314b6049c1b640218766003200ec189004200340148015004a24a4015803d0c3e16dc079803105ce09b400e8105013e09fc2a8896501b6102c2d081d8803b00c40128929005600f430f85b7003a09fc06d83cc803b00ac136802901e6005439f809110c20bd400e4031805600f430f85b7003e03cc201807c8053009428a807a8043289c0124015802a026c01e861f005200840c48bd901b6028c031402180420052014c01505e603cc22a80a3005201b401880e1061900c612b806500a60ebc0bf401d807a187453b81bb02ea2b0430784a5011500560288014802f105c00640158946026c01a8017003a005404f87f4803b2eac33f401588aa026c2518017002a) (ReplayFast.packedGroup 3 0x1b0002005c085400180020084007400183b6003400f8021006613641e380010056004c21b801500e6004401b40018002006c0024001801200940098003001603cc003835d1112252c082822f128a13fc000823916da1a2c01c8022800700ac01080130066136401783c70792006400a8a5f16560242000c00101e6006c14540018006007402f8029000210fc12f84a7095213dc17d802d16fa03ec01f803b083e176430b83a507ae00d401883e8803b00a4000825f094e12a40018a9108560072001c029094a000c00d80268053128c000c0090002006c0144001807a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17285 : (runProg 6 (evenMask 217) (s17285,get4 s17285 0) p17285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h64 h78 h79 h84 h102 h104 h108 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17285 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5248 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1077,(R Z6972 u28 28),Z1077,Z1077⟩,(R u44 Z2256 44),Z3784⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5452 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1336,(R Z2662 u116 116),Z4255⟩,⟨⟨(R Z517 u12 12),(R Z5674 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,Z1579,(R u121 Z3045 121),(R Z4494 u100 100)⟩,⟨⟨(R u65 Z849 65),Z6030,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1834,Z3415,(R Z4797 u12 12)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5283,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),Z7224,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2402,Z3860⟩,⟨⟨(R u7 Z308 7),(R Z5523 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1375,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4311⟩,⟨⟨(R Z595 u108 108),(R Z5707 u100 100),(R Z595 u108 108),(R Z595 u108 108)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 Z3200 126),Z4583⟩,⟨⟨(R u84 Z902 84),Z6757,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u7 Z1996 7),Z3505,(R (R Z4826 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5353 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),(R Z7510 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2521 57),(R (R Z4002 u12 12) u100 100)⟩,⟨⟨(R u1 Z389 1),Z5579,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1437 84),(R u120 (R u104 Z2914 104) 120),(R Z4374 u100 100)⟩,⟨⟨(R u78 Z686 78),Z5791,(R u78 Z686 78),(R u78 Z686 78)⟩,(R u65 Z1692 65),(R Z3259 u125 125),(R Z4650 u112 112)⟩,⟨⟨(R Z942 u20 20),(R Z6842 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u121 Z2128 121),Z3575,(R Z4866 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5407,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1242 57),(R Z7794 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2596,Z4199⟩,⟨⟨(R u78 Z467 78),Z5624,(R u78 Z467 78),(R u78 Z467 78)⟩,(R Z1499 u125 125),(R u121 Z2963 121),Z4436⟩,⟨⟨(R u7 Z725 7),(R Z5838 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1773,Z3339,Z4730⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6893,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2233,Z3642,(R Z5196 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5252 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u54 Z1083 54),Z6979,(R u54 Z1083 54),(R u54 Z1083 54)⟩,(R (R Z2316 u46 46) u61 61),Z3800⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5474 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1341,Z2668,Z4275⟩,⟨⟨Z529,(R (R Z5680 u100 100) u112 112),Z529,Z529⟩,Z1584,(R u121 Z3055 121),(R Z4508 u100 100)⟩,⟨⟨Z864,(R Z6162 u116 116),Z864,Z864⟩,(R u117 (R u102 Z1903 102) 117),Z3427,(R Z4805 u12 12)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5290,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R Z7276 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2411,Z3868⟩,⟨⟨(R u7 Z316 7),(R Z5531 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1422 84),Z2843,(R Z4323 u100 100)⟩,⟨⟨Z599,Z5759,Z599,Z599⟩,Z1637,Z3211,(R Z4594 u112 112)⟩,⟨⟨(R u84 Z906 84),Z6772,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u57 Z2089 57),Z3522,(R Z4832 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5358 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1196,Z7615,Z1196,Z1196⟩,(R u121 Z2541 121),(R Z4014 u12 12)⟩,⟨⟨(R u1 Z402 1),(R Z5589 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1447,(R u57 Z2946 57),Z4386⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5800 u112 112),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,(R u65 Z1700 65),(R u126 Z3291 126),(R Z4655 u112 112)⟩,⟨⟨(R u84 Z952 84),Z6863,(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R Z2185 u108 108) u110 110),Z3591,(R Z4874 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5422,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1270 121),(R Z7830 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2612 u116 116) u118 118),(R Z4207 u100 100)⟩,⟨⟨(R u78 Z477 78),Z5642,(R u78 Z477 78),(R u78 Z477 78)⟩,(R u126 Z1539 126),(R u126 (R u121 Z2997 121) 126),Z4462⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5852 u112 112),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,Z1791,Z3353,(R (R Z4772 u12 12) u100 100)⟩,⟨⟨Z1044,(R Z6899 u116 116),Z1044,Z1044⟩,(R Z2238 u108 108),Z3651,Z5207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5268,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,(R Z6995 u28 28),Z1103,Z1103⟩,Z2334,Z3825⟩,⟨⟨(R u78 Z290 78),(R Z5492 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z1362 u28 28),(R (R Z2689 u20 20) u56 56),(R Z4285 u112 112)⟩,⟨⟨(R Z545 u79 79),(R (R Z5687 u100 100) u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,Z1594,(R u121 Z3059 121),Z4559⟩,⟨⟨Z884,Z6602,Z884,Z884⟩,(R u104 (R u102 Z1954 102) 104),Z3446,(R Z4813 u12 12)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5305,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R Z7353 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R Z2449 u79 79) u103 103) u112 112),Z3882⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R Z5552 u112 112),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103)⟩,Z1427,(R u120 (R u117 Z2852 117) 120),(R Z4343 u112 112)⟩,⟨⟨(R u78 Z631 78),(R Z5769 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,Z1654,(R (R Z3234 u61 61) u64 64),Z4603⟩,⟨⟨Z915,Z6799,Z915,Z915⟩,(R u121 Z2112 121),Z3546,(R (R (R Z4842 u12 12) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5383 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1212 120),(R Z7716 u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u121 (R u117 Z2550 117) 121),(R Z4027 u12 12)⟩,⟨⟨(R u65 Z427 65),(R Z5596 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1471 u30 30) u61 61),(R u121 Z2951 121),Z4399⟩,⟨⟨(R u7 Z707 7),Z5806,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u102 Z1744 102),(R u126 Z3303 126),(R Z4671 u112 112)⟩,⟨⟨(R u84 Z999 84),Z6885,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u44 Z2194 44),Z3609,(R Z4882 u12 12)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5434,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u121 Z1277 121),Z2623,(R Z4227 u112 112)⟩,⟨⟨Z482,(R Z5664 u100 100),Z482,Z482⟩,(R u126 (R u78 Z1545 78) 126),(R u57 Z3020 57),(R Z4474 u100 100)⟩,⟨⟨(R u1 Z814 1),Z5958,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1817 u103 103),Z3373,(R (R Z4777 u12 12) u112 112)⟩,⟨⟨(R u117 Z1053 117),Z6920,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u44 Z2243 44),Z3739,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5276,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1126 u118 118),Z7112,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R (R Z2344 u110 110) u125 125),Z3837⟩,⟨⟨(R u7 Z302 7),Z5512,(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1366 u28 28),(R u117 Z2761 117),Z4291⟩,⟨⟨Z584,(R Z5696 u100 100),Z584,Z584⟩,(R Z1603 u79 79),(R (R Z3118 u108 108) u116 116),(R Z4564 u112 112)⟩,⟨⟨(R u84 Z894 84),Z6724,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u7 Z1990 7),Z3498,(R (R Z4819 u12 12) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5333 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),Z7385,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2453 u79 79) u103 103),(R Z3990 u12 12)⟩,⟨⟨(R u7 Z339 7),Z5560,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1431 84),(R u120 Z2860 120),Z4363⟩,⟨⟨(R Z651 u79 79),Z5777,(R Z651 u79 79),(R Z651 u79 79)⟩,(R u1 Z1663 1),Z3254,Z4619⟩,⟨⟨Z935,Z6832,Z935,Z935⟩,(R u121 Z2121 121),Z3566,(R (R Z4848 u12 12) u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5397 u112 112),Z88,Z88⟩,⟨(R u120 Z1223 120),(R (R Z7752 u28 28) u116 116),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u54 Z2567 54),(R Z4046 u12 12)⟩,⟨⟨Z436,(R Z5618 u112 112),Z436,Z436⟩,(R Z1495 u125 125),(R u121 Z2956 121),(R Z4422 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z5822 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u102 Z1757 102),Z3322,Z4688⟩,⟨⟨(R u84 Z1010 84),Z6889,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2204,Z3615,(R Z4889 u12 12)⟩⟩,⟨⟨⟨Z194,(R Z5445 u100 100),Z194,Z194⟩,Z1296,Z2635,Z4247⟩,⟨⟨Z490,(R Z5670 u100 100),Z490,Z490⟩,Z1557,(R u57 Z3030 57),(R Z4480 u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z5990 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u44 Z1827 44),Z3385,(R (R Z4787 u12 12) u100 100)⟩,⟨⟨(R u117 Z1064 117),Z6934,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u44 Z2248 44),Z3762,Z5238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5249 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,Z6973,Z1079,Z1079⟩,(R u44 Z2259 44),Z3787⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5453 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1337,(R Z2663 u116 116),Z4259⟩,⟨⟨(R Z518 u12 12),(R Z5675 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,Z1580,(R u121 Z3046 121),(R Z4495 u100 100)⟩,⟨⟨(R u65 Z854 65),Z6114,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u44 Z1838 44),Z3422,(R Z4799 u12 12)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5284,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),(R Z7254 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2404,Z3861⟩,⟨⟨(R u7 Z309 7),(R (R Z5525 u100 100) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1377,(R u62 (R u54 Z2790 54) 62),Z4315⟩,⟨⟨(R Z596 u108 108),Z5753,(R Z596 u108 108),(R Z596 u108 108)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u126 Z3203 126),Z4586⟩,⟨⟨(R u84 Z903 84),Z6761,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u7 Z1997 7),Z3506,(R Z4828 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5354 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),(R Z7520 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2530 u53 53),(R (R Z4003 u12 12) u100 100)⟩,⟨⟨(R u1 Z392 1),Z5580,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1438 84),(R u120 (R u104 Z2924 104) 120),(R Z4375 u100 100)⟩,⟨⟨(R u78 Z690 78),Z5795,(R u78 Z690 78),(R u78 Z690 78)⟩,(R u65 Z1694 65),(R Z3260 u125 125),(R Z4651 u112 112)⟩,⟨⟨Z943,(R (R Z6846 u28 28) u116 116),Z943,Z943⟩,Z2136,Z3577,(R (R Z4869 u12 12) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5410,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1248 57),(R Z7801 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2607 u116 116) u118 118),Z4203⟩,⟨⟨Z470,Z5626,Z470,Z470⟩,(R u126 Z1530 126),(R (R u121 Z2964 121) u125 125),Z4439⟩,⟨⟨Z758,(R Z5841 u112 112),Z758,Z758⟩,Z1788,Z3341,Z4731⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6894,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2235,Z3645,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5253 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R Z6980 u116 116),Z1088,Z1088⟩,(R (R Z2318 u46 46) u61 61),Z3821⟩,⟨⟨(R Z268 u14 14),Z5476,(R Z268 u14 14),(R Z268 u14 14)⟩,Z1355,Z2669,Z4278⟩,⟨⟨(R Z540 u79 79),(R Z5681 u100 100),(R Z540 u79 79),(R Z540 u79 79)⟩,Z1586,(R u121 Z3056 121),(R Z4510 u100 100)⟩,⟨⟨Z873,(R Z6538 u28 28),Z873,Z873⟩,(R u117 (R u102 Z1905 102) 117),Z3428,(R Z4807 u12 12)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5293 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),(R Z7290 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2413,Z3875⟩,⟨⟨(R u7 Z317 7),Z5543,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1423,(R (R Z2848 u53 53) u56 56),Z4330⟩,⟨⟨(R Z620 u14 14),(R Z5761 u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,Z1638,Z3231,(R Z4595 u112 112)⟩,⟨⟨Z907,(R Z6783 u28 28),Z907,Z907⟩,(R u57 Z2091 57),Z3528,(R Z4837 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5361 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1203 u20 20),(R Z7616 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 Z2542 121),(R Z4017 u12 12)⟩,⟨⟨(R u65 Z415 65),(R (R Z5591 u100 100) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1461,(R u57 Z2947 57),Z4387⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5801 u112 112),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,(R u65 Z1701 65),(R u126 (R u120 Z3292 120) 126),(R Z4666 u112 112)⟩,⟨⟨Z958,Z6866,Z958,Z958⟩,(R Z2187 u110 110),Z3593,(R (R Z4876 u12 12) u112 112)⟩⟩,⟨⟨⟨Z141,Z5425,Z141,Z141⟩,⟨(R u121 Z1271 121),(R Z7832 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2613,Z4215⟩,⟨⟨(R u78 Z478 78),Z5645,(R u78 Z478 78),(R u78 Z478 78)⟩,(R u126 Z1541 126),(R u126 (R u121 Z2998 121) 126),Z4463⟩,⟨⟨(R Z783 u12 12),Z5855,(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z1813 u100 100) u103 103),Z3355,(R Z4774 u12 12)⟩,⟨⟨(R Z1046 u53 53),Z6900,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R Z2239 u108 108),Z3663,(R Z5210 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5269,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1110,Z7003,Z1110,Z1110⟩,Z2336,Z3830⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z5498,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,(R Z1363 u28 28),(R (R Z2691 u20 20) u56 56),(R Z4286 u112 112)⟩,⟨⟨Z575,(R (R Z5688 u100 100) u112 112),Z575,Z575⟩,Z1597,(R u121 Z3060 121),(R Z4561 u112 112)⟩,⟨⟨(R Z887 u20 20),(R Z6622 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u102 Z1957 102),Z3470,(R (R Z4814 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5306,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1158 71),(R Z7356 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2450 u79 79) u112 112),Z3883⟩,⟨⟨(R u7 Z335 7),Z5554,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1428 84),(R u120 (R u117 Z2853 117) 120),Z4347⟩,⟨⟨(R u78 Z632 78),(R Z5772 u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,Z1655,(R (R Z3235 u61 61) u64 64),Z4614⟩,⟨⟨Z917,(R Z6808 u28 28),Z917,Z917⟩,(R u121 Z2115 121),Z3547,(R (R Z4843 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5385,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z7734 u28 28),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,(R u121 (R u117 Z2551 117) 121),(R Z4031 u12 12)⟩,⟨⟨(R u65 Z428 65),(R Z5597 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1472 u30 30) u61 61),(R u121 Z2952 121),Z4414⟩,⟨⟨(R u7 Z710 7),Z5810,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1746,(R u126 (R u120 Z3305 120) 126),Z4675⟩,⟨⟨(R u84 Z1001 84),Z6886,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u44 Z2196 44),Z3610,(R (R Z4883 u12 12) u112 112)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5437,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u121 Z1279 121),Z2626,(R Z4228 u112 112)⟩,⟨⟨(R u78 Z483 78),(R (R Z5665 u100 100) u112 112),(R u78 Z483 78),(R u78 Z483 78)⟩,(R u126 (R u78 Z1546 78) 126),(R u57 Z3021 57),(R Z4477 u100 100)⟩,⟨⟨(R u1 Z817 1),Z5962,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u44 Z1820 44),Z3375,(R Z4778 u12 12)⟩,⟨⟨Z1054,Z6926,Z1054,Z1054⟩,(R u44 Z2244 44),Z3741,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5277,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u118 118),(R Z7156 u116 116),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R Z2345 u110 110) u125 125),Z3854⟩,⟨⟨(R u7 Z304 7),Z5515,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1370,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4306⟩,⟨⟨Z586,(R Z5697 u100 100),Z586,Z586⟩,(R Z1604 u79 79),(R Z3119 u116 116),Z4567⟩,⟨⟨Z895,Z6741,Z895,Z895⟩,(R u7 Z1992 7),Z3500,(R Z4820 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5343,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),(R Z7459 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u44 Z2461 44),(R Z3995 u12 12)⟩,⟨⟨(R u7 Z340 7),Z5564,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1432,(R u117 Z2862 117),Z4366⟩,⟨⟨(R u78 Z680 78),Z5781,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u1 Z1672 1),Z3256,Z4627⟩,⟨⟨(R Z938 u20 20),(R Z6839 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u121 Z2123 121),Z3568,(R Z4859 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5398 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z7766 u28 28) u116 116),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,(R u54 Z2573 54),(R Z4047 u12 12)⟩,⟨⟨Z440,Z5619,Z440,Z440⟩,(R Z1496 u125 125),(R u121 Z2957 121),Z4430⟩,⟨⟨(R u7 Z720 7),Z5826,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1762 u100 100),Z3323,Z4691⟩,⟨⟨(R u84 Z1013 84),Z6890,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2207,Z3616,(R Z4892 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5447 u100 100) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2637,Z4248⟩,⟨⟨Z493,(R Z5671 u100 100),Z493,Z493⟩,Z1560,(R u57 Z3031 57),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u65 Z843 65),Z5998,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1828,Z3388,(R Z4789 u12 12)⟩,⟨⟨(R u117 Z1067 117),Z6947,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u44 Z2250 44),Z3763,Z5239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5250 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u54 Z1080 54),Z6975,(R u54 Z1080 54),(R u54 Z1080 54)⟩,Z2295,Z3789⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5466 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1339,(R Z2664 u116 116),Z4263⟩,⟨⟨Z519,(R Z5678 u100 100),Z519,Z519⟩,Z1581,(R u121 Z3047 121),(R Z4496 u100 100)⟩,⟨⟨(R u65 Z856 65),Z6138,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1871,Z3424,(R Z4800 u12 12)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5285 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),(R Z7263 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2407,Z3864⟩,⟨⟨(R u7 Z310 7),(R Z5526 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1390,Z2825,Z4319⟩,⟨⟨(R Z597 u108 108),(R Z5754 u112 112),(R Z597 u108 108),(R Z597 u108 108)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z3206 126),Z4587⟩,⟨⟨(R u84 Z904 84),(R Z6762 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2083,Z3517,(R Z4829 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5356 u100 100) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),(R Z7550 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2535 121),(R (R Z4004 u12 12) u100 100)⟩,⟨⟨(R u1 Z396 1),Z5586,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z1440 84),(R u120 (R (R Z2926 u116 116) u118 118) 120),Z4382⟩,⟨⟨(R u78 Z692 78),(R Z5796 u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,(R u65 Z1695 65),(R Z3261 u125 125),(R Z4652 u112 112)⟩,⟨⟨(R u84 Z945 84),Z6849,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u44 Z2151 44),Z3579,(R Z4870 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5411,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1265 121),(R Z7815 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2608 u116 116) u118 118),(R Z4205 u100 100)⟩,⟨⟨(R u78 Z472 78),Z5630,(R u78 Z472 78),(R u78 Z472 78)⟩,(R u126 Z1535 126),(R u126 (R u121 Z2992 121) 126),(R Z4443 u112 112)⟩,⟨⟨Z768,(R Z5842 u112 112),Z768,Z768⟩,Z1789,Z3351,(R Z4770 u12 12)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6895,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R Z2236 u108 108),Z3647,(R Z5201 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5256 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u54 Z1089 54),Z6981,(R u54 Z1089 54),(R u54 Z1089 54)⟩,(R (R Z2319 u46 46) u61 61),Z3823⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z5479,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,Z1358,Z2674,Z4279⟩,⟨⟨(R Z541 u79 79),(R Z5685 u100 100),(R Z541 u79 79),(R Z541 u79 79)⟩,Z1590,(R u121 Z3057 121),(R Z4511 u100 100)⟩,⟨⟨Z881,(R Z6542 u28 28),Z881,Z881⟩,(R u117 Z1914 117),Z3443,(R Z4808 u12 12)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5296 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),Z7301,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2415,Z3880⟩,⟨⟨(R u71 Z325 71),(R Z5544 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u84 Z1425 84),(R (R Z2849 u53 53) u56 56),Z4334⟩,⟨⟨(R Z621 u14 14),Z5762,(R Z621 u14 14),(R Z621 u14 14)⟩,Z1649,(R (R Z3232 u61 61) u64 64),Z4599⟩,⟨⟨Z909,Z6786,Z909,Z909⟩,(R u57 Z2095 57),Z3531,(R (R Z4839 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5375 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z7641 u116 116),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u121 (R u117 Z2544 117) 121),(R (R Z4022 u12 12) u112 112)⟩,⟨⟨(R u65 Z418 65),(R Z5592 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1469 u30 30) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4391⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5802,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,Z1712,(R u126 Z3294 126),(R Z4667 u112 112)⟩,⟨⟨Z969,(R Z6881 u116 116),Z969,Z969⟩,(R (R Z2188 u108 108) u110 110),Z3595,(R Z4877 u12 12)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5429,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u121 Z1274 121),Z2619,Z4221⟩,⟨⟨(R u78 Z479 78),Z5652,(R u78 Z479 78),(R u78 Z479 78)⟩,(R u126 (R u78 Z1542 78) 126),Z3018,Z4466⟩,⟨⟨(R u78 Z796 78),Z5868,(R u78 Z796 78),(R u78 Z796 78)⟩,(R (R Z1814 u100 100) u103 103),Z3357,(R Z4775 u12 12)⟩,⟨⟨(R Z1049 u53 53),Z6905,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R Z2240 u108 108),Z3735,Z5220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5270 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u118 118),(R Z7020 u116 116),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2339,Z3833⟩,⟨⟨(R u102 Z292 102),Z5508,(R u102 Z292 102),(R u102 Z292 102)⟩,(R Z1364 u28 28),(R u117 Z2757 117),(R Z4287 u112 112)⟩,⟨⟨Z578,(R (R Z5691 u100 100) u112 112),Z578,Z578⟩,(R Z1600 u79 79),Z3071,(R Z4562 u112 112)⟩,⟨⟨(R u84 Z891 84),Z6713,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u104 (R u102 Z1963 102) 104),Z3471,(R Z4816 u12 12)⟩⟩,⟨⟨⟨Z35,Z5312,Z35,Z35⟩,⟨(R u71 Z1161 71),Z7364,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2451 u79 79) u103 103) u112 112),Z3885⟩,⟨⟨(R u7 Z336 7),Z5557,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z1429 84),(R u120 (R u117 Z2855 117) 120),Z4350⟩,⟨⟨(R u78 Z635 78),(R Z5773 u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,Z1656,Z3245,Z4615⟩,⟨⟨Z928,Z6811,Z928,Z928⟩,(R u121 Z2117 121),Z3563,(R (R Z4844 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5391,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1219 84),(R (R Z7739 u28 28) u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2560,(R Z4042 u12 12)⟩,⟨⟨(R u65 Z430 65),(R Z5610 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1476,(R u121 Z2953 121),Z4415⟩,⟨⟨(R u7 Z714 7),Z5816,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u102 Z1755 102),Z3318,Z4676⟩,⟨⟨(R u84 Z1004 84),Z6887,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u44 Z2198 44),Z3613,(R (R Z4884 u12 12) u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5441,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R u121 Z1280 121),Z2632,Z4232⟩,⟨⟨(R u78 Z484 78),(R Z5666 u100 100),(R u78 Z484 78),(R u78 Z484 78)⟩,Z1553,(R u57 Z3022 57),(R Z4478 u100 100)⟩,⟨⟨(R u1 Z823 1),Z5974,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1822,Z3382,(R Z4782 u12 12)⟩,⟨⟨(R u117 Z1056 117),(R Z6930 u116 116),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u44 Z2245 44),Z3754,Z5234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5278 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1128 u118 118),Z7182,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R (R Z2346 u110 110) u125 125),Z3858⟩,⟨⟨(R u7 Z305 7),Z5519,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1372,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4307⟩,⟨⟨Z589,(R Z5700 u100 100),Z589,Z589⟩,Z1606,(R Z3120 u108 108),Z4571⟩,⟨⟨Z897,(R Z6746 u116 116),Z897,Z897⟩,(R u7 Z1993 7),Z3501,(R Z4824 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5344,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),(R Z7472 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z3998 u12 12)⟩,⟨⟨(R u7 Z342 7),(R Z5570 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1434 84),(R u117 Z2866 117),Z4367⟩,⟨⟨(R u78 Z681 78),Z5788,(R u78 Z681 78),(R u78 Z681 78)⟩,(R u1 Z1674 1),Z3257,Z4643⟩,⟨⟨(R Z940 u20 20),(R Z6840 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u121 Z2125 121),Z3572,(R Z4860 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5401 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1235,Z7779,Z1235,Z1235⟩,Z2576,Z4191⟩,⟨⟨Z450,Z5620,Z450,Z450⟩,(R Z1497 u125 125),(R u121 Z2961 121),Z4434⟩,⟨⟨(R u7 Z722 7),Z5827,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1765,Z3326,Z4703⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6891 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2226,Z3619,(R Z4893 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5448 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2660 u116 116),Z4251⟩,⟨⟨(R Z514 u12 12),(R Z5672 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1566,(R u57 Z3033 57),(R Z4490 u100 100)⟩,⟨⟨(R u65 Z845 65),Z6002,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u44 Z1832 44),Z3412,(R Z4790 u12 12)⟩,⟨⟨Z1070,(R Z6957 u116 116),Z1070,Z1070⟩,(R u44 Z2253 44),Z3769,(R Z5240 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5251 u100 100) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,Z6976,Z1082,Z1082⟩,Z2310,Z3799⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5471,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1340,Z2665,(R Z4266 u100 100)⟩,⟨⟨Z523,(R Z5679 u100 100),Z523,Z523⟩,Z1583,(R u121 Z3048 121),(R Z4506 u100 100)⟩,⟨⟨Z859,Z6142,Z859,Z859⟩,(R (R Z1894 u38 38) u53 53),Z3425,(R (R Z4801 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5287,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),Z7275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2409,Z3866⟩,⟨⟨(R u7 Z315 7),(R Z5530 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1391,Z2842,(R Z4322 u100 100)⟩,⟨⟨(R Z598 u108 108),Z5756,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1633,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z4590⟩,⟨⟨(R u84 Z905 84),(R Z6769 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u57 Z2086 57),Z3519,(R Z4830 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5357 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,(R Z7594 u28 28),Z1182,Z1182⟩,(R u121 (R u117 Z2538 117) 121),(R Z4010 u12 12)⟩,⟨⟨(R u1 Z398 1),(R Z5588 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1443,(R u57 Z2941 57),Z4383⟩,⟨⟨(R u78 Z695 78),(R Z5797 u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,(R u65 Z1698 65),(R Z3263 u125 125),(R Z4654 u112 112)⟩,⟨⟨(R u84 Z950 84),Z6856,(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R Z2183 u108 108) u110 110),Z3589,(R Z4871 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5419 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1268 121),(R Z7821 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2611 u118 118),(R Z4206 u100 100)⟩,⟨⟨(R u78 Z473 78),(R Z5636 u112 112),(R u78 Z473 78),(R u78 Z473 78)⟩,(R u126 (R u78 Z1536 78) 126),(R u126 (R u121 Z2996 121) 126),Z4447⟩,⟨⟨Z778,(R Z5845 u112 112),Z778,Z778⟩,Z1790,Z3352,(R Z4771 u12 12)⟩,⟨⟨Z1023,Z6898,Z1023,Z1023⟩,(R Z2237 u108 108),Z3649,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5257 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1097 u30 30),(R Z6990 u116 116),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R (R Z2320 u46 46) u61 61),Z3824⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z5480,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,Z1361,Z2680,Z4283⟩,⟨⟨(R Z544 u79 79),(R Z5686 u100 100),(R Z544 u79 79),(R Z544 u79 79)⟩,Z1592,(R u121 Z3058 121),Z4554⟩,⟨⟨Z882,(R (R Z6562 u28 28) u116 116),Z882,Z882⟩,(R u104 (R u102 Z1951 102) 104),Z3445,(R Z4812 u12 12)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5297 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),Z7337,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2427,Z3881⟩,⟨⟨(R u71 Z328 71),Z5549,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1426,(R Z2850 u56 56),(R Z4342 u112 112)⟩,⟨⟨Z625,(R Z5768 u112 112),Z625,Z625⟩,Z1651,(R (R Z3233 u61 61) u64 64),Z4602⟩,⟨⟨Z910,(R Z6791 u116 116),Z910,Z910⟩,(R u57 Z2097 57),Z3545,(R (R Z4840 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5380,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z7671 u116 116),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R u121 Z2548 121),(R (R Z4024 u12 12) u112 112)⟩,⟨⟨(R u65 Z424 65),(R Z5593 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1470 u30 30) u61 61),(R u121 Z2949 121),(R Z4394 u112 112)⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5805,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,(R u102 Z1743 102),(R u126 (R u120 Z3301 120) 126),(R Z4670 u112 112)⟩,⟨⟨(R u84 Z998 84),Z6884,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2189,Z3596,(R Z4878 u12 12)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5431 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u121 Z1276 121),Z2620,Z4223⟩,⟨⟨Z481,(R Z5663 u100 100),Z481,Z481⟩,(R u126 Z1544 126),(R u57 Z3019 57),Z4467⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u112 112),Z5954,(R (R (R Z809 u72 72) u79 79) u112 112),(R (R (R Z809 u72 72) u79 79) u112 112)⟩,(R (R Z1816 u100 100) u103 103),Z3372,(R Z4776 u12 12)⟩,⟨⟨Z1051,Z6919,Z1051,Z1051⟩,Z2241,Z3737,(R Z5223 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5275,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1125 u118 118),(R Z7025 u116 116),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2342 u110 110) u125 125),Z3835⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z5509 u100 100),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,(R Z1365 u28 28),(R u117 Z2758 117),(R Z4288 u112 112)⟩,⟨⟨Z580,(R (R Z5692 u100 100) u112 112),Z580,Z580⟩,(R Z1602 u79 79),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4563 u112 112)⟩,⟨⟨(R u84 Z892 84),(R Z6721 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3489,(R Z4817 u12 12)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5320 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),(R Z7381 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2452 u79 79) u103 103) u112 112),Z3886⟩,⟨⟨(R u7 Z337 7),Z5558,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1430,(R u120 Z2856 120),Z4362⟩,⟨⟨Z644,Z5774,Z644,Z644⟩,Z1658,Z3246,Z4618⟩,⟨⟨Z932,Z6822,Z932,Z932⟩,(R u121 Z2119 121),Z3564,(R (R Z4847 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5395,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z7751 u28 28),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,Z2564,(R Z4043 u12 12)⟩,⟨⟨(R u65 Z431 65),Z5615,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1487,(R u121 Z2955 121),Z4419⟩,⟨⟨(R u7 Z716 7),(R Z5817 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u102 Z1756 102),Z3321,Z4687⟩,⟨⟨(R u84 Z1007 84),Z6888,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2202,Z3614,(R (R Z4887 u12 12) u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z5444 u100 100),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,Z1288,Z2634,Z4235⟩,⟨⟨(R u78 Z485 78),(R Z5667 u100 100),(R u78 Z485 78),(R u78 Z485 78)⟩,Z1554,(R u57 Z3029 57),(R Z4479 u100 100)⟩,⟨⟨(R u1 Z825 1),Z5986,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u44 Z1826 44),Z3384,(R Z4783 u12 12)⟩,⟨⟨(R u117 Z1058 117),Z6931,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u44 Z2247 44),Z3756,(R Z5235 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5280,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,Z7199,Z1129,Z1129⟩,Z2401,Z3859⟩,⟨⟨(R u7 Z306 7),(R Z5522 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1373,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4308⟩,⟨⟨(R Z594 u108 108),(R Z5701 u100 100),(R Z594 u108 108),(R Z594 u108 108)⟩,Z1614,(R (R Z3123 u108 108) u116 116),Z4582⟩,⟨⟨(R u84 Z901 84),(R Z6754 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u7 Z1995 7),Z3503,(R Z4825 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5345 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),Z7506,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2509 57),(R (R Z4001 u12 12) u100 100)⟩,⟨⟨Z387,Z5576,Z387,Z387⟩,(R u84 Z1435 84),(R u120 (R u104 Z2912 104) 120),Z4371⟩,⟨⟨(R u78 Z683 78),Z5790,(R u78 Z683 78),(R u78 Z683 78)⟩,(R u65 Z1689 65),(R Z3258 u125 125),Z4646⟩,⟨⟨(R Z941 u20 20),(R Z6841 u28 28),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u121 Z2126 121),Z3574,(R (R Z4861 u12 12) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5402 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1239 57),(R Z7780 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2584 u58 58),Z4195⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z5623,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,(R Z1498 u125 125),(R u121 Z2962 121),Z4435⟩,⟨⟨(R u7 Z723 7),Z5837,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1770,Z3333,Z4704⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6892,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2230,Z3620,(R Z4896 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5449 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2661 u116 116),Z4252⟩,⟨⟨(R Z515 u12 12),(R (R Z5673 u100 100) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1574,(R u57 Z3034 57),(R Z4492 u100 100)⟩,⟨⟨(R u65 Z847 65),(R Z6022 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u44 Z1833 44),Z3413,(R (R Z4792 u12 12) u112 112)⟩,⟨⟨Z1076,Z6959,Z1076,Z1076⟩,(R u44 Z2254 44),Z3776,Z5245⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17285 ok17285)
