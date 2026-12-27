import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s30152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117656804573195) (lf 891820484265033796) (lf 57349)) (node (lf 55528357404677) (lf 900825488791502912) (lf 55528357404677) (lf 55528357404677)) (node (lf 1026930679425286276) (lf 1035927976698921014) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177901) (lf 891787497707929608) (lf 16175177901) (lf 16175177901))) (node (node (lf 13490004101) (lf 85771236130844) (lf 13490004101) (lf 13490004101)) (node (lf 1351106279510458380) (lf 8486313007608072929308) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 109959619084346) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 828755799320117260) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 936845489248239752) (lf 9329164346) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 819754100241744018) (lf 8855464061865049227292) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 118211661586583) (lf 1116998269160849472) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178785) (lf 8191291199919214952470) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 1026943869403299936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 1035922480751755308) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 1080981565830021206) (lf 15369789603) (lf 15369789603)) (node (lf 3408201) (lf 101166210547750) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597573) (lf 105563317338123) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 117657945423948) (lf 15369281669) (lf 15369281669)) (node (lf 8486466157489772093574) (lf 8412616117599299239990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856716849) (lf 882806691161735176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 80999653353768227677749252) (lf 94567060717612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 85767007715356) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434569) (lf 1026943867054456890) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249018049) (lf 7305604288900155785236) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 109960223211592) (lf 14161240211) (lf 14161240211)) (node (lf 846776247694688404) (lf 8264961094718503436332) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6107586587) (lf 1008916274136957000) (lf 6107586587) (lf 6107586587)) (node (lf 3195179) (lf 855768597501820954) (lf 3195179) (lf 3195179))) (node (node (lf 103914386137229) (lf 1117019160485757030) (lf 103914386137229) (lf 103914386137229)) (node (lf 96111964126363120197550110) (lf 1116991671687921716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808365607) (lf 1117015860944044122) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227993) (lf 891813893100847152) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483134469) (lf 10201653374) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 131951596798042) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614661) (lf 1026920777310224438) (lf 114912455614661) (lf 114912455614661)) (node (lf 974899) (lf 891787498916200456) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 1035926879670681652) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 7896107269240841109532) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 9150485886046581620800) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3383707) (lf 693636808134836246) (lf 3383707) (lf 3383707))) (node (node (lf 10537312389) (lf 123154631229516) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 864785692495446060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105784551419033653416149022) (lf 1080973870188331080) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473717) (lf 114361557975072) (lf 3473717) (lf 3473717))) (node (node (lf 6375858207) (lf 900814493675225132) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 963869282075770932) (lf 141300197744817) (lf 141300197744817)) (node (lf 16711999717) (lf 9150666047623862812768) (lf 16711999717) (lf 16711999717)) (node (lf 3408231) (lf 936853188446388286) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1105927) (lf 963856087935844363) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 136349643423864) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113263322349706) (lf 105558217064506) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147447) (lf 693631310576697356) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 1116992772206690358) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 963856088204754972) (lf 16174686381) (lf 16174686381)) (node (lf 1720468) (lf 1026926274868363328) (lf 1720468) (lf 1720468)) (node (lf 3260687) (lf 936849887629803542) (lf 3260687) (lf 3260687))) (node (node (lf 7896026202252887867526) (lf 117656804900950) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136902151184565) (lf 1080958476085723180) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510288929) (lf 1035951066443415628) (lf 6510288929) (lf 6510288929)) (node (lf 3440961) (lf 828753601907441700) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 100065759297590) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 1080962874132348980) (lf 15235326147) (lf 15235326147)) (node (lf 2040009) (lf 7305577260705321746440) (lf 2040009) (lf 2040009)) (node (lf 3424633) (lf 999913478834339920) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548869) (lf 9060728843) (lf 999907975236354118) (lf 548869)) (node (lf 10773348927598900822020) (lf 1035933477612863552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630151028807) (lf 7379562420672666271798) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856897071) (lf 738665111585325064) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13490135177) (lf 94561892663303) (lf 13490135177) (lf 13490135177)) (node (lf 95119232770189) (lf 819740897981153308) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 125351037075514) (lf 14027448523) (lf 14027448523)) (node (lf 140754200477880) (lf 909828289194442764) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5570207763) (lf 105562445135936) (lf 5570207763) (lf 5570207763)) (node (lf 169328347856916) (lf 1080949680932519964) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108007568553951430) (lf 1026930672914759752) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326241) (lf 855768595756744730) (lf 3326241) (lf 3326241))) (node (node (lf 85772310036618) (lf 1080987063388209163) (lf 85772310036618) (lf 85772310036618)) (node (lf 1564735) (lf 819754094268170292) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 8486511197877514797142) (lf 1859779) (lf 1859779)) (node (lf 3195211) (lf 855775194571587622) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 117657945825366) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 126454038577228) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 963870381587398710) (lf 48933166964805) (lf 48933166964805)) (node (lf 17248952559) (lf 101164197281800) (lf 17248952559) (lf 17248952559))) (node (node (lf 95118293082253) (lf 98959939239947) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 1080949679992553500) (lf 4228243499) (lf 4228243499)) (node (lf 62127843418129) (lf 1117018059967332410) (lf 62127843418129) (lf 62127843418129)) (node (lf 1157561459784024256) (lf 7674584206371291693076) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10182836931262867980292) (lf 1026930675263766600) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 864785690750566444) (lf 34638307581975) (lf 34638307581975)) (node (lf 794715) (lf 1117002666804461640) (lf 794715) (lf 794715)) (node (lf 3391789) (lf 101166210138144) (lf 3391789) (lf 3391789))) (node (node (lf 846763051944411276) (lf 136348502573176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105565935550638) (lf 864790090541957172) (lf 105565935550638) (lf 105565935550638)) (node (lf 13208400242012121219110) (lf 125352782102618) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277149) (lf 7305766433879904206896) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4630814725) (lf 810733703893778460) (lf 4630814725) (lf 4630814725)) (node (lf 1368229) (lf 1035951069798908000) (lf 1368229) (lf 1368229)) (node (lf 114912455614601) (lf 100064014581814) (lf 114912455614601) (lf 114912455614601)) (node (lf 1666396739890462770) (lf 999873890375893000) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695889) (lf 98964502642699) (lf 1695889) (lf 1695889)) (node (lf 62125695688749) (lf 8486403079600620503068) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069898621072) (lf 1008911876090331200) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3260681) (lf 891795194289324054) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 126453166161996) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 864785694911365164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926440472734) (lf 1026938369496236108) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424567) (lf 891817184522125344) (lf 3424567) (lf 3424567))) (node (node (lf 12819095703) (lf 1035922482496585772) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231151800) (lf 1035926877187440692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1974503) (lf 1035953267077333092) (lf 1974503) (lf 1974503)) (node (lf 3309935) (lf 936856486981271620) (lf 3309935) (lf 3309935)))) (node (node (node (lf 581639) (lf 1008892084880637959) (lf 581639) (lf 581639)) (node (lf 10994520702001000833034) (lf 7895981168451274506268) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5167996941) (lf 1026926274868150330) (lf 5167996941) (lf 5167996941)) (node (lf 7986798679) (lf 693631314334793740) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 109960223064122) (lf 2214731785) (lf 2214731785)) (node (lf 16174686353) (lf 963856090620674076) (lf 16174686353) (lf 16174686353)) (node (lf 52232775721043) (lf 105561572720704) (lf 52232775721043) (lf 52232775721043)) (node (lf 3195157) (lf 7305766419586253045782) (lf 3195157) (lf 3195157))) (node (node (lf 101715094462613) (lf 123151745499147) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711688377) (lf 8412679162496524402732) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490641) (lf 1035953265466703948) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178821) (lf 855774095059959844) (lf 3178821) (lf 3178821))) (node (node (lf 3422871587) (lf 1080963976328511542) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 8855446060660679245876) (lf 14161633475) (lf 14161633475)) (node (lf 16040878283) (lf 6051207670890045292552) (lf 16040878283) (lf 16040878283)) (node (lf 3539321) (lf 1071978769453793374) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 94568200896523) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 109961363947592) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 8265006136212335362102) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291503) (lf 7674593206973476683784) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 221195) (lf 94567060308012) (lf 221195) (lf 221195)) (node (lf 6936768500368374268044) (lf 819740900128636956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 8456339514) (lf 13893198023) (lf 13893198023)) (node (lf 17181802684) (lf 855760900920426508) (lf 17181802684) (lf 17181802684))) (node (node (lf 10134659219) (lf 1080969472745799744) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 810742496966901804) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553853078) (lf 109959619117128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3309861) (lf 828753601236353050) (lf 3309861) (lf 3309861))) (node (node (lf 18143888236557) (lf 1035953267681312868) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356211743) (lf 864790088797077556) (lf 35738356211743) (lf 35738356211743)) (node (lf 195719848542244) (lf 1026938371241181270) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244369) (lf 7674737338654227218470) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 123155503997024) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 117657945456726) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964745) (lf 1035927976699068470) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507191877809) (lf 7305766411889671651336) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 774698310208405636) (lf 98961147199499) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600047) (lf 864776896402423836) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298487312) (lf 136347898544186) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3219847) (lf 936849887495585812) (lf 3219847) (lf 3219847))) (node (node (lf 10537312403) (lf 1117002667811340360) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957911) (lf 1008900880973905964) (lf 101717107957911) (lf 101717107957911)) (node (lf 794653) (lf 9150593976835685220424) (lf 794653) (lf 794653)) (node (lf 3178801) (lf 91265370996768) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 85772108251164) (lf 2214846487) (lf 2214846487)) (node (lf 105015575691422) (lf 900818886621462580) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007367) (lf 1117024657037197402) (lf 15504007367) (lf 15504007367)) (node (lf 3514795) (lf 7674737344151785357360) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 819740903416971292) (lf 13221568645) (lf 13221568645)) (node (lf 1368201) (lf 1035953268822163556) (lf 1368201) (lf 1368201)) (node (lf 13490495625) (lf 1008906380545622070) (lf 13490495625) (lf 13490495625)) (node (lf 1859795) (lf 7305577262904345001996) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 900819985864507403) (lf 1302663) (lf 1302663)) (node (lf 62125695672337) (lf 963856087936237596) (lf 62125695672337) (lf 62125695672337)) (node (lf 12470404365078690807826) (lf 1116998268757835840) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3195149) (lf 738672808166719510) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044239291965446) (lf 136347495530507) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 8265042159511796252716) (lf 12953526455) (lf 12953526455)) (node (lf 122609909481630) (lf 117656200593484) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440955) (lf 999903577189629984) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293663) (lf 900818891721736244) (lf 53330676293663) (lf 53330676293663)) (node (lf 1597507) (lf 963869282344288308) (lf 1597507) (lf 1597507)) (node (lf 16712081637) (lf 1080990362862747750) (lf 16712081637) (lf 16712081637)) (node (lf 3457393) (lf 909835988728627270) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1630343) (lf 1026906483658555403) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 8855211860285916020764) (lf 11745452195) (lf 11745452195)) (node (lf 12248998395249496195084) (lf 109956263641146) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712130743) (lf 855760899175350284) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436088337) (lf 9328869434) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 1080949679992815644) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1008911878103760960) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 8191210135125922136086) (lf 3162391) (lf 3162391))) (node (node (lf 101165338640532) (lf 131950455947354) (lf 101165338640532) (lf 101165338640532)) (node (lf 34638576050203) (lf 1080958476085837868) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752589668560) (lf 1117019159478976588) (lf 140752589668560) (lf 140752589668560)) (node (lf 3293509) (lf 828755801064947750) (lf 3293509) (lf 3293509))) (node (node (lf 15235063971) (lf 109961363914810) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 8855473082258443518004) (lf 55530236715075) (lf 55530236715075)) (node (lf 130857723248810) (lf 7305586267904576503816) (lf 130857723248810) (lf 130857723248810)) (node (lf 3359103) (lf 7674737351848366751806) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 10201022475) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 1026930676404617288) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044291) (lf 9150449851752004452406) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911055) (lf 7305703361494888349704) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269899) (lf 1026915279751708683) (lf 1269899) (lf 1269899)) (node (lf 8707709974640019669132) (lf 9150404801462079504412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 126450683035706) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563509310) (lf 999876089399148556) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403111059) (lf 109960223096904) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 819749694074175532) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769417) (lf 8486466154184659615816) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260711) (lf 909828290133966874) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 1117018060974129252) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 1008905279020417076) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676901) (lf 1117010363788755030) (lf 15906676901) (lf 15906676901)) (node (lf 3162451) (lf 999890383050309670) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1409359877) (lf 126454038847590) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 1117010365533585494) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852041) (lf 8412679167994082541622) (lf 48933703852041) (lf 48933703852041)) (node (lf 16174948529) (lf 7674728314962298044424) (lf 16174948529) (lf 16174948529))) (node (node (lf 647185) (lf 1008905279020367883) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 8855301932278463594524) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353737) (lf 8265042170506912530496) (lf 132506252353737) (lf 132506252353737)) (node (lf 3350935) (lf 7674737328758622568468) (lf 3350935) (lf 3350935))) (node (node (lf 10537345173) (lf 6040420363) (lf 10537345173) (lf 10537345173)) (node (lf 100617327796375) (lf 1116987273641410604) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 9150611991234194735176) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 96762929217568) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 1080949682677350428) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 8412616116499787612212) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577781959) (lf 8855464099248444571744) (lf 16577781959) (lf 16577781959)) (node (lf 3457381) (lf 999895880608448560) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074183301) (lf 864776894657298443) (lf 11074183301) (lf 11074183301)) (node (lf 1351817) (lf 1117019161626607718) (lf 1351817) (lf 1351817)) (node (lf 50033081294923) (lf 9150620988537844842550) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023543) (lf 7010438364923710062604) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 1008906381418037302) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 1035913683047907356) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134467) (lf 8486466149786613104704) (lf 14430134467) (lf 14430134467)) (node (lf 3326221) (lf 792716003695263766) (lf 3326221) (lf 3326221))) (node (node (lf 118209782145171) (lf 1008923973335646294) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 963864884029259820) (lf 16711622839) (lf 16711622839)) (node (lf 6510338081) (lf 131948912263244) (lf 6510338081) (lf 6510338081)) (node (lf 3277119) (lf 108857557303328) (lf 3277119) (lf 3277119))) (node (node (lf 10625756967207516225564) (lf 1080962876816883764) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5033746499) (lf 963869284760207412) (lf 5033746499) (lf 5033746499)) (node (lf 1876169) (lf 7231754255613330292744) (lf 1876169) (lf 1876169)) (node (lf 3391859) (lf 1071965575314260038) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205138888510980100) (lf 1080949681804935196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 7379508363183486566428) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1026930672914726970) (lf 6376005711) (lf 6376005711)) (node (lf 1117028512710705334) (lf 76971719786508) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14026940557) (lf 136348502523962) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 8486511165991677591580) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 8855473088855513284672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 891795195497594902) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 8456454151) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 8855464070661142249516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778806339) (lf 136347898544204) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 882806693175001126) (lf 3227975) (lf 3227975))) (node (node (lf 8338730055520019054755) (lf 123155503644730) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 100060658876470) (lf 15369543875) (lf 15369543875)) (node (lf 1974509) (lf 7305604282303086018568) (lf 1974509) (lf 1974509)) (node (lf 3473791) (lf 8191291221909447508030) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 90117) (lf 123154362793995) (lf 936856480538820676) (lf 90117)) (node (lf 55528894275589) (lf 105563317436480) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 1080963973643714614) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 936823494652723208) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268844169) (lf 810742494416699403) (lf 10268844169) (lf 10268844169)) (node (lf 1351104630041640972) (lf 8855247889082935050268) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 117653516156986) (lf 6375989319) (lf 6375989319)) (node (lf 25233924184) (lf 828759097855049740) (lf 25233924184) (lf 25233924184))) (node (node (lf 1204243) (lf 900825483422728199) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1026906485403975708) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 963880277192048712) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211553) (lf 999881586957287446) (lf 3211553) (lf 3211553))) (node (node (lf 711654513434574986) (lf 1026943867054456843) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12685058205) (lf 1116987274044571692) (lf 12685058205) (lf 12685058205)) (node (lf 1892579) (lf 1117010363385856086) (lf 1892579) (lf 1892579)) (node (lf 3457353) (lf 999900283486847014) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138823) (lf 109961364430920) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 10201284684) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489704943750) (lf 8486403093894271664182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 202317723713616) (lf 891813890416492552) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 81000833945388945089052676) (lf 94566456066059) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 85767947239452) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 123153758814266) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248952545) (lf 101165002129428) (lf 17248952545) (lf 17248952545))) (node (node (lf 7748434236364146507923) (lf 1008916274136809479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846777897163456660) (lf 8412535047308448284716) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107521051) (lf 1026930672914874440) (lf 6107521051) (lf 6107521051)) (node (lf 3244331) (lf 8191210137324945391642) (lf 3244331) (lf 3244331))) (node (node (lf 86321998758028) (lf 1117024658043895920) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691372719) (lf 98964502691892) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808136231) (lf 123153758814298) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277145) (lf 936849889374634032) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630618117) (lf 10201579531) (lf 4630618117) (lf 4630618117)) (node (lf 12282355879) (lf 136349643374682) (lf 12282355879) (lf 12282355879)) (node (lf 13490512069) (lf 1035927976699183158) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 8191246156226359771144) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 1080962874132037643) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 900805693421453340) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823360086160) (lf 900825487046672448) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3178761) (lf 828747003898052630) (lf 3178761) (lf 3178761))) (node (node (lf 12147990677) (lf 125353386082380) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025162959) (lf 1117002667207360584) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506485) (lf 12348751904) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 94568201158700) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695665) (lf 98962086920244) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023753) (lf 1080987064327864416) (lf 15504023753) (lf 15504023753)) (node (lf 3424615) (lf 104465953390654) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 85770967400476) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 963875879145439290) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 828747003226963980) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 100064618856502) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 8412679153700431380508) (lf 132504104607917) (lf 132504104607917)) (node (lf 14094467220) (lf 1035933474257322048) (lf 14094467220) (lf 14094467220)) (node (lf 3293455) (lf 101165136805910) (lf 3293455) (lf 3293455))) (node (node (lf 7896026205551489900678) (lf 117656200593419) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416622745) (lf 1116987273641558060) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 1080987063388209228) (lf 6510223393) (lf 6510223393)) (node (lf 3473729) (lf 891813892295540772) (lf 3473729) (lf 3473729))) (node (node (lf 2617548835) (lf 963870386016665654) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1116991671688183860) (lf 13624729795) (lf 13624729795)) (node (lf 1117024664420122824) (lf 7674512142180183867400) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3449251) (lf 1071971072872398928) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155655) (lf 85772108619804) (lf 1071965570348023878) (lf 155655)) (node (lf 11611185315) (lf 1080969473886650432) (lf 11611185315) (lf 11611185315)) (node (lf 56630687899719) (lf 864791189114060854) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574799) (lf 828753600028393480) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7379382255801213173892) (lf 94561892663307) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 7084369465202851627036) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 126450682921018) (lf 14027448519) (lf 14027448519)) (node (lf 2105581) (lf 936849886958714892) (lf 2105581) (lf 2105581))) (node (node (lf 1812127763) (lf 1008911876090232839) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 1116978477951549468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999917328870719638) (lf 1035937872303718472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178789) (lf 891797393312579610) (lf 3178789) (lf 3178789))) (node (node (lf 86871821664394) (lf 1117015861950873696) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356244535) (lf 8264961099116549947444) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859747) (lf 8855446079352376918102) (lf 1859747) (lf 1859747)) (node (lf 3391821) (lf 7305793449980110340134) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335435) (lf 10201653338) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 131951596798028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 100061598548022) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194321) (lf 999900281473581064) (lf 16175194321) (lf 16175194321))) (node (node (lf 95118293049477) (lf 864790088797028363) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 85770363158556) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 125352782102586) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162371) (lf 828753600833699860) (lf 3162371) (lf 3162371))) (node (node (lf 1243008891726479364) (lf 1026930675532202056) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11437512784544503578662) (lf 900814488306401324) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 745549) (lf 109959619231816) (lf 745549) (lf 745549)) (node (lf 3440941) (lf 855775192826560544) (lf 3440941) (lf 3440941))) (node (node (lf 103364630315148) (lf 136347898544139) (lf 103364630315148) (lf 103364630315148)) (node (lf 105565935550622) (lf 8412580087702768582708) (lf 105565935550622) (lf 105565935550622)) (node (lf 13208400238163494748198) (lf 1080990361923141722) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211615) (lf 855780692129726512) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9463472261) (lf 810733698323546123) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 1080987066072694880) (lf 11879637129) (lf 11879637129)) (node (lf 13490512009) (lf 8412724203990356328502) (lf 13490512009) (lf 13490512009)) (node (lf 2023651) (lf 1071931485487562760) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 98965375664180) (lf 1302667) (lf 1302667)) (node (lf 62126769446959) (lf 8855337961075482624028) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 1026926274868248640) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 909809593067241494) (lf 3293449) (lf 3293449))) (node (node (lf 47832447049751) (lf 131950455947340) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 900814488574951468) (lf 106115288719541) (lf 106115288719541)) (node (lf 123160269340830) (lf 1035945568885194828) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522871) (lf 909831583300042784) (lf 3522871) (lf 3522871))) (node (node (lf 14966579351) (lf 1116987275789402156) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231151792) (lf 1080962874132234292) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16711999689) (lf 9150666049822886068324) (lf 16711999689) (lf 16711999689)) (node (lf 3375473) (lf 107764488273988) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122439) (lf 1008892084880637963) (lf 1122439) (lf 1122439)) (node (lf 10994520702000933650442) (lf 774704903854850076) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436448837) (lf 1035933474257109050) (lf 5436448837) (lf 5436448837)) (node (lf 7986798647) (lf 747674506507845644) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 109955995090955) (lf 3288473609) (lf 3288473609)) (node (lf 8855301943827497320592) (lf 1008892084881145884) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775721031) (lf 8412724209487914467392) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 7453340372176197894166) (lf 3227925) (lf 3227925))) (node (node (lf 101715094446217) (lf 123154631229530) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184537) (lf 963864886713696300) (lf 136902151184537) (lf 136902151184537)) (node (lf 140752589668560) (lf 1080989262411497548) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195205) (lf 7674737337554715590692) (lf 3195205) (lf 3195205))) (node (node (lf 6644097059) (lf 1116992773347541046) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 1008905281033994292) (lf 15235375299) (lf 15235375299)) (node (lf 16040878251) (lf 6493929528659879837704) (lf 16040878251) (lf 16040878251)) (node (lf 3187075) (lf 7305793463174249873470) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 100065759780918) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 963880281621315656) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 8412580088802280210486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503521126143398363182) (lf 747672310840082440) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 352267) (lf 94564040146951) (lf 352267) (lf 352267)) (node (lf 8707709976289488486564) (lf 8264961085922410414108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 1026938369496236090) (lf 14966972619) (lf 14966972619)) (node (lf 69826438225983) (lf 7305793435686459179020) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094675) (lf 1116998269764829248) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 8412526040109193527340) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348809) (lf 963880277460566088) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 828755800259641370) (lf 3162407) (lf 3162407))) (node (node (lf 2214830107) (lf 1080989262411497479) (lf 2214830107) (lf 2214830107)) (node (lf 69823350956087) (lf 900818886352912436) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603336999258325028) (lf 1035945570495938646) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260753) (lf 891803991590617126) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597603) (lf 125354526932999) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 1008923974476496982) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 100064014467126) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177937) (lf 7674701293364533772296) (lf 16175177937) (lf 16175177937))) (node (node (lf 774704907278172292) (lf 98965375254580) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702699) (lf 8265006121918684200988) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298454544) (lf 900825483691229248) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227907) (lf 101165002588180) (lf 3227907) (lf 3227907))) (node (node (lf 12147925139) (lf 109960223506504) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 1026915279751823404) (lf 101717107859607) (lf 101717107859607)) (node (lf 630813) (lf 1008916276150272072) (lf 630813) (lf 630813)) (node (lf 3211569) (lf 936842186350477344) (lf 3211569) (lf 3211569))) (node (node (lf 4228128799) (lf 1008892088639291420) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 7896107282434980642868) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 131949851967578) (lf 16577847527) (lf 16577847527)) (node (lf 3375461) (lf 891809489148756016) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 85765799510027) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 1080989265095950436) (lf 11879620745) (lf 11879620745)) (node (lf 14027399305) (lf 8855464076158700388406) (lf 14027399305) (lf 14027399305)) (node (lf 1859763) (lf 7674512144379207122956) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 100064618446902) (lf 1433735) (lf 1433735)) (node (lf 62126769446929) (lf 85767947386908) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761491) (lf 105561572606016) (lf 1761491) (lf 1761491)) (node (lf 3244301) (lf 828753600967917590) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834835) (lf 136348770959436) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 8412616112101741101100) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 123151745499212) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 1071961172301299744) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293661) (lf 98966247669812) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 8265105214304626065460) (lf 4765294659) (lf 4765294659)) (node (lf 1974501) (lf 1117019159881777254) (lf 1974501) (lf 1974501)) (node (lf 3482023) (lf 936857586492899398) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 1026906486276390940) (lf 1122313) (lf 1122313)) (node (lf 783720904639398026) (lf 774704906270769180) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 963880277192015930) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 891789696731185164) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436219409) (lf 123154362794042) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 1116978477548650524) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 8486529200181396406336) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 7305793441184017317910) (lf 3211543) (lf 3211543))) (node (node (lf 101165338640520) (lf 136348502523994) (lf 101165338640520) (lf 101165338640520)) (node (lf 1414164371814629418) (lf 1116987273641672748) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17181712592) (lf 126452293746764) (lf 17181712592) (lf 17181712592)) (node (lf 3342661) (lf 828759099599880230) (lf 3342661) (lf 3342661))) (node (node (lf 11476983971) (lf 10201169978) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 1035926878798266420) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857723052202) (lf 7674521149379438624776) (lf 130857723052202) (lf 130857723052202)) (node (lf 3383707) (lf 891817185730150462) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 10201686074) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 1080973871933161544) (lf 15369347237) (lf 15369347237)) (node (lf 7896134315035445444742) (lf 900819986133090358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911023) (lf 7674638242969750470664) (lf 16040911023) (lf 16040911023))) (node (node (lf 1400971) (lf 1035922481355735084) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488437388) (lf 819740902544556060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 131948912263226) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884026638398) (lf 8191029990041315360788) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12013723795) (lf 963880277192015879) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163571364) (lf 7084369473998944649260) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1549291054346977352) (lf 8855401035659521736776) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3309863) (lf 936849887898239002) (lf 3309863) (lf 3309863))) (node (node (lf 2214830101) (lf 1117018061242564708) (lf 2214830101) (lf 2214830101)) (node (lf 69823216705583) (lf 1026919677798334516) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369543845) (lf 1026943867054456922) (lf 15369543845) (lf 15369543845)) (node (lf 3359063) (lf 891813892698193962) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 131951596986480) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 117657945751638) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095364) (lf 8855401025763917086774) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 141303419117745) (lf 882780299661443080) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 385055) (lf 1026919680147488820) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 9150449837458353291292) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 8412616123096857378880) (lf 123709085524113) (lf 123709085524113)) (node (lf 3449251) (lf 891794095985967124) (lf 3449251) (lf 3449251))) (node (node (lf 99516071190661) (lf 9328869452) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 94566456180780) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 1026930674659786824) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375413) (lf 104465953177632) (lf 3375413) (lf 3375413))) (node (node (lf 6375596059) (lf 1116978479696379932) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 8486403092794760036404) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 1026943868799320160) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506533) (lf 882809992917844030) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 864776899690758172) (lf 13221666949) (lf 13221666949)) (node (lf 1515697) (lf 126454038773862) (lf 1515697) (lf 1515697)) (node (lf 99739700883462732043010058) (lf 1035927978309894198) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 7305586270103599759372) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 1026920779659116598) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678096) (lf 1080949679992700956) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134419) (lf 8855401031261475225664) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 855785094336987158) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 1026938371845161046) (lf 118209782210711) (lf 118209782210711)) (node (lf 136901614297241) (lf 94564040409132) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690018385) (lf 136347495645260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 1071967769371164704) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919820304) (lf 100065759150134) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 1008905279020679220) (lf 13356277955) (lf 13356277955)) (node (lf 16712081609) (lf 7305541231908302716936) (lf 16712081609) (lf 16712081609)) (node (lf 3252619) (lf 936859785516154954) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989885118226438) (lf 1116978478555529244) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 24741897609229) (lf 810733699934355484) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1035937872303685690) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 1071933684510359564) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 136348770959418) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 8855446047466539712540) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 9150620994035402981440) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162395) (lf 8191246163922941165590) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 9060728922) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559221) (lf 9150611975841031946284) (lf 12953559221) (lf 12953559221)) (node (lf 15504023779) (lf 1008923970718351446) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 891813892429758502) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 131951596798010) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 100061598400566) (lf 15369576645) (lf 15369576645)) (node (lf 1941733) (lf 101164196823048) (lf 1941733) (lf 1941733)) (node (lf 3539327) (lf 8781587032269226901566) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155653) (lf 131950455947275) (lf 936857580050448454) (lf 155653)) (node (lf 10773132750418740527108) (lf 963875883574804544) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 47833655337027) (lf 1116992771199549494) (lf 47833655337027) (lf 47833655337027)) (node (lf 1957999) (lf 74772696530952) (lf 1957999) (lf 1957999))) (node (node (lf 110511187435657) (lf 819749693805658119) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292621) (lf 9150395794262824747036) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 6040420410) (lf 7449731143) (lf 7449731143)) (node (lf 16712130745) (lf 855785093665898508) (lf 16712130745) (lf 16712130745))) (node (node (lf 1543675923) (lf 105562176585792) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 1035913684658733084) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976533143) (lf 109957203198024) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244321) (lf 1071939182068957206) (lf 3244321) (lf 3244321))) (node (node (lf 711654513434574986) (lf 1035951068658057312) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12684992669) (lf 7379517383576880857140) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 117656200626262) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 1071957877524906022) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1204359) (lf 10201653324) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 123155503644748) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 9150485880549023481910) (lf 1646665) (lf 1646665)) (node (lf 202317723713584) (lf 909828288926007304) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 81000834017446539126980612) (lf 819754091852234763) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1008892084880883740) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 1035953265466703930) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952513) (lf 855765297221861396) (lf 17248952513) (lf 17248952513))) (node (node (lf 1220629) (lf 1008916276754251848) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 8855256905078282829868) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1035937872303833160) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 891797394520850458) (lf 3260715) (lf 3260715))) (node (node (lf 103364630364308) (lf 131950456062064) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115691372703) (lf 7379562419573154644020) (lf 106115691372703) (lf 106115691372703)) (node (lf 65427854647335) (lf 1080989262411497562) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490139) (lf 101166881636400) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 774704900767711243) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 10201579610) (lf 15503646887) (lf 15503646887)) (node (lf 110514274869385) (lf 1080963973643976758) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 936823495189987336) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 1116991672695062580) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 8265042150715703230492) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670224) (lf 963875879145537600) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3211529) (lf 7010456384819777716246) (lf 3211529) (lf 3211529))) (node (node (lf 12147925125) (lf 125351037075467) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 8486367059599694495788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025162911) (lf 117653784674380) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522869) (lf 122058139484192) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 94568201273388) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305118384) (lf 1008905279020564532) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 1117015861346893920) (lf 1892581) (lf 1892581)) (node (lf 3457383) (lf 999903583229689918) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 85767946993675) (lf 188423) (lf 188423)) (node (lf 32438613270563) (lf 7379472334386467536924) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921869) (lf 105559156588602) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800663) (lf 7010456379322219577356) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 100064014286859) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 8486466129995403804700) (lf 12953460881) (lf 12953460881)) (node (lf 1605780) (lf 1080969471202115648) (lf 1605780) (lf 1605780)) (node (lf 3326223) (lf 999900282413105174) (lf 3326223) (lf 3326223))) (node (node (lf 7896026205551422750854) (lf 117657073336406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622837) (lf 94566456328236) (lf 16711622837) (lf 16711622837)) (node (lf 53332287299617) (lf 1117015860944044108) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522881) (lf 936849888569327652) (lf 3522881) (lf 3522881))) (node (node (lf 2885984291) (lf 1008906382290452534) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 98964502954036) (lf 14161600707) (lf 14161600707)) (node (lf 16040960227) (lf 666607517547266056) (lf 16040960227) (lf 16040960227)) (node (lf 3473785) (lf 122058139484248) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 85772108652572) (lf 999913472794493008) (lf 155659)) (node (lf 12148056227) (lf 1116998270905679936) (lf 12148056227) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 7896071254737473241142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574767) (lf 7231871349203642138632) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1138699) (lf 900814488306286599) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 7379517370382741323804) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 131948912148538) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 101164465717260) (lf 2105533) (lf 2105533))) (node (node (lf 5570224147) (lf 1008911878976176192) (lf 5570224147) (lf 5570224147)) (node (lf 169328347742228) (lf 7379508371979579588652) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108007568553951382) (lf 1080973869248512072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195173) (lf 936833390257373210) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 123154363039840) (lf 1286173) (lf 1286173)) (node (lf 69823350956091) (lf 8412535051706494795828) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 9150593984532266614870) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 7674728331454972461094) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 10201686106) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 136349643374668) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 1008906378532192310) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194289) (lf 1071957875511640072) (lf 16175194289) (lf 16175194289))) (node (node (lf 6346382602072256233604) (lf 900818886352863243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 7379562406379015110684) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 1117019159478976570) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3187075) (lf 7674593213570546450452) (lf 3187075) (lf 3187075))) (node (node (lf 10268876947) (lf 1035937874518523976) (lf 10268876947) (lf 10268876947)) (node (lf 11437512784544503578646) (lf 94563100737580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 745501) (lf 8412724213885960978504) (lf 745501) (lf 745501)) (node (lf 3457325) (lf 891803990382395424) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 85772107989020) (lf 1302559) (lf 1302559)) (node (lf 105565935485086) (lf 8855301945472603127860) (lf 105565935485086) (lf 105565935485086)) (node (lf 13208400242012120989734) (lf 1117019159478976602) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3318163) (lf 7305793455477668479024) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 810733704162213916) (lf 10000343173) (lf 10000343173)) (node (lf 1450151) (lf 1117015863091724384) (lf 1450151) (lf 1450151)) (node (lf 14027399365) (lf 8486511180285328752694) (lf 14027399365) (lf 14027399365)) (node (lf 2023635) (lf 828743704692031500) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 900819985864507399) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 9150485866255372320796) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 1035933474257207360) (lf 6107619411) (lf 6107619411)) (node (lf 3326217) (lf 936831191234117654) (lf 3326217) (lf 3326217))) (node (node (lf 10256632915856606773254) (lf 131950724382796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639157) (lf 7896107278036934131756) (lf 12416639157) (lf 12416639157)) (node (lf 123160269275294) (lf 1080981565829988428) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 936853181466918944) (lf 3359035) (lf 3359035))) (node (node (lf 14966841503) (lf 94568201568300) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231119024) (lf 1116991671688069172) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2040039) (lf 1080989263351119972) (lf 2040039) (lf 2040039)) (node (lf 3408241) (lf 999906881764573252) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1237127) (lf 1008892087766876188) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 8264916049926136627228) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 1116998268757737530) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130791) (lf 765688905285763084) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 5100748811) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 1026906483659063324) (lf 1466419) (lf 1466419)) (node (lf 65427317923927) (lf 8486511185782886891584) (lf 65427317923927) (lf 65427317923927)) (node (lf 3277077) (lf 7674701301061115166742) (lf 3277077) (lf 3277077))) (node (node (lf 828746454143238280) (lf 126450683035659) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 1008900880974168108) (lf 16711622809) (lf 16711622809)) (node (lf 15101313232) (lf 1117018059967332428) (lf 15101313232) (lf 15101313232)) (node (lf 3227973) (lf 891802892078989348) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 100065759707190) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 8486529193584326639668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040681643) (lf 828744803935240200) (lf 16040681643) (lf 16040681643)) (node (lf 3219847) (lf 7674728344649111994430) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 100065759117323) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 109961364062280) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 8486367065097252634678) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194343) (lf 7010555456314998652936) (lf 16175194343) (lf 16175194343))) (node (node (lf 614411) (lf 1008900880973791239) (lf 614411) (lf 614411)) (node (lf 8707655931444491223180) (lf 8412535038512355262492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 123151745499194) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563640414) (lf 891789697939456012) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013707411) (lf 105562176995392) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 8486313016404165951532) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 8265105225299742343240) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 855785094605422618) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 1080989263955099748) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956079) (lf 98961147248692) (lf 69823350956079) (lf 69823350956079)) (node (lf 195719848296484) (lf 9150666042126304673878) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293521) (lf 8191246172719034187814) (lf 3293521) (lf 3293521)))) (node (node (node (lf 7158066364012550996100) (lf 125354527219812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1026938372986011734) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 963870381855916086) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057660081) (lf 855758701897170952) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 253969) (lf 98965375369268) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 8412580074508629049372) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 7896107289032050409536) (lf 123709085573321) (lf 123709085573321)) (node (lf 3252619) (lf 999900282278887444) (lf 3252619) (lf 3252619))) (node (node (lf 86321931657349) (lf 117656804573260) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015642841255) (lf 1035922479140782124) (lf 105015642841255) (lf 105015642841255)) (node (lf 1567305452923486236) (lf 8486529204579442917448) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3244337) (lf 101166881308704) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 1026906487148806172) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 900818887560986676) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911047) (lf 136347898544218) (lf 16040911047) (lf 16040911047)) (node (lf 3391845) (lf 8191246178216592326704) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 85771235573788) (lf 11074117765) (lf 11074117765)) (node (lf 1450149) (lf 1117018062114979940) (lf 1450149) (lf 1450149)) (node (lf 936859236700815496) (lf 1026920779055136822) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1728691) (lf 675616912067182604) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 100064886997046) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 1008892084881031196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 963875879414054976) (lf 1728707) (lf 1728707)) (node (lf 3260685) (lf 747680007421476886) (lf 3260685) (lf 3260685))) (node (node (lf 100615985504407) (lf 9060728908) (lf 100615985504407) (lf 100615985504407)) (node (lf 136902151184567) (lf 8486403088396713525292) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338137) (lf 125351037190220) (lf 6510338137) (lf 6510338137)) (node (lf 3506491) (lf 891820483057057824) (lf 3506491) (lf 3506491))) (node (node (lf 10625612834976808796176) (lf 98966247784500) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730115) (lf 8412679166894570913844) (lf 5033730115) (lf 5033730115)) (node (lf 16711983305) (lf 5534653800828964536328) (lf 16711983305) (lf 16711983305)) (node (lf 3539313) (lf 108863999901766) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1188959098322862084) (lf 1035913685531148316) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 6715425576528734748700) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 109957203165242) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 909804095509102604) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 125351036928011) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 85770363420700) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 9150611986836148224064) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 882787996242837526) (lf 3227927) (lf 3227927))) (node (node (lf 101165338624136) (lf 136347495645195) (lf 101165338624136) (lf 101165338624136)) (node (lf 1414164371814629402) (lf 94566456442924) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859683) (lf 1117024657037197388) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 7010555472807673069606) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 117657945423930) (lf 12013887651) (lf 12013887651)) (node (lf 11953832472922519257092) (lf 1080962875072053300) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 129757540335786) (lf 675614716802023432) (lf 129757540335786) (lf 129757540335786)) (node (lf 3408255) (lf 8191246185913173721150) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 105563317338119) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 1117002668952191048) (lf 12148056197) (lf 12148056197)) (node (lf 8486430125394151096454) (lf 7896107283534492270646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080995317645164718) (lf 792708307113869320) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1663115) (lf 1080958476085461003) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 864776894657544220) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 136347495645242) (lf 1712209) (lf 1712209)) (node (lf 17249018097) (lf 828747003763834900) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161207443) (lf 963880280480464968) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163571348) (lf 7379517379178834346028) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1549304248486510664) (lf 9150548940839411433544) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326247) (lf 101165405241370) (lf 3326247) (lf 3326247))) (node (node (lf 1946329101) (lf 125353386295396) (lf 1946329101) (lf 1946329101)) (node (lf 69823216705567) (lf 1035926877187293236) (lf 69823216705567) (lf 69823216705567)) (node (lf 1062975421309026468) (lf 1035951066443415642) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424599) (lf 936849888971980842) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 131951596797963) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 123155503644762) (lf 11745419427) (lf 11745419427)) (node (lf 12101424440460528091144) (lf 963870384271835190) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9445818464107209818288) (lf 8781532959386884407304) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 647199) (lf 1026919677798285323) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 864776898818342940) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 8486403099391829803072) (lf 132506252353681) (lf 132506252353681)) (node (lf 3482023) (lf 8191246162823429537812) (lf 3482023) (lf 3482023))) (node (node (lf 10268876933) (lf 123154362794060) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322647) (lf 7379562415175108132908) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 1035937873914544200) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 108863999754272) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 85772108546076) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421881) (lf 8855337974269622157364) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870067985174806694) (lf 9150621011627589025888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539301) (lf 891817192172601406) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 900805696709787676) (lf 13221798021) (lf 13221798021)) (node (lf 1450121) (lf 1117024659184746608) (lf 1450121) (lf 1450121)) (node (lf 12175202411205714526218) (lf 1116992771602710582) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147495) (lf 675616915825278988) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 1035927978913873974) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460911) (lf 1116978477548535836) (lf 12953460911) (lf 12953460911)) (node (lf 14161584277) (lf 963875881829974080) (lf 14161584277) (lf 14161584277)) (node (lf 3211535) (lf 891813891356016662) (lf 3211535) (lf 3211535))) (node (node (lf 6715326495144419672198) (lf 1080981567373705302) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526453) (lf 1008900880974053420) (lf 12953526453) (lf 12953526453)) (node (lf 53332690018337) (lf 8456454220) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375425) (lf 114355115524128) (lf 3375425) (lf 3375425))) (node (node (lf 10625756967207516225552) (lf 864791194214334518) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 1026919677798596660) (lf 13624713411) (lf 13624713411)) (node (lf 2040049) (lf 630578720528236552) (lf 2040049) (lf 2040049)) (node (lf 3375481) (lf 111063023157322) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9731907717) (lf 1116978478823964700) (lf 9731907717) (lf 9731907717)) (node (lf 26941055082509) (lf 810733700873879580) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1080973869248479290) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 828753600296828940) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14026940553) (lf 9060728890) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 9150593952646429409308) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 1035933475868033088) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195163) (lf 8781541974282720559126) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707987) (lf 8456454155) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559213) (lf 1026915281496997932) (lf 12953559213) (lf 12953559213)) (node (lf 1876195) (lf 1026938369496268886) (lf 1876195) (lf 1876195)) (node (lf 3293511) (lf 909828290939273254) (lf 3293511) (lf 3293511))) (node (node (lf 55528894275619) (lf 136349643374650) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495621) (lf 1008906378532044854) (lf 13490495621) (lf 13490495621)) (node (lf 1941677) (lf 855758700152094728) (lf 1941677) (lf 1941677)) (node (lf 10201653259) (lf 999903577189843006) (lf 10201653259) (lf 10201653259)))))) (node (node (node (node (node (lf 286725) (lf 136348502523915) (lf 8191291226307494019142) (lf 286725)) (node (lf 10773348923200854310916) (lf 1026926278358106176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 100064014319670) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574823) (lf 7305649318299359805448) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13490069641) (lf 819749693805658123) (lf 13490069641) (lf 13490069641)) (node (lf 103915460059301) (lf 810733703289798684) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 123151745384506) (lf 7449862223) (lf 7449862223)) (node (lf 17249018041) (lf 891813890684928012) (lf 17249018041) (lf 17249018041))) (node (node (lf 1812111379) (lf 105558217064459) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856932) (lf 9150666010240467468316) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804653068439) (lf 1008916274136842312) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277089) (lf 101165404782618) (lf 3277089) (lf 3277089))) (node (node (lf 86871888846986) (lf 1080987064931844192) (lf 86871888846986) (lf 86871888846986)) (node (lf 864795044384964764) (lf 819754093328646196) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504007331) (lf 8412724221582542372950) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 7674701309857208188966) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 10201686092) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 125354526933068) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 900819989488533558) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723467824) (lf 936849886690279432) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 81000834017453136398098442) (lf 819754097556504628) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 1035913683047759900) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 1080989262411497530) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248821441) (lf 891794094777696276) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004465171) (lf 1008916274136809483) (lf 29139004465171) (lf 29139004465171)) (node (lf 30239992635415) (lf 819749698637578284) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287405265141786) (lf 1080973869248626760) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375405) (lf 999883785980543002) (lf 3375405) (lf 3375405))) (node (node (lf 103364630364300) (lf 136347898544135) (lf 103364630364300) (lf 103364630364300)) (node (lf 864796144030826654) (lf 864790089602433076) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219142) (lf 1117018059967332442) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178845) (lf 999900284157935664) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630683653) (lf 774704907143184412) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1026943870544150624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399367) (lf 1116992771199811638) (lf 14027399367) (lf 14027399367)) (node (lf 679987) (lf 8191291192222633558024) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 1116991672963498036) (lf 1433745) (lf 1433745)) (node (lf 35737416622125) (lf 8412616103305648078876) (lf 35737416622125) (lf 35737416622125)) (node (lf 8855446076609906933904) (lf 105559156686912) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3227913) (lf 855766396733489174) (lf 3227913) (lf 3227913))) (node (node (lf 6641530511650192507012) (lf 126450682920971) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 9150449846254446313516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269340878) (lf 1008923970718318668) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359031) (lf 130854232637472) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 1026915283241828396) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 1026919677798481972) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16712081639) (lf 9150621013826612281444) (lf 16712081639) (lf 16712081639)) (node (lf 3285391) (lf 891820490707484740) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 85771235835932) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 774704902915325980) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 1008911876090232890) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 7305604284502109274124) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 105557411708939) (lf 5435957261) (lf 5435957261)) (node (lf 16174817457) (lf 8855401011470265925660) (lf 16174817457) (lf 16174817457)) (node (lf 1761367) (lf 1116998268757950528) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 1071957876451164182) (lf 3178773) (lf 3178773))) (node (node (lf 84122774184073) (lf 123151745499143) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 963864884297777196) (lf 12953526425) (lf 12953526425)) (node (lf 12986944728738332016672) (lf 123153758814284) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3547567) (lf 101166076330020) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 1026920780799967286) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 8412724202890844700724) (lf 15235342531) (lf 15235342531)) (node (lf 16040960171) (lf 675614713043927048) (lf 16040960171) (lf 16040960171)) (node (lf 3506553) (lf 130854232637528) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 94568201642028) (lf 1071971067906162768) (lf 548875)) (node (lf 15369281699) (lf 105563317846080) (lf 15369281699) (lf 15369281699)) (node (lf 98531217785703672605851654) (lf 864791190053584950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 7305658325498614562824) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 106507) (lf 900814488306286603) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 819740899189112860) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 136347495530554) (lf 16040730831) (lf 16040730831)) (node (lf 1941693) (lf 7305766414088694906892) (lf 1941693) (lf 1941693))) (node (node (lf 5570256915) (lf 1035933474257108999) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447603) (lf 810742496027377708) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108003719927611542) (lf 1117002666804346952) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227941) (lf 84668301180954) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236565) (lf 123153758814219) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211759) (lf 8855256909476329340980) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719848542276) (lf 8855464093750886432854) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211601) (lf 882796792335859750) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 123155503964256) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 10201579596) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453641) (lf 1026920777310109750) (lf 44535120453641) (lf 44535120453641)) (node (lf 141303419363537) (lf 7231979435594699227144) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 702640716170477700) (lf 98965106819124) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468967) (lf 864776895462899740) (lf 7449468967) (lf 7449468967)) (node (lf 101553901283135817486237712) (lf 126452293746746) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195139) (lf 7674638249566820237332) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626131) (lf 1080973870792310856) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512780695877238806) (lf 94564040261676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794701) (lf 8486511190180933402696) (lf 794701) (lf 794701)) (node (lf 3522861) (lf 936839987327189024) (lf 3522861) (lf 3522861))) (node (node (lf 2214846491) (lf 85772108136476) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 864790092957876276) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911075) (lf 126452293746778) (lf 16040911075) (lf 16040911075)) (node (lf 3490145) (lf 882802289893998640) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 819740903148535836) (lf 11074084997) (lf 11074084997)) (node (lf 1515687) (lf 123155503890528) (lf 1515687) (lf 1515687)) (node (lf 114912455598217) (lf 8855446061760190873654) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023603) (lf 7010429357724455305228) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 900819990092513334) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 900805695837372444) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151171) (lf 1080969471202000960) (lf 5839151171) (lf 5839151171)) (node (lf 3178765) (lf 82469277925398) (lf 3178765) (lf 3178765))) (node (node (lf 10256777031044682629126) (lf 136348502523980) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107974297) (lf 900814489514475564) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008928926440472734) (lf 1117010363385823308) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391803) (lf 104459510726688) (lf 3391803) (lf 3391803))) (node (node (lf 35736342749213) (lf 864790094702706740) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620096901296) (lf 98964502839348) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892553) (lf 1117018060370149476) (lf 1892553) (lf 1892553)) (node (lf 3441009) (lf 1071964475802632260) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1368199) (lf 1026906486007955484) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 8486276978811053899804) (lf 11611234467) (lf 11611234467)) (node (lf 5436448781) (lf 105561572507706) (lf 5436448781) (lf 5436448781)) (node (lf 16712130775) (lf 101164465258508) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288604689) (lf 9328754746) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 1035913683048022044) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 8855446067257749012544) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293461) (lf 855766398478565398) (lf 3293461) (lf 3293461))) (node (node (lf 84122707067016) (lf 131948912263175) (lf 84122707067016) (lf 84122707067016)) (node (lf 9150449853405433594008) (lf 1035922479141044268) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17181712606) (lf 125352782102604) (lf 17181712606) (lf 17181712606)) (node (lf 3260741) (lf 936838888352776228) (lf 3260741) (lf 3260741))) (node (node (lf 12013838499) (lf 105563317338170) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1026919679543509044) (lf 1613893) (lf 1613893)) (node (lf 130857723248842) (lf 7231799291609604079624) (lf 130857723248842) (lf 130857723248842)) (node (lf 3416479) (lf 882809986475393086) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10201653306) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 1008916277895102536) (lf 12148121765) (lf 12148121765)) (node (lf 118211393151171) (lf 8855301946572114755638) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175194287) (lf 7231916385199915925512) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155211) (lf 1008900880973791243) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 8855256896282189807644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972615) (lf 125351037190202) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563640382) (lf 8191246158425383026700) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161191059) (lf 105561572507659) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 810742499382820908) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882121) (lf 8412679177889687191624) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227943) (lf 891813891624452122) (lf 3227943) (lf 3227943))) (node (node (lf 1946378261) (lf 1080989262411497483) (lf 1946378261) (lf 1946378261)) (node (lf 69823350956063) (lf 98962086772788) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906676933) (lf 1080981566769725526) (lf 15906676933) (lf 15906676933)) (node (lf 3342673) (lf 936839987864404006) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 125354526933003) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1080981568514555990) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 8265105215404137693238) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248952529) (lf 7305793433487435923464) (lf 17248952529) (lf 17248952529))) (node (node (lf 385041) (lf 1008905281637974068) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 8486367050803601473564) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353743) (lf 900825484630753344) (lf 132506252353743) (lf 132506252353743)) (node (lf 3318163) (lf 7674728321559367811092) (lf 3318163) (lf 3318163))) (node (node (lf 99516339658901) (lf 117657073008716) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841239) (lf 1080958476085575724) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 8855464086054305038408) (lf 1826911) (lf 1826911)) (node (lf 3260721) (lf 891809487940616224) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 1035913686403563548) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 8265042163909842763828) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911015) (lf 8486529217773582450784) (lf 16040911015) (lf 16040911015)) (node (lf 3424613) (lf 936845485422542896) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 864776899422322716) (lf 13221601413) (lf 13221601413)) (node (lf 1515685) (lf 1080990364607578214) (lf 1515685) (lf 1515685)) (node (lf 1663051) (lf 8855473083357955145782) (lf 1663051) (lf 1663051)) (node (lf 135255098540210) (lf 6124994649384040972300) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433759) (lf 1008906381149601846) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795126800) (lf 1026906483658948636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728659) (lf 8412679173491640680512) (lf 1728659) (lf 1728659)) (node (lf 3293453) (lf 828759098526138390) (lf 3293453) (lf 3293453))) (node (node (lf 118209782161559) (lf 117656804606038) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 900814491930394668) (lf 12416639129) (lf 12416639129)) (node (lf 6510338129) (lf 126450683035724) (lf 6510338129) (lf 6510338129)) (node (lf 3522875) (lf 107758045659168) (lf 3522875) (lf 3522875))) (node (node (lf 10625756950164884652048) (lf 1008905282778824756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5570601027) (lf 8855401024664405458996) (lf 5570601027) (lf 5570601027)) (node (lf 2040037) (lf 630578716770140168) (lf 2040037) (lf 2040037)) (node (lf 3359091) (lf 999907981276201030) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740205138888510980100) (lf 1080949679992307723) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 810733698726395932) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1008916274136809530) (lf 5436465223) (lf 5436465223)) (node (lf 16577650871) (lf 936825693675978764) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456909) (lf 131948912001035) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 8412724189696705167388) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 1026926276613275712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 7674737329858134196246) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 136348770959450) (lf 1269787) (lf 1269787)) (node (lf 1414164371814563866) (lf 1008900882987483180) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913040483) (lf 131949851967564) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 855785095410728998) (lf 3211591) (lf 3211591))) (node (node (lf 15235113123) (lf 10201284666) (lf 15235113123) (lf 15235113123)) (node (lf 13490495683) (lf 900819985864540214) (lf 13490495683) (lf 13490495683)) (node (lf 130857051963562) (lf 8191029983444245594120) (lf 130857051963562) (lf 130857051963562)) (node (lf 3441023) (lf 936853182003937342) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 105563317919808) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 109961364357192) (lf 15369412773) (lf 15369412773)) (node (lf 8486466154191170060422) (lf 8265042165009354391606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 855785093397463048) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 1116987274916986924) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 900805692213379100) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434573) (lf 8456454202) (lf 62127843434573) (lf 62127843434573)) (node (lf 17249018081) (lf 7010456383720266088468) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 963880277192015883) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 819749695282135084) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6376087579) (lf 963880279876485192) (lf 6376087579) (lf 6376087579)) (node (lf 3162411) (lf 999900282681540634) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 125352782102539) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216672815) (lf 1080962874132086836) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 1080987063388209242) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 101166478983210) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409392645) (lf 136349643497592) (lf 1409392645) (lf 1409392645)) (node (lf 12282290339) (lf 125354526933082) (lf 12282290339) (lf 12282290339)) (node (lf 12101460469257547055112) (lf 1008906378532306998) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 974947) (lf 7674737322161552801800) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 1035926879402246196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 900805692481929244) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670280) (lf 8855337980866691924032) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3547567) (lf 999880487445659668) (lf 3547567) (lf 3547567))) (node (node (lf 12147957909) (lf 123151745384459) (lf 12147957909) (lf 12147957909)) (node (lf 7010591510958326464662) (lf 864785691555921964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451415) (lf 9150666034429723279432) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 111063023042592) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 864785696656195628) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421873) (lf 900818889976905780) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175128805) (lf 1035951068054077536) (lf 16175128805) (lf 16175128805)) (node (lf 3359079) (lf 909831590682116158) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7231862348606289805445) (lf 85771235721244) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515657) (lf 131951596912752) (lf 1515657) (lf 1515657)) (node (lf 13893198019) (lf 900825483422728250) (lf 13893198019) (lf 13893198019)) (node (lf 8121147479) (lf 8781325796003048243212) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1080963973643681803) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 85770363306012) (lf 12953460909) (lf 12953460909)) (node (lf 1720516) (lf 1008911876090445888) (lf 1720516) (lf 1720516)) (node (lf 3244303) (lf 909828289865531414) (lf 3244303) (lf 3244303))) (node (node (lf 7895918115861830975622) (lf 1117010364392734806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 1035922479140929580) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332689952801) (lf 1026943867054456908) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408193) (lf 1071971067906097184) (lf 3408193) (lf 3408193))) (node (node (lf 10625756967207516209168) (lf 900819991233364022) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14161584323) (lf 1035926877187555380) (lf 14161584323) (lf 14161584323)) (node (lf 1974473) (lf 5534689829625983565832) (lf 1974473) (lf 1974473)) (node (lf 3408249) (lf 114361558040656) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10268778629) (lf 85770362912779) (lf 10268778629) (lf 10268778629)) (node (lf 1351106279510458404) (lf 8264952078723155656732) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 1117002666804314170) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 7305658327697637818380) (lf 25233924214) (lf 25233924214))) (node (node (lf 14027202705) (lf 8456192011) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 1008892086894460956) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 1080969472141819968) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277083) (lf 936831191771381782) (lf 3277083) (lf 3277083))) (node (node (lf 85231410240267290920763402) (lf 9329164378) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 9150620983040286703660) (lf 12953559197) (lf 12953559197)) (node (lf 15369789635) (lf 1035945568885227606) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 936849888703545382) (lf 3342663) (lf 3342663))) (node (node (lf 55528894341157) (lf 10201579578) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 1026920777309962294) (lf 15369543813) (lf 15369543813)) (node (lf 16175177957) (lf 882780298318970888) (lf 16175177957) (lf 16175177957)) (node (lf 105562176487435) (lf 7674737355146901635140) (lf 105562176487435) (lf 105562176487435)))))))
set_option maxRecDepth 524288 in
private def p30152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447c03a407b8aca10e403d51678b1200d28b2c6a90d2143b601c80eb21da1ba636287ed0dd204aa8b1c28322c31d04396c7d30e59457e02980aea2bb03ac876515b86fa0a4a8acc111023a1382889c2a301de0ed416a50e3809603d405746ff812e438a211c07108450f3688986fe878b0f3434683c48df71fac37d5157811e039413e804101414556082814c8247054c091503f80a240fa370c27d01ca42aa11ac067046902fe37080bea2a7012c07a90d0a2a303fc8a7c48d01b9453654483931539452e16e80dc8ddb1f1c3765149876a07528a3c7750d8545162738550a287187c2615141889a130a3e0c5a70fb21f02372c6e5017d42b615390ac8f131fb43c4513f81360acc06e50d9817e43640a7513d886a12b203dc07b227743d40ee5139891a154238dc3290e3544d623a806307b244d289bc063226b10bc207513380c6053a822c55f208944c636387908db71b6c05f512fa15e08d23ecc7ef0fb21922896c39918c9449e0319126a25703a4894c06300f5449e01d8074a24b03a4150871aa247018c86650e1876a0b6a85ec55f09651c6e03190e10f5a1c6c1198011000e42f2870c0630d961be487046e58dca08e23acc7c70eb11ad605f86b503b9430e00b80bf21861aba3b6c7db0ed944860f682968eff1d6c3bf46dd8dba02fa822c0bf0966411436d511fa1ea075288ec06301c2028403b911b8d8e1b4a88cd029022606aa88bc38d076d44563fa874f8fde1d3a889c7c70e4944463cb875b0db1443e3f087608d5b1ab43cb47e18fc61f82371c6e3017d44361788308a0b7095c14d471f8e3e416c16a5081824a13823a6c3b721021d32885d08f060d4426332853d0d31441e1788306a20b07141d851038cb619fa0c5c1c30315440617a839906e91fc63f987f1212943fe178837521fb1d343f987dd0cfd43ee24780dc8d6f03d435b50f9822642fa852c0c501964292839c2f120e51c8613380bf21861c8287bc7eb0e3d1c5e3ed8716a1eb1c14363c7db0d8d43b603390eca0e70c1c8398374a1e71fcc3a650f181b20ec2877d08f0cfd1cce390873305ad43b601c8074a123424433f46d18fda1b42854d0a905ad02c604b80b0a1d740943d950b38c9242cc3d950e587de137a86bc09300ce079c872826721a71c54389c7ed0e411b9686b87168d73025c02a80b181f202c235bc097009602b2356c0bf0d721b9203cc7130e361ab435b86c30efa01e236fc6df017d01e68698078a1d302fc20786df0ef31f6c3bc50e788a2137a872c1e70469438e13a80b0a1c301d4002814ca1bf028416a86d10e671fb439950dd813a122406e50dba1b202fa86ad0d5017d1bd63ed86f4a1b31bd486bc7db0dbd4356370905102991ce635b8738a1a7002420750d1812e02c2378c7eb0de11ac603286b0a19f019401d80e9219b01d4853c0bf214e1b0a865c7c70dfd43262208400815f025c05750b9a1721c4a863c1b702990afe15f8344a18b1fac38946fd8fda1bf23bac7eb0ee9430e3f686dca1831c040eb46b5a14e1c020c3c099030d1ac608580bf0db61b7436f86ad0d621ad438086fd0dea075c0c08539029d42fe0e290288def1bdc3e38718a17b053403a90bb8de242e63f586c2a16f1c0c85ac7ed0dd142ce3f987d6a1631adc38d50af8e3602fc35b86e2831702640c550ad83ce08ca0c5c119031542ae16a90a9817e1cc4853c7eb0db5429602980aca14703143e8c0c707611af635e87d0a143196c3608696a13f0fec26f50298132062a3a5c4970aa10eae32d902887530eac06b83a88d7f1afc3a55073a0e61d3284ed07f0d831b043f8509b810605ca84cc1570689425e092816ea12b196c34c506fa0de1d32849c2f10d024246184908f8fbe1cf63f7873c8d771f8435d8761076d1b0636087dd0d014236334840b09ed422e17b831ca11307341d680db0a9d421e092830886ab19c435083550d11421632d8680a10707bc01a50818d821d7283ec4d320f941fe3338698a0fb050c27047478fe61d1a83dc139034941e626990778272138283ac7f120e71fcc39d507185de0c22837c7f30fb941b625e8572a0d71aec3a4832c8f371fcc3cd473f8fc61cfa834c2bb04e51aae1fa80170ed21fac35550678d2a188c264c7f10fe61f2a25fc4bf01921322832c66707260caa143c1ed050e09ca288c3e30a21418e1ae906186f60c6a82fc111028d4176389905b8fd61cc282cc0c50192153282bc497039614142a4505586fa1a42829c071083a19cc20d50518f8e1bda827c41d0b6216e432b504d819e035401a41ef83de07c432b504b80e2124420d4ebd8936037274dcebf1d3613c475e5049891a131a823c4ad0eea41163f5878ca0870adc30e4511813a1244230450b8a22193428550418ad21a4281ec09d07ba40f22a5c48b00e211041ed841c8a8f152c06c8546a07f01ac07e844f011540f624484608453122c224841a842b08a410a8034a0770e14348503986fe1a4281bc1f304e540d633f859120671f7c3dac7ef0f6940c632a864d06ae09141a2502f8caa19340e181c5068540b625a84bb01b940ae32d85bd0c0a40a633f8697204f1f74812c7f30fe1408e34f902186b61a220c2c1210309407e3308680a03b135426b8034a0370b3c313501985ea0e2c1b9501783e60ae41235015859e09fa809c4a509563592808c40b0875) (ReplayFast.packedGroup 6 0x143c24b91b8a4f307d40fb8656a4ef02c41c280aea4eb153c06284c4a4e703fc26251b987b646e2938c10b21b149be15681c10dbd375e07280ef1bad49b60f18204a4d703dc14290d0a4d307140c152678cc61a5a932c4990841498e24584c2a4c307b4139525fa03a48fa027c04f01151fc63f887dca4bb1654819867ea4a701b4929525b8c4a496635e87e4a4af47ac80f525589a6143a8e7d1cf0819494e038850aa4a300dc927c46501454936292845aa4970f6c26f5249a1fe1b4a88dd11b0141491e023812aa48b026c15d80dc8dd310dc3748076a487047c81450d980ca4362920c05d006948fe2c286750cad48f614f81e504ee099a91dc1c30232059291cc4970841485e2489216a1b706c486d8150a46f0bdc1c1831ca46b1cfc3b0509d87324272917d22f079d48ce24d9042a463409434a522fa34e15ca916c5770b2148ae2d492298f2e1eca913c2df079d489610b831a86bf04fc1af831ca4471a8434852218226060a90fc2bd050d48762fc8690a437126c30e52198d420dac344521787c6107290ac5730ade0f3c8d383c8a4271a7434852118e521f324b6c745060d149e29f8526928f25b44a34377871a0dda4b6c52b12d9483e1128320a41b19dc1a1520b87f61392904c37b043e0c8a903c6a70ad54816351869089731a8c25c8572a4070bbc1c9832ca403134c27051ff85ee0c7a8fec7510e7e44328fdc57d0bdd47e633b81570a1947de35282e7079d47d615d83aca3e71dac3c751f18fbe1a028f7c6a50d2147b60a084e28aff16042bf8034a3d7443c1dc51e982860c82140c2cf0501479e10f831aa3cb0bc41bc51e385be0f1a8f0c7e10d01441615d9104a3bf025424086daa3bb03e48edc057015d47660c38f22a3af066405051d58b0617ba8e9c03d0856474620791cfa28e01da7d6cfaf1f6610dc7d64faf885610c47d751cd838604640c151978142465c0eb51cb82d205728e4c3b50366447a8e3c17502b947161ed85052319464e2fd91928e6709dc0f28732a387015c86851678b16459a8e0c3e707ca195a8dfc357074d45b626984de851b0a3486851278eb245b285cc1e3224e42e411951bd85ee0c6a8ddc497084546e6221841ca36f11e436d51b580a643428d9c169028d46c60e5815ca1830064057463b8de2430231ac63b0c6a1a428d7c0e1006e01d28d6c2ab0dbd46a606d84c086e30dc415486fb21ee46a4008826aa35703dc02a828b21a146a61b881b902fd469e15a81cd22a146960e68ebca09f0794133904f040d468e30e91a18b0617d28cfc565095946761e9840ca33704440b25169839201b48b451998b3e10728cbc6d10e05465624d91709d7b0b0c75e51938afa17d28c8c5f90be9463e87a81d6a31b125c20d518b85e20dca8c4c46d0145461e245841aa30b0c1c39e875f076d460e2b281d6a3031bdc11d463789161302319c6370c661a428bfc033080104a68398128a2fb1b6c860517b8a5206028bcc6c700ed45de24c83db083945d60c6812aa2e7192439d5171858618728b7c3d3081d45562fe8292852b04440ae4291852a1a3c1484733853e1ccc133513d85860eb289bc3b3074d44ce3638074a25f06bc0c78039223d449602980b2a23b17f414b50ff8dd604aa38fc09304ee079438f50e18eca0ee21efc3e107be195a86fc1bb0db5435e03a90bb218d433e16183aea17b1d1c39d504f8e1e1c8a3f9c2a10fdb0394020827d0fd90d1e0af867706810cfe19f864f068d1fbe3ac83a08d6306ec358407b80c601ea38fc29f0e3d1fb604790de8dc3023c37047eb80ce44ba372c0670dc91f8e33090fe8fb701c4827407980d201e23ebc1b1219d1f4e076913c8f9311e485e47c7854643823e2c08f22391f0e0d891548f7f06c489947b9836244923dbc477226d1ec615390d680eb018c03a407780c601da0bfc09102fd08ce0338232814b023c05242678126099a0c0c0910301103e034840e8143023c050445d812a1172206c0690819104e0348412882301a4208423780ce08da11dc067047508e60338238829f01940a7415180ca05420a6c0650299116e04a845a8147023c05140a7811e029a135c09304d509a604982688f5f1f8c3e1479d8fc61e723a4c7e30e911e863f187b68f171fbc3c547298fde1ca200bc7db002d1e1e3ed87a08e1f1f6c38746eb8fb61baa268c7eb09a11b6e3f586da8ecf1fac3c347658ece1d923abc7670ead1d163b387448e5f1d9c39747ad8f621eba3d2c7b10f491e163d887848f531f4c3e247838fa61e0a3d3c7d30f7119263f986488f2f1fcc3df475b8eb61e5a3b9c75b0ee51e8e3d687c88e231eb438846b38f8e1aca3ccc7c70f451c1e3e387068d5f1fb4357476b8fda1daa386c7ed0e1919263eb86488a6b1e9c29a46b38f5214d2268c79909a1005e35980168d5f1abc00b511f81d2018c88f516d86e206e415483a0a15b019c85650c782160194863516b8cde1a22834c09b20d10a1e04d8286845301c41144461813a1182059c0970165091e037824684e7026c1395037813640da20ec07108390576036815c82c701b40b1416580da0592045c06b011502b604b80ac82c301b40b0415f80da057a0c2c0990309060e04c8182831302640c4441f80e2107a210c0710841106e038841aa0970f8c825501780de405a8b4c2c321f51c7e38f8266a23f)) (q (ReplayFast.packedGroup 6 0x3fca756c07100de3e4c80286391f6603ac0368ef901a6034434187e50fce1e0c3d6843b0ace00f40d887b90a621c6c192911f226e3fca754c67325d5394e39e830c91234bec21280d5018601c444884c11d71224698792fb084a009c00c842b25ce3adc200806f1d5a16342cd8ea90076078c4488275040e1c34362825b1d5e03ac03a4891818600648688e53112209f412d8eae912314bc44850cd806e4332987d2fb084a0354061931b00e24bec21280d5018610c4987531b89823f7a98ccfd3262f10ac7e45315884a4b9a987c4c11fa5430606190c09e1706648e84e679cce3c2c0ca8e729ccf06640c78e66a5f74c3c21a843925f6128c255842500e24004013801912964c4e2e98400a623196c34a50db86520ab486d530fa5f601c4035930f0aca3802987d2fb00d601c4720530d83c64b5a2ffc027003217fc200530b871a4252938c1b724e14c26068802520514c1e06980d1260d4bee21692e925f54c1e1de83aea60b1cf418353038aee163a942d2850d0549260ff85948b2f165c20051d1a492028a00ad2ff1c45001e00a800723a14c061be82e3079d25762ee895ca5ff10bc21a8fc6a5fb180c34852fb80e201ac724842f20114be641784ab10754bde3038932a30b0bbc8c251d387a6474a97ac07100de01ac21684391c1d4bce93f858ea5e325b491650cf80e201ac72585a31c81403e068807100da3bfc80283290b463fdc867900ea00f4ba480352eb80e201b492a5007a00e0da403792eb1f3201b4781900701a60344978835910260ca41d78ffca5d74bac80392f306da4bbc03680711df610c42f08822a5e7401c1b492eb09e2401c978835900e203440378f9501a6204c19483af1fe94bc61b69006a5df01c4036806b1c9237dc2788e42a5d701b4038850b200e0db4414500780d64ba471592e925d53c0633192ec923b01b4038850b01aa030c263900d1e02401c21884f112394bb63039066a5d701b4038850b1fca3f5c772843109e2178448e52e981aa03442a652e781aa030c26052e59fae168c7f452e38a5220aa970c39320fe4b7e1db92dd8eca1fea96dc06f00da0bdc1a2528b81aa030c94552d98d921dec217840d001201da96bc2a10fd501e603c8234a5ab0f4c214840ca5a7078c968c2af04694b3e2569179a2f21e42966c04b01ea022a965c021004e00b401992c9a03a138a963d04d08394b1624c841ca5870f7423052c1820e06540c052bf854a039436f52bd80ca06fc37143eb87d6195a11dc2a704754aee0cf92208bd317a432b5119870a44640d352b9804e006425c8400a56f01b4035816ea56b1f7c959c7b50b1d4ac632e867ca55f134c956c6770cad41563539054a5571384954c4e509aa1002953c67106b21a22952c34f246d4a8e1f9858ea543190433f51b58d1e069c8da81a4a43f15f48c9921f0bdd4a7e33b8508a53b0bec0998320a537015c05951a1813a026c8d05299878e0b1431252979f9e38b42158fd8a52b382c7bc842b1ef54a4e3d087ce92db25b43de5291812e026c301822505314a3e10b832289f31e6c27c528d894a188a861c3d921854a2e31584c6a5131934344486790a24a0442fc8670a56217a943d0250d2d3a8e2fa85f70bf2187274ec6050d2d39367518e9d03223932942c7df0e7a4432940c5330a5a24ea93fc7a70e8124361be809701360b8c4864f1586ce0d740a34e85812e02640d448278a5e209a46ac399075521563ef873d220d21461bf88f08293235406680cb24fe052442883b10052032c0ae816510aa3a7c43e809701323a1478a485586d6215443e48d590a2052493f8029019605740b280cd074e235442a836d10f916be2d7865691ab23548ecc87d0a5a25da787c1791e29393e1c08f0e91ab033c066809d013645ac345869d1e9d21560b48e4e90a3215446a927f0a5a21427dfc6bd0c452436300829690a3243442848d592fe0e6446a485b865a216c33f4f0f842e0a62727c0970132240672789008293032c014816502924802453c661114d393e7278ea5032a39c2732d06b0fed24067328f0891b3216c19648a7865a1a0442dc6bf0fd1148e78781991cd1052606580cd0762049442a8149114e148c46a88d906f64a1445a4523a4fe24044538029019605740b4927f10aa052429681250a46216c1bd884d250224361cc88808a47027404c838b1e2a148c7df48a7921a1a2c453490da4fe00a4065815d02d2049442a81490792236409f89010a5a213442d838b25012406296885091b300a4065815d02d249fc46a890110cd229e45388d89203240448448d98052032c0ae816924fe033c066809d0136236448691d910d9243606780cd013a026c480890d0d4a3d3a486c0cf019a027404d91d91219236606780cd013a026c46c91d98d463d3e8d185f2914f00a4065815d027e229a465cf211e9e064474848a78aa6032c93f8855019e4a1c45388b5109a05e4465854d073214ec8ec5287824a21540a4852911aa4a16940839912fd49fe01480cb24fe0572941c37f034d4a0633082f5061242f419648f1812e02640d348558052032c0ae88f110aa49fe83c8164a44f0df4913527d87f645b2478c52d11e13a7e33786a10d11399674f81991cc9393e0c781911c9d240604b927d12023a1674281911e7549f604c8f1512030e2c1c98900a4f7055c26984df0a1a) (ReplayFast.packedGroup 6 0x3d640d880e900de3e4c06980d10d921c1c0ee83b304b63ecc3dc83b5064a3aba193c06d00e21ffc77c84131eb201bc7c98fd5093a0fbc12b843b1eda1e043da873d04b60c9c7d947ff8826109403884370ffe37e47e345ff81aa030c2ff84c28fff104c21b85a50ffe24444048912922b19dc93d491380e201bc0368f551de63e2c3dc83290c660c949838fea922318e40388fad1013174c95c47ff8186109406a84c28ad300dc86b44a180e2128440287ff101215a412d8fb4901301c412d8fb108723eca402c42f086220142b492b31fbd20167f2825b1f711286351842501aa030c03784a1085e10c4402880709864032403c6a701a6034403685691eba3bfc3dc832506520ebc7fb48059f3215a47cb44a180e201bc3ff84a11f2a15a46f247ff9faa3f5c21c85691fa5128625082a1100a03ac03887ff04ae3db23ffc4390ffe06f438d47ff8d3e1a9c06980d100e224441d787ff1bb20d5c41f47ff86ae2102250c2a1100a03ac34f86a701a6034403884a10ffe3d6421c90b9064a0ca41d789108fff078c15080eb0f721ffc3eb88071012440c813907e900b01c40368ef91df610e42b48ef689430a84075869f0d461a9c05e84a11226245440249138d4e034c0688071134a1c6c48949a580e201b47644915854203ac35380d301a201c41da891392220ebc19290b892233fc42b48ff4900b244448989152206196c30590270d29128634f86a30d4e01c421c847b0942269448889a31eb20ed41d544138b4a01c4036806b082624744028de51c7e37c412b8e0703c615cc35386a30d3e096c7008e1901e2376c6ee83b50ffe12844884ddd80d601c406980d1237e38c2402c91d00d63774722847704ae38242b9806f00d6384c0f1806d1bea034c06880610d4e1a8c34f825b1c0a38740d880f105421ffc71a83af064a08cc38b86df100e2024402862121411ffe15081b100c20ca41da82330ffe42ba6eec91d00d6034c068806f00da10b47088df309e215cc353869f04b6380c70d8ddb1c2e37746ff89129c2f034c068806b122a37fe1da8357075e38ca6eec0ef00c2196c88187dd204a1a5434c8485076a1ffc86d4ddb903e210441f83b51bb31fc488145978b2e1a4248ec07100d6388c714842d1c4d104e2d2891d00e201bc036806b0ad2104c7118e0b1bda38a40b987e722d6210441f865b22061f748128ea90d2a168c41c44138b4a24742b38ddd0186109406a84c30ad201c403584131bf2391c6ed84291bb1104e6ee80c3084a0354261807100de01ac01380190826383c21493131c19104e6ee80c3084a03542618ea1082537e60618e509baf09f4854441380e201ac31c862b0826375c71b85a31c79375e038806b085237e470c441380e201ac31c862b0826385c2148e188827027c047807100da01ac03082a11bae37e471b8def1bfe38f427881b1090a43640068013082537e6035809f1bae01c40368429008637c470081b11bf2465c13e82571c0d37e6068807100d606340c88df9030a137a6eec0c3084a0354261856901a201c4037806d00d601847208df51c2638140d88e471bba023c0718ea11c760f4c31c862b1c3a433c72582a1090a1b7c3bc914508253a8606184251ca30354261802700324c4a723c0c3003249dc0588e438c021a4248ec42501aa030c038806b1c92390c2168e470ade1a8c2614891862e1a422d2c8910ace109406a80d11ca210bc21885a5130a3aa42a785c91239169621280d5018601bc2d28eac9ca322442b380d501a201bc0358e511c92384c2d289851d52153a2d2d007131616942d1867d0fba48c44c648919122035406880711ca2402426f84d30a9122462b390071122262a728c567200e262c0f58517105e256409f92eb116e263433b910311ae24f63ef873d20e12246212802700321004448893c9bcb01c40378f9325ea3e426f0cf6d08723daa448c5d30b8a261c4c284a50cba19fc3f286bd0c46181c4c641eb83d601c40358de111223ae421c8eba912301ac0f5806d084a0354061801902de4c2444892771bbd22460388ea11d4e068c4488e5083d707ac21892011d7e378e06a80d10aa1377e31984c29123064440541eba4024adc035806d1bbe1f9c6f241e983d607a432447e789e220a22b3c42501aa030c035855325f6159c3f384c11bc500363bd877920a21b7c006814e8fcf154c2b3900725f63adc212806b25ce39123d6c6510c96143a386c7850fcd159e98792fb084a2244218928b0d061f9c3f487ad0eca159c298825701aa030c2608f6e864f078c150803b01d21ee403a83270d861b1418490c50e1a082498182349edf03a4037806d1dfe3e5c7b781b10076078c03a911f0d860ecc862900f076e0ab438d52b384b63eda807c06f1f2e01b477f82a10f7208d4192900ea5172244218930f25f6109480380d5018601bc94584c71f2e095c7b7803b03c6096c7db80eb054220fc03a90b906ce0d5c361900f218a08d2945c89108564bec80385c91342102c945895f0ba626642bb92eb1352196434a92b30fe94a2e218842501aa030c03785a31d5b13047cb48919122401c7568eb78a3220fc09c853110f53ab698792fb084a401c06a80c300e201bc8028f93098e4a2c31c900b1f660abc7568f5900e201bc7c980eb055e01b477c80d301a206c43dc883f0e360c941b38eaf874e))) (q (q (ReplayFast.packedGroup 6 0x6c4703414b877a101c20581eb0dde01ac092806d02de1ff42128431004e01bc030822f102e39e479880e104b63ce48ae82a10d86431436d814b0471205e984806b024a01b40b781a3101606640c78e688a4701ac092806d02de0344012837f0306205c405882b02f2148a6f0c53709ea494c4144549884a035406184c10a9201b40388803a5d2142a2a4c3bd0dde10bc21880d501a2200c27a85492019200e40181ea8ddf0ef437781eb09e23782401c1250f8701b4035816f10511bbe0f583bd024a01b4035816f0dde102420388391d5220a2377c06b03d60494036816f0ffa38140378e13004e0ef43778325065238d40d8806f00d6384c08280d501a2018412d8e1d054203bc05f90d90e0e139c27a92ef0a9e034c0688553226e0772377c7fd036201ac08280610f86435407786ee8fcf194427047c380de01ac70982a10ddf096c70e4405824a1392013c1eb024a4804035806d004e37b41de81eb024a05b43f38e28845f17fc06a80c30032130426192772409009e11780e901d63cd421280d50186009c31c84c2804f109403883bd085e4c6411780e11d1607ac0368ee1020a01bc7bf803904aa3d940f180c3004e006420090d11006163413a86ef0e22081a117c1eb007201d46fc86c30de21b140f58039077a10c4092806f00da01ac030816d0ffa10147a18ee31f0240f43e181b1020a3f7423e83d9045d101603581eb024a01b40b687fd0d861bc436283bd085e00e403780611e823b847bf87c3036204140a78405080e08be11786ae9c0306fc27a814e845f08bc36d4df9877a10ac2188fca9bb7147c0c04803818600648ba80ae8faf09f40f182a10fda1c6c1d986d30e1e1c5c936823306060c941b7471b84fa0282343c2cf07750ef603883bd1e7a1a1c12d8f368d0f07ac03883bd0d0e0344012871b031a380c0f58687077a380438dc07100da3b24082806f21da3cb21dec68700e201b41de871b10061f5c0d88ef708723be23ebc68703d603a401c807100de01b46fc8f911dee3ec4082915d0d861f5c37885530f7e376c8024df98d0e07ac07480391bf21f5a401c71b0d0e03a40f5803900e201b470b8df904b6200c76e4df98aa637e270bc3bd00e2096c7e9471b83d606640c68071018601b400c871b015e396a6ffc1cf05a91c6e0c681eb033201c4061806f00321c6c0578e7e8e3706c40f5818d004a1a1c6ff819901d201c48608e8704b6385c38d92691d1d385e038802505420ab49348fa89bff063403880c3003237fa703d15d0542429a6ffc0af1ccd200e0d887d6874f034c06883a6877b034c068807100da381c0d881b31dba3ba440183bd0759200e70381b100da01c40da8efb03d601ac0928425262a41046ff816f100638260d5880a9c0f109406a80c309821a1c0f580e90072381c89987049c0f154c34381eb01d20344038802503ae06347008e038306399a6ffc07103d61a1c7008199024a10946ff85ff1d2610dc74a4dff80da01c472d806b20823a5c0b78e9524a637fa700c18d218137fe27788288d0f07ac3438de09bf3157c97d4df18332038c0514de180d601b4092816f1bbb4804414468783d601ac0388e23024a37746f08e410a2e15cc036806b0d0e05bc41f4de1884a03540618de10985379601f80e31e1537860f5812500d601c40368425003239040b78517107e17449554ddf8ca2138a6eec06b00e201b46f88e411bb713bc489c5130a2e401c4c548038d1603540618e470985200692c86228faf463c03a40a584fa0292258c6ad09611e060f182328e1b181c2d345a58c0e0e4c933443b8e1a10ea250c4a11c4610dc7e344a1886210a471043278cbe1a020f5c1eb0a6e494c037806d00d616943c084a10fae200c24189131c3a39146fa8e1301e60a8427a880104ae4af470490b103c608cc19283291c6a0c9c6ee856a9227200c29b925300d610b4275856d12262562401c07100d614dc929806d1c7e39046f8855b09de15b44ac47d7894214dc929807100da376c3eb84391dee13bc414836d12be15b428c89588faf01c46f2853700da40147d98ef908f20a8412b8de10ada3d642af88030fad376e29b925300de01b4218842f1f2e3bfc6ed8fb69bbb034c06886a7075d376e2418061037e13d440080eb05421b6c86c86c3000a01d23c0d31503d614dc3c089a58d1a15ba4aec42501aa030c26389590c3e14644ae895e923b1a9c2b749138aba380a2d2c1eb0a6e494c038806d00d6096c2d28e231bda38a40b987e68b4b14dc929807100da01ac4898fd51dba13bc2d249138a6e494c036806b08623b8c27a85a582e620a2250c071123a12842188567885e3f7a250cfd5082710e47e943278a6e494c036806b1c0a39146fa855f09ea25620f5c1eb0b4a104c193842f0862159c250825b1fbd1286212842b0862128406980c300da01ac0128019122217fc348825b02e618e448982eb06fe0dec0a34913804a00641c08385028d244612d8fca8acf104c2d284a10ae6169420983270ace10c4215806f00da3a847ab8fcb1dea3e3c7d780e903621ee4150871b064a4c1c7f747eb83ce1faa404c1ff061a1ffe93f85948acf12842b38781884a165e06a80c31bbd159e218842b085e109401380190b2e400a193c5a5082612842b9841300e21ffc7ac80e91faa159c1939001007a01d403680711df2) (ReplayFast.packedGroup 6 0x4a9492c92b0a6370bbc196531986ce05d298ac2cf0d75458e8b183068a47199c291531385de19841954bf38cba2fca987c4930a9d4c260138822a60f196c330865d18b54c162c0820f0b394c0601389190a5e249297dc51913a14bbe0a184e497a32f445f2853917b12f4629e853b17a12f169778bc4a5eb43440d552ef8a5e14a45e152ed8a2a146450952e9942e145c51952dfa5be3fe42b28f50a5bf15742ad8f4ca5b316040fc4c0d8cc2197c60652d18a5e14a461552cf859e0eda95fc52b1b3d4af632f8661186d4ae632d92eca51704e40d546478996191c94552b5a5be1a5a7dfc7e5094a3efa959c53f26214aae92d9102a54b181c311480189562004881529184ee1892945d08709c549ee5b6852b16b949de61f852b185949d6205870ca0cf12ac33186070a7a419a937c1ff0cb649b68819269a06a1f7c322930492db19044b65231827213927acc53b1eb148ae29785291aa9488e1c99108a43f2f8c2958bcc9acb487c29585291ac9487e6d0852f1ab5482633a85870cad363629f853b1b192f165e2852b17b547ee8f885290a5e35728f9c52f186547c66b3852b1b4533268f88cc90a56337a8f8c5290a5e331a8f0cd5f0a56366a8ebc3dd23970fa426f51c9a03a137a8e3cce10a5233aa8dfc53f1b0d465e28b8d86a06740cc33e518f87ba462602d8400a30b19cc32b5175a2ea2b742978afca2eb14cc2988d64a2e703bc9864561872645cc2b0855507724b7483f51738726407c79687dd0ab2409483f5137a26e14bc2988ad6a2bb45146648533156545162978531155d44de6af853315ed44ce8998d670a662bfa899c52f0a622b7a88fcdbb0a5e35ba88dd11b178a14cc53f511b8a5e14c453d46bb8d7619fa885c3932309438617787d923e11a06205851721c21a02876c7970fb943863f287a90b4d3b563358ed4a1b715dc32e9034a1af0bbc3358648a1ab0b9c1e350cf8cea0d12860c1ff1f2f3e5c80f50af8cba19fa84ec0550165423e0ff903785de0c1a1f5c3e907d5233e01388cea01f01540574fb9890e42a27dbd27f06153ed616282929f6703e40574fb18cbe33727d7d0e10ff53eb601389249f2f0bbc8854f958cda16f27c9c1d3148d3ade1be8eb69f1f05e45634f6f9d921a027b6c09d203a137c27083dd026200d27b5ca470a3228627aec0d9075d3d6629e8d7c9eaf196c8f04f5586a20cfa79cc37d24453cde1c592569e6b009c4994931804e24c2798c1d31e5b0e4c92b4f0b838a0eb277fc02f20513bee34f86909df3199c1c986969def198433f4ef5871a440c837918a9de7443484791029db33b3c750cea10fed3b56177917320e13b4683a86969d9f198c30386949d93394c3ef4ebd89b6195a6c4c53f1b113aee35185709d73058c0b947f18fe21a0275bc2df05353abe49e901e9d5b1d148384ea7844e1672750c7e122053a5e30392669d270b7c1e24e8f811205ba73fc3992202445434b4e7981da4b3a734c6672139399e07191969cbb072c8e3407b81da01ea2a4c0ef0a911c36331870c9ca303b496c4e4b811e4afa723c06724dd390e07481d69c7b123493a4911812e2442052c04101493876347921e9c37039c8c44e19807e475a293c4cd0a4d1f2607887c88f8f03bc3e347c5806e1f1222dc47508b51f0e0e387c29c2f071c0c14df1807e37c2709c6a526010d7e1bd835e9c130e4c83f4e0781f249da702c35d24110a3607c828c9c0717ec8fd4df9838e04826fbc381252137d634f916a826f04dc952436b86d63a7a6f9c1c703090ae615c90369bdf14a429789389bdb37a447a4deb8802137a003c5a3000d37a6048809323c9378624d82bd01b937760ff82829bab1f8433f495d8d1622e694484de8f4322e429788b08dff1e842c842d98caa0d120b1c163233605d203cc2772225001e003807883a31e4431082a50dbe12cc0e886ff05b108ee0f3823a8cd319a432f86651ba5244e33b850506891f5e01b87d68e9713f43a5491180d603d475e46f78dee0542415c1e3055a08ca40bc1c72441203e2c38034880f196c203480787b6461a402c6a50c79116e1ea846308b51ff62da92c48faf038488d80748243048481447c38926153238dc3850ddf1a8c72146c187ba137a198c1110662472a2ffc1c9075d148e30386970fee1d243d7832b0c8a16a21dec577245a181c91543a787ea47cc256422f80a2114404541eb8cba15dc95a867e80c3168c968402781aa030c036842503d60ef401380610d8210c42178eff098201b40378061077a07ac01386c108623b54212806b085e3bfc2158ef504b63b641178e5d01c217fc01c81250dde3c0c820816f1d9e095c0cc91c91da2148c77787d706b20e9a377c42500da1b04218842b1dea01ac2178eff045e3974092853702de3b3c2b781990d1a3822360c06d00d604942128df5085a10a46f98def0bfe08bc12d8dd51bd61b0437792531bee13ac3e1470f8d3e15ba377c06d00d60494820816f1bce095c0cc8de9101609f41c2880e8d8348044ae84eb122515260cc871a840f1b4c3878206880f1b0434a414b836203bc86c406183d6049495b8549077a1bbc217843100c201bc7cb8de1201a15cc1de842f0862201c402406183d60494036806b02de37740f586ef077a01ac092806d02de1ff4215843100de0184203814b1f1e24447ab8faf01d2)) (q (ReplayFast.packedGroup 6 0x494068802520c6060c79381b70216431c37986fd212605fa831c64902724b8a7d6c3931bb1263683a910c9317192428a8934930f01bc0368f9906523c0a431c5290a62218a4c2c13902dd26060f5883492c30bc41ba49358a5e24d24aac52f12a925662d1840689f31fc419484f9064d255e32489610a7a14ec4ab49258c9223ce297894e91af192429788ae905f0d9c0b946499f5a262c3248959105e261446b8987131a181c750853724a5235e01385df124922de92c867e8c9319244c2882f804e173c4924649905e235c7d6898b0cbe009c33f89250fbe17643da8981245a07ec4798649116d23ce06980d100de01b41a682f7067e418c1d646499f5a262c33f87df0f6a15dc2c783ef0fba23cc323c73d05e2191c324482f9f5a262c32f806d00d620bca0983630cfe22dc3ef82ef0e7a425c1845413a8263eb44c5865f00de01ac13082c51f5a262c038806b004e19fc49287e50bbe176435e8987130207ac313941587de127422a54139f5a262c32f81fb004e19fc49287df0bb21ed491689809f5b17847d6541185ea0e2c195540f858a0f1a1dec6630779152601f85489ca311dc728536786f64d9a488c1cd1221029607280a49c33038c70c50238ce2408a0e8c73503a1497e019925ea42b1a9c90a46b181221ac2006c065001950360d893cea81710d401e8076a39f394421790510f7e004c00291cea4e302449385409809a022a912c3812449501e07e808909854206840910ca3d747ac33f5339a6724f12a02c53b20fd500e7d28f671d1a1fcc7c052b5871a4ad2a00c1590a1e4f2428653b9a7664ee29ffc15306894ff60ab91f90caa48329fdc51f21294fe61c68b928687194c32583428b03160410793f7847e07e29fac52b12ed4fce37e86c4a7e30dfc0d553c78a6e15ba4edc38d13b53b9e33b81570a1d36860e683ac9b1b0ca47734d839b1a360c6d0538fa78e3402993c677264d19a6334938ea7c704e42b781a31bf21382097c3830356069c09793e2a7df0bdc91f4ed1871a3b4488350b7a16e04aa9f6c277076d4fae1fc92caa7d34fa464a852b190d4fa6294852f19092cc6596852f16614f9e13b918aa7cb2cfc2978b429d7b19cc75e53e3813200d277fceff04e53f3e7dd8fcd0d263f3a9e9c09d27a54f861c9838d16314f7e1c68374a7bb12342a753db85660adc2f853d9856609ca996c0c526594f5e0e1815e9c37010c70d53d5838604640ae53d387ba00d29e8c0db04e54f3e082814ea79b0fa4230538d868a0d040e4815ea65715f49c652ada55a4ee4995535d818a4d729e5c19f02e94f2624b841ca407199c90153c799620e2c62e53c5871a0ee2956c2f725590d1e1a3833ea7873f0c7f286931fcd052e085814aa17b40dc85e92028f733b8c7148fa51f021ee47a148d98cb6236484253af8cea4ecc32b5399a7324eba9e0c38d17ed4efe08281b121b14bb61ed93b6a5d34bb497453bd868a4eee08e8656a77319dc75e46178bea185c13953b785f20bec01a53b385fa4eca88cc06f01a644629dac1cb02e54e369c685f0a7670bfc01a53b1891a13027d3cf831c563e9c77287b91e894ebe636839918314eb67e085651e75360e29e8d82a1730abc07690b8a7574a7419082f9006925864c6897b0a7225829d4c67709b60bfc32b508d899a14fc8464dbda03a00d409884e08d371a6c9338dad0a7636f284cc67721314e9e0ab833ea74b19541a04c059df2301434b53a3894a40429d0cfc31f4a0ed47a1539f871a0dca9cec38b13fd4cfe99f8a3d0a7e28ca9cdca450a7228ea9ccc393180b0e346025115871a0dcc88a869a8e931d243fb4c6398ca14fc6315397822a045c32b539585e20bbc5fe539390aa440a9c6c57d0bfa17d424a838504360a4c316938ca7230e3474b511980da03441d6833e815303740549118a71f19746c94bf38cfe440c5f9538d870a0a4c2e290429d433a84988538ba1ee1c029c4c5fd20a94e1e1b48df49a83365c28b8d40a70b330c28b8cdca70712742b953818caa137a3ffc7ff060d4dfe2958d0ea363143c8d88508969f2d2c2958b4ea6fb2ed42958bb0a6f748ec0d2526d83fe49b29bccbe10a562f2a9bbc27d0fad4dd607c91c2a6e71a7c9534a43948614ac5165371818e03141d7536f811609829b6c23f068939e62318e78a6d70f6c20f49218a5624829b4d3070cf94d9e1ae91f6a6cb14dc7045363a69e0c6a9b0c393076d4d7e16792b4a6bb03242a8535b8a5e2f1a9acc52926894d5e86881a692db25b42c8480f8ce6195c2c2880ea6ab14ac6b347f18cb61fc286ac6a521a93d5e8848f570fed13e627c87dca6a70b3c80d856307754d461f784e4a2c70bbc8b1534f841a087401a534da06a07ec831534b86ce47da943c4d90b0a46126b6c52b1ad9444688884aca15303cc31082a52151438633090e08f974a1c3e54d478a7e351a999c1ff26654d260bb81a4a43348649a3c64d20ed4d162978b5aa68714ec29e8d80a683382483a9036a2c707fc8b1533f8a7614f4518533d859e406c997d32f076d4cee9498626a67348d418453378a5e342299ac3df08014cce17792f0a66303242a7532f8d7a1d8a996c0d909814cae26c8214a65304740b0532789b2195a992d0b50eed06a602b81a8a647198c68c5321859e189298fc7970f954c7616682c7017d45ce0da9172a563) (ReplayFast.packedGroup 6 0x45fea1e84de803f007c8bf507382f241ca9dcd3b9006950f621284d325d14cee99d859483b7157c0ed543b80c603ac14f80bea8730ed415187eca86f1a3c0d3543589a63b9a8d9c4d32402137c02d91b2a3f3134c8fc5433a40250b602d84de93370e6417a8372832b50b40ca899aa86314cc05251bd869a46f2a17c1a31c0e0692a16c199133550ae83a8a60a8530ab411c53a58c9a4e92a13ccfd18d60e6460a4007890a001a95cc0e100ed3c1e24584208e9b40641c5874c9cc721f44408879257221d24cdce6f031e398a0cac1951e0d22de45b8626913f266c44f81ff118d081e020827d040e0292a12c03b00ed1cde3838736a84700dc0504a6b8a5629aaa10c10b029d507e353941d889a15caa0dc10b0301506693c8272a82f07140c3541389264b0aa07c279053e0b529ebc3e108012bde2cd8af6a79f49e48344ec583663b129a6c70703b918d631a80ff09854d2e278851a900f110440351b3822246ca207c3d908fa103a988c0c501b2130a971d2010d4e05d42b7816f09c20d4c0e5811d823a059294cc01d25314b5617a837486670cec19983c4a53300c4200529788024a4e019803106020f7a936ca910a562a3a855c093053e09dc85552699ef60ca47de5259a07e15ca91bc7730db13bee1c285fd1df5467e5678ac50a762b0a8c1c69f0ae546060789182a2b704649eb505f809a417a211c49107c6108a4deca0f149e074c4de50c7885a467a0f4c5fb03d10cbe0328067065d40d69668260899f18048ad40178dea005c26793ce9eaf05a457ec11102c125b657e863f12d92bf6934867e95f30dfc9a544af88ea12ba57bc05d04552ace092920094ff14547ab4a6d828648da3d5c49308c115062a081810dfa1eaa4aec60711a921a6303922d20ea1ed41c487cd2531166631192930b1d0de6559837914fe166457e85dd15f61a2c3478af910d20b1430383690bf62bdc2bb86250f9a1ed42c783ef12b921a61b483c707123a5c3fc88690bae2bda2ccc3790bf62acc1bc859915ee19ec5364a7f95660de42cc85cd14da171457b4a6d94fe17f45364a7f95fa440c3ef874f0cb649b453f886d154a2a4c1cc91011bb2147c5754599956607ec2cc8af7206a2be42e68afd0cb6497456a83f30b9e2b1281ac68f0d1640d457d90c70bba2bf281ac5770cc6181c91690750f6a0e2481a87cd15fa18941b4940ea18f48b43d387e5220542f630290a0a0c70e941e24f99871208b41a04e9b8f521fe26edc4a5254910ee21d867c90db0dec74d48698c0e15dc3d387a90d7a163c3868623084e1784562437995663e643ef87e50fba1ed435e902506f217341b486a115f2175c57b85dd15f6181c74b922d0c4a0e2416283c706fa431a1bccaa510da2bdc57e83790756174c4348afa86f321b457b85d315f60de4434c6070b8a2be21bccab310da2bdc7cc87df0e7a0e64549906314fe441c2e98afb05e22bf4779839b073a1f7481287e50d7a21ac434931106f2188c73292aa86f31d3c31192ab08f20b4413b86dd06f21bf40838ddaa0c70dec10f8e9a90db2acc57e865b1f321f7481287e50d7a418c57d886d14da49b453f835d217a1a5c3128389058a0f1285ecafd0cb6418c57d8a6d24da29fc85e835d1f321f7c3a786050c0e2be42c185f1154a098c15c837307120e6454982f70cea0d0285ec64505da4d32436cab320c62bec57e865b1f321f743a390250fbe1d3c39e886d0c920df416f90bd1d6e0a4c131826f154a46041d58e972316181457c8a7f0b0647541ae9225237a0c8c176864f05f62a4c029832b006a08b41f185bca3032acc1c483991526453e1a883c4a17b07ec10b90bca12707041cf8e64a0c73e643ef87b50bbe17245628af90aee4a8c56a4f999f322bec8818afd0b9a0da42eb85e115f22bdc56285770c0e418c162825d0c4a1f343e787b50f5e163c38683ef080610ac21392971c4e123c8215063a2062bf42e68af90bae2bdc2bb86a106d2418c86390930b220dec3de8aa514fe1d1488350c794da07fc53f837b079d3e662ee8f98a17b2a948838a7ea12f136c28750938b9a0da43508af9078e0e2483a85dd15f541d674b90eb2459418e16f837d22062bf41b490078d420f3a7ccd10315f93dbe1a983c49d7f0d2c8454e9b869646f2732c0f308f242aa4c5c05d27a5261e33390bc92bf149478849598cce399483f49578072041c0c780e903024fcc03b4955837e13bc9e7493589064b52479c47709e24b5246bc0fd00d607348a7482b88fa0f6420646f988824712374c107035e06020fbc27303ee17ba2b4c55d036a390a279c0390dd110461e9842907e907a62be85f082ff3e041948fc2829b05fc06a80d10a9e1924038806f00da15a437c865b105642143ee9025082214f488490091f323c0c74d8987055a13cc4ac8105037a05340f4918088231be42b4882b02fe0354068854f12ae009c038806f00da40247cc8f031d7e101c3f88959090a104408281bd0ef641440a7482b93161be62b486f912be255c80346f98c9214f480388f28ad32554324417f8c9205fc4aa44f981c215a20bfc649126a255c80380d501a2153c49288d70cca192409280d100e201bc03680250a2a40247cc8f0309e613e40bf818d03063c9c86386f921621fc44158f6e82ff1994324851500de3e640368f0300e2402427984f911ae)))) (q (q (q (ReplayFast.packedGroup 6 0x7aaa7fc4ab2021191e1f790af0fbe191c3ee54fd83fe4bc2185c59124fe0c2a585cdb502f22c2a866c08f00c6038486654318e2a1b44a189156a9f719cc2874e9b8aee3b3c74d870ca9f317d42f794f7857a18723e5c7cb0c4553d630385988e43024c39053ada75a3f0aa79c50f022246c2a78c35516790c2e178830aa9df2d442978b4aa9db1a841bd836129d70c6c448c64f0d11142632688910d110cc68a9816c82bb134c90084df00b6100401883e107b6142428781cb02d2057419892aea55b0bdc95654978bf6525aa62c389298953a617a87d8a8af15dc3fa87f70f6a1ebca2b54e78f5e1c3291bc04307ea48dc051545383fe3a763da873d28a6164231fc5750c7e3a742f854e5871a42143f887e90ab21d949e2485590aa4212a71c35b22d5537683b836d251144261c691089a87350c69985151a3d43e617283ce9b430b0c0e694dd1b420dfc87c81aa9b430b0c6d054e1942a14ac50851cf88ee473aa6fc1b103ad537694183ac8fff0bc43ff52ed80e24bb2a6dd1c1083502e628d879f0f0e1dd4382840d017a02e40eb54d989061574275840d28a2146aa6bc38b0732330aa6ac48908c113ce08384f2a49b11fc92654d3834e014c0d250c3812a430a84cc23f2131521ea438f54a74f0d5c12183a3274d53462a1856d0916142a8a2c363027e138432a84d509ae4512a67c5fd1e71533634e916aa94f15fc11294a69f67014c7d954cb8d464872a64c5f5092a4b0a819c5f90bfa0baa6e2cd831b893afe8198594869f0dec43680591d7d04ee17b834f02760c7aa63c357274d53161318372a0630e140d2497b8cbe1974330865b0cb225ec6c28c491b5e25fc5228157048a40c41ab850f213210649d9807f02e5530e3469446a98317246d7520f8702483a997d32f0c4952fe1c08217237952f62528d52a9772bac2998d52a97300c40108146878f1a2c34783c6a96f14e46cb54b59afe14f46ce54b39b3e4d0c6d954b18a5214b41bc530f838e4c3a2d6c40b0b5952be353837f0791390671d84351c8152b62c1857d0bc552ae30084c28b3315dc2cc53d78bf2380c9eb85ee8fd70a9c3f55161a2c20c1aa53c6030b39529630281e8a3d30e0c8f45347a94a4d1c4fc54a5a94e5294339864d20ee0e6499f907f0fea1cf42708125028644344eb54a99336440413383cd0301529e33a864d20ee27929bdd37b02d952963269077149d528e0e6854ea73b194c3258340a3df11e40e086da93df0dfc8f7400f81de003a4edc9db273a0e4c1cc89eea8730664a1c54a186fe0f2aa4fc2b70c620baa8dbc0f1236d52761bd8ebea937187424a85f4a933111c825547384ea0b5a82ec42f20b9003e15286de801b11dc0d8842d09e200340079472801b10b40d884f1001945be23b842722dd525e2be859c87cf16d48dc87fd0bc60f9c2fd859ca92b06cca4a4e4d87b63932a4ac3b503b943ee07f90faa17742ec0a75493865208ca822c1b5208943ee15b90faa92303a403b548f8556099a006c00d081952363518572a9170f6c965519d884e467285dd0bb225107260e48164a91311d41ea845ca90f092c1e253bb82364eea822c479208952160d982a30db5520e04982a90dbd08a68e08228a8b3111c8c3524187be4902a13c1cb02bd417607680768fd7024c3f54239a0ba08e2801c2770f6116ce8fe896085170a2c9ba45af8b6616ba726c4430ff939162709077244138ee7228e3b085e400a722c427085639126aac52d1aa91a6e34b865b0d352c0e581852d1b5132be30082e128b106560ca8e4c98b7509c657838b18b54f8662a8cf7071632aa609d3e118260e6463453e187260e345ff4b49a84e0e4c1c68c0096374f8458d8b2907322d229f0d3e1164e0e2c59d539d93b64e7450749db93b627b29ccc1eb14914e3e9cc938ea903407c62a547f98220e64633547d8aee16aaa3dc0e903a948369d9920c87cb0f9426f547981de1ccaa3bc463095e51d63c7878908b912be23184aea8db51b414c517981da10e48bc84b2a8e7436400689dd802610324edc9db13b93e562c18f9497fb0e341c98bfca78303f4a04532387264f028c8cd330a5e34428c2c665264545169a7831e951b306c2998a8ca0df451465c4e4f89a646124b5c765222d22ce04e809b2321217e80f906f203104be04b809b1c9d008e0118097005a006c0159281116604bc42f494192d62504294893a92d714ac297896a916722d429588b2a8db006c015946ca8e319542704e858706050c742546f812e026c88e546d85c208aaa35c3ef22d951a634688f0a8cf025c04d868b0d1a0a62a32c5fd23414ce61789338a18711f48615463819a032c1d64ea3819e033404e809b1d4551860c881d6a8bf00b400d8400a3c70df48f14c9586f64a72552caa5192a14c45514aa58a5a14a4552545d95ea14c46d1545b813602748c94ea78c060ffc75354598702085c1495457a45a16a40fd9455845a0982877c66121de40daa29c645060d51463ba879ea28f451c41550b38912130a57fd0b30b1d0de61bc8afea89f078c11ac2a10469513623b84aca8971dd43b45449848e0982a05c0ed2815511e2a2856ea88b19848f5539b82de097c0b84411808e104299fd33f2736293aa21c5fd0b0617c27dac38b20320edc1318fb4a8830fbc323543f86820d140e493bd255e057aa1ec1ff12d9) (ReplayFast.packedGroup 6 0x189416285cd28ae24b27cac07100de18143038f9512593cd6038806f00da3ba2782c5e11e69233e2f088ce9ddf15dc205858f24521c32774d2691dd12416038806d201613d478248579fea3bba40fc81f10ae14cc482481f80da01ac4c2881e8353016c0d4435f827e51c41af54198bde17d415e9418aa7714bc6384331a4760cc2810c67120412f6e9cb84dd21052f465e8953b17b53a0eaa38e8b01e63a0aaa3c0e501ce3e8aaa2c4932799550e817922083a311ec0e847ad8cee143c3d68655277154a632f9528a7734c9c9dc4ff59fea13d42778ff29feb3fd42788ffca1d301a424290e89daf3b6c1da8ed69dbb13ac76e53ef9fce18847d243e987d24fbaaa0c47b0c4212caa9ec57d2a6653e21bcc52f0a660de29f9c517146d3c266dc8d8f0a7a3732763c045209d3b160f382a704cd1ba637493f327ed3b062fe858b04de17c20dcc1b9036e06c40de8f0883733b040d781b91d8d3b067628ec0a927405c2f8528f87024a3a57dcafb15b614c46b146f7837a0ca437b94929bc3026c6f050df8122437a906c0e1000d30de60f8c4d081630da8a6c0c501b2131a555d14d241a2aaaa9dcbeb0a7e2f4a8dfd1bf1b75547629d85391a3d409e80f90271df1538e6848533158d531e90b86730a19530e278882aa7ef00e40748074a6cb024c14f86dea49703fc2635203a5d228723bfcfe71ece3f7c7ea877f1f0147e632a84d509ae4d3c8f44faf9f5e3a5a623c4eb09de3ba2585c26f0b164fda579c52b15e516c613781f8855b162c0fc414b870a052c2d89175070a1a341c08c472406538c33784d322da0ab4585929323f1480e269920122da0ab458594b923f3110c9e44b0b8cde134c58551b38cde5472623c5b102960e142e69174961745ac8d9850c950b134c26f9435188e47e22d8c3850b6226962988a848b632c2c2d882f11566052c1c2909112f614b44d251b98a5a3482623c3db279130162699201286a492ca904ba1a6463202585c14b070a0e0488d4a9ba76600d42c592ae95330e348874a858a5214bc56949a58a562b522d8c385154a052e559814a892b1254230414b934a54ec54c838b05ea16c48dc84e7070a0e0454d8a8506121cec39e90250e8e43cc3af901925aa37a45858667267230147049203222e121c155814a95372694a9d8a990d1a0e141c08a9b0cc20e2c33f87df0fba15bc3a790250a6e4b549858a8702f22f9254dc66129852a664d2868d237254ec1c2838115662a64a9e856f0a6e3eb254cccb117422a268388a758e7615bc8129364934b54ec1c085b1070a46e45448a9b134a14dc53a8ab3131a2a642968c46a37337d4337838507021a34269916d0ade46cc28785430b9a46e253acb890a5a29d2a61c2f521214bae04b82908b6316c448a85b1286a45b41ed9201025a19dc975943309a6530c1be9209006a03341d68245298d4ff61d693fca21f0ee488791028b630e141c085b0950b2f8c2968a848b6319dc2699433240245b40a381112752495428685430b6154fe1319442aa7b327c2968aaaaa770df41c29539aa722ac42958aaeaa7314b42998cc6953b2a742968c64aa67186c8ea42bf819a4ecc15f4a8997f614b45444a9b989214b454d514da41a453239bc0ef05aa1cdc0ee520daa6654e455e42bf8cee0afc906553987322a2aa9bc52d19d116c62d891b895f714bc2998afaaa6b0e2c96a5533871a0e2c54d553183a64f12a97c35922d55406a809084855b19bc8b591b30a1d0aa615682a91ee126e65258a0b03a626e2123d017048e0b040f4498d931a4c2a9f0c18f2789304e60993e0aa5b0e344b0411b8236072227bc4cd0a7e13daa95c39920fd54a6330865b1879549e2958d06aa4b197c32d8d84aa47360c6da54bd895652f2a90c12d027a00d2a11c1af2845255e0d78956a1370d9c84d5493855a524a006c0f10019547e0d88150a28312248a0540f81ca503aa3ec65d28f951ee0d8947aa877024ca1d548988c652228cec4772339527e07f949ea0bf059c82f44cf85c6133a95cc037257124d627589348dd3063c374547386a6418a334c67b0cd150ce269943283a303bc0e8525f805a497a87fc10521fd4ef617f93bc8c2f17e430b50a988f642a2340c65f0d0119a632d8668a4130bf49044d139a2634ac29e8d20a8c3110431b4183a0f2060a841c0592105508e0719460a8430db46fa5001836e50820b5c16b27813ffe13c94229c83016401a822b07f247223bfce410efe3a32720c1e300c24314361804120ba38a4a188e3f84ba3e923bfc1e300c21c5c39a82af03f608b43bf8fa504c203cc310947322a538ee02b83dd08011dfe2d192d3218a1b0c3bf800920ba38ea3bfc5a325a61c743bf87b71c7709747144dd781ca375a71cc1c524890f061df83c10d210b6632682d89c6f38dc71d8431085a10a471c4e379c8238dc21b84331c7d38de7ff84391c6d39067209000802b00547e950c987b64322a8ec15d22d5546e300903aaa330dfc87c55178e420dcaa8ad049091a03142a755138d3e1a2296ec665071a445c96e8698a2b30474811915902bd047608e919b09c148be353837f245e52baa88c3f709bd496e92d867ea69304949a4550f8c0e0eaaa86c45708e1542e1228f54aa13181c33187caaa0f15dc9515505a822540e3d89018aa03443c9e24e419c824012323c65d0c8e)) (q (ReplayFast.packedGroup 6 0x14ac6924d099a4e14ac686483f907e342278acc1f0a5e306a77ed53b18ed3bc6659852f1971202e4058d2e9db7343c2978d309d532edc720c52f176134de94293e890c731e469c8d37197630844318bb89c7308bc1304de389aa137a4d4ce85028626a42704de1a7c641dc09c84e50ae615bc02b8df9285d2f6e99b8d2c92b70b944ad401980322f6a6dec0192591363600c8de08f5b00643d64d0580324ee2602c01918092a6e00c8a9a958f006484149a9803247e24d1c0192a410afe00c82be9343006471c499d803248ba4ccc0191c81265600c914493230064a53480f8032203a4c5c01921b9261600c9240930300644c54973803243ea4b8c019275d15fe00c857e92b700648a5494f803247224a5c01927a5250e00c92ac926700646de493180324eda497c019275524a600c93b281530064054492580324d3a490c0191ed9246600c913e91fb006492f48f980324912470c0192429237600c91a491b700648d348d38032454210ac0190429037600c80dc917700648164035803200d244dc019203921ee82585bc90df4c442b848638716198417890910fc61aec0928177059e40c45a9484184c617c241fc52b1a4520ee299852d1a0920e6059929b00aa525a41ac7cd2641209653c81ff158d208e4018656901714bc68548038032459a324c01926c5165e13194a4829b17f434840d59f7e19f2068c11102bd009e9dd815e803303440138019270e378c068891d004d034600c85e12601030e2158f8c8033009c2cb80d501a2030c8b680191e0a05342a8891c8033096c00c40c38032096c324802701861134482880281870064013859706fe050c0614649804e165c32486a706fe006406a86350ae5192632489310032009c173883f058a20ec41192f90a32189c3e787e1210a21022cbc83f1015030e12a832280e30abc906406d87a60fd2035c6a7079100660358019089a177c061802701aa034448e8025a2da154200cc02700320dfc2cb806a803301b40358025003201c40a39201029a2484069c44d09c901c695b88fd1f2901b6036802706f60d74037c6a7079d01b6013835d00d61924973844d1e0a218a035c82500da034c48c802700de01ac1ae85d904c221ec0fd802711c601c4035845507de49744a1853310dd20960368919004e01c4035864908aa0fbc2ec85df0b9e0d7c41d88351072209425394f5108121ee32c92db0cc219742e788dc80db034c48c806d00e201ac22a83ef0bb2173c46988ba80db034c48c887b004e01bc036806b11360d447aa82610bbe0e242ec85cf03f625b44ca899d2a1e264244dc07100d611541f785d90b9e236a43dc0d31232176403580710b9e177c22a83ef0cc219fc3ef873d11c2226c43d48e18bfa009c82a880290f7265443d89909137423c0f5889a918b3f547c085a31fcd034e48c807100d624a422a89990b9e26842bb802701a60d444708925118a0fbc98187b30f7a1d1447c910d125b435c09284cb09c124a62ec891881a70354069806f00da01ac13085df0bb2173c0fd89a31332268491687b3204a24b447089a90c3a24a474b492d804e01bc036892c924b177c2ec85cf124a2662496cf55071241d44d44925934224944d149298c0e36341de4925804e0dec1ae892500de01ac13081fb004e1a9c43489a8924301ac01392e3261124669808027120b1a9c2b948fd804e009400c8f1491d351c418e48e38d4e0dfc1e748bf8a6e2472457c3490641204e0a188129143050ca3891e883bf14f47f241d9a8e20c8205ac1df016a076241fc02700da01ac417481f88ee1032409d1e906931954271416f8c0640ea013c02702de0d242e78838804f009c0b7883f0bc20d260b79308804f0d244508813115e009c32e881f0cfe1f7481288e9272224ca457c5d906922284409887b8b3e0354069899d0c3a3b64303887b0a6e494c4ad48a18692009c2ef85d31251204e013892f0bb226521a4c3491025213e1c593ed2031204e0138813109e177c490484f8a5625c2409c0271232177c4a54349903e204c85787e50d7a1f7c3da85770b1a19ec2cf816f00e201ac30f922d0b1e07ec1f7834906de213c16785e308aa127495287e90eca1f7c3a7881f11c622841c085fd1f6a23f2427d0af0fca1af432e80270c4a213c97b4349a15e1f7c3da85770b1e0fbc1a440c381aa030c262434981a60344037806d09be193432a83ad069105be409835702dd21ee038806d1d42241427584ef1df921261c2829282df009c0b78921123120a67fa8ef082df22fc414881306c60db4036806b02de0494424887b0a66253a424c6610cfe1f7c39e9071109214cc45748bf90260d8c45f881306da25ca45fc8290b9e17644c088bf125a22ea4c0c6610cfe1f7c39e806d20e204949cd492d83d6233e1f79230900701c403688030299213e038806b03d6505445b4829909e01ac036898490273e5476d88cf107e26044148841125a4464409480b904a14cc4054981a2da3aa493e83ef130220e27cac06d00d605ca46dc8db03d62372469c1eb117d213e427853311a53cd60da81d692e7253c2958972925b207c06980d1064a0e4c1d7892c82ff05fc7714f0582860e0c271865506393b6e036806b02e64c22496c06d1e6a3b6c2788fc2919f44642ee85d7119e178440f806b1e0a199c013892f12523e5477c87f90d7a) (ReplayFast.packedGroup 6 0x1ac2984d30915b614ac57853098a6614b46ac4ab9999e14cc55c5301979614cc54152f987f20be4693433186fe41e409c81ab0662069297bca7b0a5629f2973c5330a5a30aa971c5310a6630b296dc67309a64804694841929e548762958bdc994348746504a95952a14cc61752c98cb61a5a95bc111284d4ab61fc8932a5370ffc1fc8929255e134c91a857ea51714ac5b644db89b648d22bdc3f90af535fe6a5852b1afd28a62998a28a50b14cc564527d8442083c4a750398d4e40e292fc21f2379238e16f88e2a4a708841078034a1bb226c86e5245879215bc46d85728af715ec1ff9150a4830e0c902456b893615aa793c52d0a66355a781cbb11d3314cc53c4e498afa4ea227cd33f1d32392478184f91e4d277e4ef8acea46b19dca0041d3936e074c524522f838a44f242ad0850fd21d943ef874f071a21549f39116a4531a8c6f0521d8a5e322290ac3f71265483600e90d0a3db0dfc94551bfa37e366a8dcd4d3234f4344941519f83ee17ca8b9c0c526612fae5e7852f17d5454644d8970a28b0134271511980a60a6a880c14b053123f601088fc9a4f051469350dd934613826f5c6510b0a41bc6f550c1826a05b2837d42d09c1156684287e90eca0ee42ac87f0a03f138426f94b923113e3e2988ae89e63122ca6d4be7a6b62f9a78ac1cd01b922ee45d85729db714fc9854d4387fa47b2694d433080245b2693c133006932e61a882e507892b5e576852b15ad2ad655a852d19c131de17f93fe9843441c91a9116983b36a42958d6e976b022409c9318943b14bc6b54a198a5e289a509d3bd271904ee10e813a8a2b14f428a8406901f136440749f1a7de3f7a037c36700dd0576339815c925729942998b4a90771a9490e432d8d623b6c358902d0d620cb43518de114391ac641d832d0d6224ac4f88a13153e43741cc86a52429284e3588a1493e31ac4546492b8d620cb45d08a8d142a27c4495911920de284c88781d3143244043a79228943305e46904a13958a443c2ae8dd8925742143f8892b0fbe1fa43a7876525aa467c0bc8cb72a6234824f8cba10d4648524efc5311a6527463a7819325a92636351856e9257317c54f8f3118ed1ac6358832d117f1a941bf921c8fc7007c26f46b197420cb43f1892b13be22fc3588cb914fe32d483c8a008d631ac44c690791bb22706689853b0a7e34524c6d203240204940a18a1713a226342ae93388d63063435848bf8fc6277c1968ba112561a8c6f08a010d46286445f89a92a36270490081250ade14dc4c689d0938327444e08a1303fe261c277934093bf0cb45d087e31256277c63b8a7f18e641e44f849df8d4637844f8492b990234ec49589df1a8641e450f49dfa03e1f7c3a78a1f25aa04e40bb81a520620e0c5ab90c1177d24ae3518de1143d1ac617a901f1cd2409ca8088a70fbe1fa4243874f0eca266c9ef9117053e1ac245fc6a3278e39a2431d4c70a151f8e5d0832d184e1f8c60f8a7f13be41e460e47e38d4637844ef432d865a34a49bf832d90c622fc86b87e3151a28541cc91510fbe1d3c96a8d27073245443ef874f25aa1cf417a832d0a5a065c1848bb48fc734ec6108bb907323e3c3f14863831a22fc431892b228a3c546888d09065b0e6417a866122a223546ec87df0fba18343a7874713364404196832b0376042c0f391729a2334442958d2a9e2b309c8d38389170a49bc58e82df23923c528d3cb85184e4544937864707561f7c58e8c230c0a1d3ca9f918aa28b0dfc69d8c2117722b0e1cc87e326923bca495cc7917ee2e4c640926f1656469c16f838923923bf2431c18d117e2e8443191510fbe1f743a7874712562b0c33082f525aa0dcc196832b02ee0a9c0db810b03ce45cc8a246b181de1ac28b9cdd925aa147c5da926f295145163308bbf212250f4092903116ad2b0e8a887df0e9e309c5c2926f1de6258458e812502ee40c2495d1510fba1d1c8128ba118fa23ac5fb8b931902317c1d5866112da4c4c6ec8e97288a1aec3059172917f48344d49145125622fc1cc8a14917f285456188bf237148569e38dd89587198433e87f10fbe1d3c96a851f10762b0a50acacf0a5a34aa495d20d135245145d0892b242a2e84917813f220637643ef874f25aa147c50a522f974248ba8dccdd90aaa46e48cf522f89c2139432a83ef0cc2440c92e87df0fd207ec3a7901d0eca0c8496a9445109e0e040c98a64a42b4854914c7df22a124ae49589951431349e56581791a4d48563a792d5159e330c0c99444a41b26a45465145a1ae2fdc330914518f147e616f90351d6d472635394a0a34f440c3ee90250bfa415463b940518e945160a188a109ca07ec8a2463f84c618fa8d2c7b12625459e167896a933b21444ce891c917f22fc6ec4f8f9f1e348a8a8c67f220619846134c098c32186c06e4ba1974230245d094d718bd2e865d0838b2646309a43dc87b23a9452e94c8dbc9a0714cc6814abf90762afa323c5770c8d420e8418acaa28b0fbc92e513f9136138255fcac30a562afa88cca9f0a6231da87dd0dd0a6614c468350dd958a14bc55f42238702138c45784d709aa088c1088034a1af2a7c2998c70a10714cc686502d9a1e14cc566501d955a14cc6594ff5900617da7dfc4e109ca1354200805703553e5685f94a09f1b40a49414f6d9a1e14ac6944d259a16))) (q (q (ReplayFast.packedGroup 6 0x8341ae836106f64dec0999511270d14e66c48daf0a72364a6cccd891b7d360e6c18dc52a4614e46cc4d3186ba4184433836126464e02687c5fd0535341e8b683df1a51136e01884da8b0b45b4099925507be4b1a1b0c35d06c23a7c2c2837b24be4d9c2f182f711fa0d82194cee11f820ca47bf458586ba161474f83608c934f2420e86490a1916162c2936706ba219c70285e28b0b219c1ae836106f6341c20c85851c9e0bec17c93869a0f0dec433836106ba1614727867306be4b8a64ac48d0985292e7fb84351fdd0f1e52583c7085610d47f84a4b9fda38bc2178fea901f160c407480591ba2012515c4631a0d203e75e880f0069286e90b92c51c05284696194f891fb160c727464981b20a5231ac1712599129e69f8d0f094e34c21b0c35d06c116f650d8a11094e285a190c65509aa349c19043c79c62109c719436186be0dec1e3804f01824dec270813306c200cc17c864886c30d7c1bd83c7009e031417280c1078a01f40638f8b07620dec1af83c7009e0b94060937b06c2137c1fc936705ee23f42f143c786f620ec1e34567a75202741ee8f8a878f0d7c1bd8f912752159ca5683c7192a21b4830832310ce195432782f925da4be44a585e31456506434583cf065a178ca56824d0b7a186431a85731472151c512933f201928ae2fe82df23aa16de2db8260878f219c9bd84e106f63e449d482170ace087c433820d1f160f749bd85e304aa52b418a85af23aa17dc83483c68acf53b412a83608827104c2b34a259456292c2528a249c23412c7084ff5a09649947014e0f9c1e382a7c8c4df10ce4dea51cca3924053e2e49894049457128c2558a2a94734ba451c4d479b8652f42558d46894312849f64eb78bfa3ada772c4c3091e262c0678ff49c2349942fb45679faa159c7144e0f9ef610bc7bf4e0da93617c22f9c5f10be60274401436186f60d8480346b581c61ad213dcf611cfa09ec7b84d139f8a3b941948f828187030c68947d18fa2130a46bc8d70add16e62dc91c1209a536a689ce0d1c2127064e08d132a3a34ca706ce0d084e383a061c0c3086a10bc7c540c381863e4298bc0e903b94bfe246856e809f013c0458145064543e635390f8802b005497f93171c4d28e652685131471104e2098e27085a388a209c431082538169bd8e0527d6137a11ac1e3286208d26e1d3431b85161e29e8fd68b0b194c2c28587280b349c18e53eda7da3f2aa00c4a31ae94ffe25f8fde9b87362c6e1853f29654d0e9a194b729654bfe97f84271c4143c606d90f0a7df0734a5180db07614fb6714842b1fa94fae2cd92f920c115fe2bf8929255d43b669e8dd117024ecc6b94d57a1da19fa568cd450a5a2b42058d1c301624d742b648a19142355c2948d609e4f3c9c56c53e795d62b5656a85310a5a354a5adc517146929ae5ad853314d52d6e533852d16b537de9f385331bed4f9e642852d15414aa609c92a8a7c354b49f0910ca75f07ec1414d03a0f2340a97bd10717f5483e0fd896c925f0e6474b42998136025c14c42978c02026c04b946d052d22be9f588af07fe24ba575c5330a5614bc575499193224bda6fbc52b1545264629993ae844b37dc1128991241e4fac1ff89309a07340c9cdc68d1bc14aa61c281ab01564aa483b4d038272069491d939a9463538428b8a210a5628c25b3cd03158129a65b3852d14d12b16683853315894f7e5108517142127564ea852b13a527de4f9852b13ed4b46900812521212a2e9ef8a8aa4ef4b4493b53e38956357a936c2e10c021a1a4d9d2e724d926be4d9852f135d40d64d8852b135d26b64fb852d135924b649690708d0f0a4c14d90172069066e0cd8686a7bf14cc6054ad595aa2b4a7c9c601070248124c8c381253a26440a288ae936b26d47c98a06a7a70f9420f51cf81e6550227bc66509ed3ffe0708ffea18f03c486341db81e2076a782c0e9239d3a167428f04842b3a1410a411b8a8a15b2086c3370235005e0868016a77b53242f853bb88ea51da9dcc36d02e1430e03490c287cf12641f345418376150287fc03921fd4ede1a89486a36f03bca424e45836a46da157c1211c89001e1578006a18f11dc86341db836a076a995c5fd265526466fb89909f7f04942bcc3851f7d0fc61f885790b1d4ece252901aa75f14b45e153ab87f224c29adc65509ae1354492831ea3d34d6c26f4a058a2e281255ed5371579375e0478dd690273a14409932323d14ea610e805b06454e1e693892506454dfe1679116a6f70d741bd865509ae4d8e26a8648a6b70ff41fb8d27227d4d3e9f881132505478609c9030948f48ac8f04a199432291a99cc37f06ce4dea99bc16115fa135c27041c982e64cdc0e44ad795ae35562998d5495ab14a456a4b019ad614cc580521da43a2f1a037c37d05be01ba99bc175022205ca554c5331551088e11183fd07ee085c4975331a37e24ca7acc89b1eb2051c01a83f71b793d667ac84e0a37f0fdc4a74f59aa22268a62dcf59237d1ba629286e896932d2462d4d89a96a14ec6c44415a0f21052782c14307063c1418e932387fa0fdc4985319827205d25b2cb650a5e2dda549cca30a5e324220ac673082a134c54952e38caa0bec8d84a8fa5c62a3a549d4f324012a3e547852f15252286295852f1b3908560a193eb1142138426b821486630d9c19846b18cf6) (ReplayFast.packedGroup 6 0xc561ae804f07060c8c1f7893101660fec18a917522ba44cc5478561273105260a4829510060364508432392620c8c059804f0d1e1a3426f865109aa15cc25a94d529f117960a28160864724c4191834885f3013c1c0868f06ba0be21a4c34909c6083410e81148647013c1ae83a9070645b409f84a706450b062f282c0929f162c2f249318b9e02ca1f3c145129d0be618f865305f20b0651693db058105fe50683e71c6502ce059821f009e0c640bf868d0bc6107e94484e0816702cc498817f083e013c34686890c961a3434785730ade123481e94f8883f24c4027868d083e013c2848930941b3fac71784311fdd26f69da8eb885830b04a4982608a131a34347850909bd24c649889bc93fb0ffc9d54995a93608f40fc493182fe02cc02783810d1e0d74a5685e31d460ffc1fc8931063e26545258d26937b05fc46585e2932b1a3409f890086930d2418f417f8b8a05fa1f3c437085238c2143c5832a6649842fa417f809e05fc34791a104834d6c270417f809e1a3c1c0831306320d748d08995028a0a1c1d4817f0482007c7dd4241809e1a3c8d0899506ba276a0bfc04f0d1e46844ca8319028a0e04189828704820d742e689bd065a0e0c57e85830752276c872864d10f626cc1f38ee9085205fa4dbc9b707320e4c63049b797f20e3460542878b06468444d85af0be20ae413993d9018e4dba059c04f070202cc10f821d041a0c643478287112226be08a84e29123100494c894b0b1220b2143c21f043a083418c868f2342160c6de9299129617d4a998286883f224418f40b3809e0e0405985cd0d1e107c18f86550ca60be451680db1422138a20fc04f06260d743478383070202cc2eb85cd135e129c1d490fb028a04fc25f89b70066162c00f841f078e094404581f9018e03242f5846103ed26de0998145027e179456e8a2d018e036c0458a11078d179640185e5013617ca4d7c04f01661a348b544a795564574899853117f902ce0599471063d02ce059835d027e26ba059c9fd136e12fc1ae804f07520e041c1868f027e05142f1949728b60fe469380b31f82129c8098a5c8167178c50d94970afa02cc25f83a91496022c12e8251018a17ac910807d141a289428c8ff11f0e3fec2d18a48949707cc5084a0da75a285a0f9c0db0192383417581f304c127f602789bd862623f24dbc35d027e276a40dc9b703550b062f5881b1a620b0413049b9835606944dbd0d1018a40a2480d3c10ae523a606d8f5c9197087ca4b4831994633c41c58c50905b53e406d8a2c8bd7031c064861c8bcb200c2f585e5019a3812027c9a9009d209e2c4845e90370adc175480f84b238da29cc5391b3120366548dcb19ea373c9c88dc68fe7404c2534567a92e17ec4a59418809f013c09f88e8863b297452c942b14a90c564ed83a90acd058644d91e8822b1944751889a809f013c08a820d043a058418e830300460c522b3c9b51e750c6e62d911e862b46fc69341618caa0c542704115809e0c6c94e86550c9e0be40b0811509be47a406580cf28ce15bc2b98551088246c20b0c31b05f21954027835d022a137c8f480c1019a12e42e784511a610456027831b27022504991407da7423da47488f891f56232c3f9404f822a058402780fd0ada032403e80c50182096418d929d0caa193c26f92ed2362154217dcdf72a720e2c4d9416182c20d741d4809913b6206c4068f0f1059058608a8567042e058434f94ea82c30d7408a85671f264a3c91286550c9e051426f92ed29e6085c0b082f905f6252c32982ed065a276c1d485fd277a17bc1318605104e15b429b880f141a27f488a8a60901f54a44074827a3ba4c444b98d0e901f185c28b93f327be28ec25287ca8acf159c47446878bea1a2c2b746179fee38d42178ff28acf0454099861709be0514343840107ba0f8400f85672996203c34f8418901f178c20c868b0bea54cc13944198ae615bc9ae84188d0f4be48f346178caa4d8a2b3c1151bea4b6ca6585e288334c4426180db04e63b9208ac11507db209c41841618caa4be426f4115822a0fb40b04417949638d21f6c2170b9249b20b0c115244a195417c928f028a3e2c10b864f06ba0ea417d86530bfa0fb40b08547135e17344ed933f0d0e384425f824d25be344c4f243eda9e60f8c20b841929f1062620e92c5242e036c8cf4115822a09640c442e99ed629520c4c1890bf2484c1ae89af03120454106821d1f16162422f8567016608342c4845f07c60d7410f94cd065a17e4018821d11360fb406382e904e6040431585f287db0ea44ed83ec88bf17e430b85ee87db16241f6845f078d19b64a5861727ad117e22f84c083130454106821d1f16226c407821d043e0d740188901075200c42c481fb062a195c0c48547135e19b44ed933f1e463d444de89b9136a41d40c989b6935f0ea451c89db1c21203e1ae8115041a087410f8f8b0062203c480c0b313b60ea40c48901135d203e7c5858911360c5440786570cde178a719ce3508563fca708c547267e3ff2698c2eb289104561ae83a913b60454191c547267e3f1208ac323028a0c6c3278655022a46c4976916c95bb10849e88e10945b09cc70649bb95ba14b46ad437b937614cc516435d86ba34c41bd88e89b8b151c6e24d059d463412702c5890be6413430e4dc59b063f92698c8671a62)) (q (ReplayFast.packedGroup 6 0xd94097419782ba01f41ae85f924822af403e815d06ba17e49208a8b06ba01f40ae85f92482074c10092d5032e2ac428f8dd8832f0d74027807d02ba17e40e9820125aa0ea40c9819729960c5c75242018cb643f20e9d241153905761ae815d009e0d941b18201149a08040278363149e0d74027836300fa074c65782630402085410b865b13ca43f480c4217809e0d8c4fc421599e2319c608865b21fa266a100c04f06ca08040e9807d195e098c027836506ba0d8c10a8519065a177c03e4215999215648f9885f13fd05760ae820590622ff4a3f415d82ba14bc4db42018a5e14a46ad41d39352013c1b2835d00fa0d8c2ef85c922ea4c1c0e9867f0fbe1fa48ae8df7151e2284535874f0eca213c86d41d3936a0ba460989e724ae2ad20a4c94b09bd04be6688533157501f6027836506c604bc52e812f009e0d8c52f835d009e01f42e293070cfe1f7c3a7812f06c6282c18783ab0c0a07a413189fb203227a2097c04f06ca0d8c0e98a6106ba013c1b281d3271e0ea403e85d90b8a232c2be85fb03b2097c127825b28b60d8c10083ff13fa0524112812f059e4cf41db8f751c2a3ea43b180ed085e1af40039320825f2dfc303812e84034e3c6608cfb0c0e3a5c3fc86bd251a33420e9c1d304020d74027836500fa1714983867f0fd21d94a2d857d0bf61764465836307fe27f40a4822507d9074e100835d009e0d9403e85c5043e17644658363042a4c1c33f87e90eca1f7481287e50d7a516c2be85fb07fe27f40a48225115e1a341028b1b1bb23a5c88785370ade074a102c2cf2642445c9b08607180105260ec831702660522100c35d00fa0854a9c414989ba052432b86910cf21aa42858543142104be4f585a50ff21af499089ca80fb0a5403e835d009e0d9410b812f084a0c0c100820513522c1a102c52d1b6108069c782051962374c4d58dcf1706269c6808c5d0aee0b3c99e866b0e9a0edc132875f0f6a1d3ca74922d26064b541eb820108d6043c3554205a71e0b0411183110626198c3038e970aee41d43fa87f70ff21f2c3da87af0d7a4c0c2d485a72642012423581e300da08143888770862731645bf82f5059e445c970875f0e9e0dd428f8dac862332b459c86071d2e13249904223901a32a41118b7a858333ec67a8c19168e31b43038e9720ea0bd43fa87f90e9e1af494883728447459c3fd4217852a01f402782c1025f085c1c085fd253a04bc1118311028a17944018ec104de2652160c295260e0d74027836306260b0452f835d009e0a54983836306260b04505830f064242bc86d81eb221e1f7c3f483ef0e9e1d9497783b701de1ccc4fd899b06ee064c54b42c1809e0d8c1ae867f0fbe1f943ee87e90f6a1af4812876506460b042bb858f07de4bbc55e83ed93b60edc16789cc8583304c160432386ba4a9474b8c1303d611ac4db432193522c02189d3071692295c189867f0fd21d941db82cf13910c4e4d49538861f0e341c98c02858333dc9678b7c82c308340b042958b9e01f2120c3f71a4d01f6027836500fa178a0ecd21722ee17ba03ec04f04be26a403e417f9ada369a03ec04f049e095c03e920103b21384272868f07021934328801f10f6186c30c82732586468a03ec04f049e095c03e836306ca0d7418883171bd64b6c19683a905820a54019801f03f2137c131864d04824e3c0bf85b528b221ec3458572848309044d98df710be54e2160c09b013a032c06785510d0d0a560a2929d0642349c1f385af07ba17bc34585fd08310906a94867f0fbe1d3c28b8a3b13c6266c4fa407d809e0d942f1804f04be013c1b1836506ba01f41878383075223f451c84a71c2101f6027825706ba0d941b189a900f90576549852f19a60e2c619407da53a12fc1d4832d00fa007ca2f832102ba28e425384e120de185c18885b880fb0cb41d484bf105a129c20b404f80fa0c8c0274189a42e0624059c033104d01f6059804f027e174c120813f09c9013e05985df00fa013c05985d30483517c120407d89ca013e05985df01661774027868d01660b0403e85d307da0c4c1c0801f0266016c4a582950cf24cd214ad447052a1614325845e87db013c1c0807d0166007c1f6813300b6349c1e3c94b104d01f603e804f0166177c34689010582013c284835d0d1e0e0c05985df0ba60cb41d4838105f6137c0bf84d5031101f602780b30bbe1774416835d06320e0c0a283a9070218b49c783c70d6e094412e808b018a488403e43c786ba02cc2ee804f0c5a4e3c2ef882d0632174c196814502660b041d483810d1e0fb440183c6905b45b451c462d86ba02cc2ee804f0ba6177c19683830d1a1a3c8bf862d2782097431e8605094e4284899462d86ba013c05985dd0632174c2ef832d22fe051409982c107520e0434783ed100618b41e3c82d0be617bc15c921704c218e41e3482d8c56105a316c14502660d7402783ed10060b0405985dd0632174c2ef832d22fe4da43f287a9260e0e043478b49182615dc31685f30bde0ae490b82610c720052316c6050c5a51542d4456180a2022a160c5c9016702cc1608323811204fc0ba43159302253c41642c1864602cc1fe8931009e0b0418c820d05f3045427042c1864602cc1fe893106ba013c346831524b20e0434782f90266253c52582c0862b02cc2f0831485f30c8c059845105f1) (ReplayFast.packedGroup 6 0xb1416f8e0d2386091c77f9282848f19a433e87e50d7a2bec313830f048e277a17cc12306a215f4a4b945b0bf60c541bf82f90bf6174c2be94971422036c70680d901923bfc14a907b1c710c56091857d292e0fe4a2d83ff12524abc2e9821f07f644cc187c30f15f6181c450430f8cd219f43f286bd080e370c4e0862301aa351a17dc5471fca3f547ef8e29085e270215ccb0516122b3c5748adf094a102c21d421f8bf617142e982b9292d07d610f907925f6275a091c123061e49da091d497024607d4a2d831485f30584189423da6b249ea0fac2f9292e15f42fd86610246174c33f82fb127a171411e8125142207d412f80db0192036496c91c31dfe068a17cc12305f2525c2be85fb0b8a08f450881f504be036c06480d925b23bfc8e19282861f0c3c091945b292e0c562be81d383a60c4e75392ac861f048c2fd90390afa525c2e980230cf6171411e8a1101b603241758d0306de38e217dc6610cfe1f7481287e50d7a1f7c3a780230bb2171418982fb061e2ebc58b8bcf27662efa189cbf5061e2e7a188ccfd19a6330c9d18cdc861f23542cb899a85f72e8c5ce85a517210be62fd89ee85d3180c82a42c195a2145c55f424789560b0211ec5fb0afa405c123823d1c190b0669984a51acd048e9f385d3292e048c2e285fb05730fe42be8a110572380c81e87ab240d0ae6247849b240d093e15183b50e6d09061378ec123261864230421f843e1464720421f97a6145c5db42079fbe3f742328206824717142e9812283eb284412f80db03ea3832091d4970afa17ec983867f0fbe1d3c50880db1c1a098c091421da706406a103c25104ba3e047d281e3040d085e0f1943100c10836946892b264240720e9c26f2655065e0aa91f4830b42f40f4416184de4ef20a2d0ad21a63b1209dc185239a1432097c58310f501f633082f510b5008e03e834d05ee04bc01141338356065c0d241158182022a011c9a90045013e25293e28047074c08a8023026617848ec916d009e134c2708241041a177c09d413383a6013c08a8677297e0bdc10f8d06822b04542ef81d3009e087409f814502660d741278803022a058409f813303a6013ca5f821f05ee0d748de868f042d08760e9804f23fe083410e82f884bf28b406d8a10822b074c027835d05ee097c099813f028a093c40182b9287e195c11f81148573074c02794bf043e0ae412f814506ba04fc099824f100619343f1866d09bd0ae612f814506ba074c027813f0266093c40194bf043e0bdc160820d022a0ae432b42c1809e0bdca5f91bd0d1e0a5450982b98ce2178a14ac23f048628b212fc1d3009e52fc10f908b23fe1a3c106821d0692097c4484265937614cc5794023804652fc03e425b944a16f2011c0230b8a008c03e821f843e0d348ff813f043e0d348ff925f119617642be805b0ba6516c347835d07f2349c50880c9011607ca111c03b20b9048e4d98df7203254e2011c1230b92008c106821d00fa074c53682950572099409185f905ee0d74160818904be26bc18c8133240a4ba455f825b101e181499682230be50b0603e81d306ba008c106821d022a0a5415c826505f204cc127824109bd0ae610e820d05ee0d7433b8d05068a0d042c4815928c6249214ac24900450996011821d041a04fc17c425f88024a641e342258a8e13e2011c07d03a647fc17b8303044a051409992af0046200a112c07d03a647fc099814506ba0894127880305ee048c12f8033047e50fc32684df0bbe100212fc07d03a647fc099814506ba089412788030246045401a86c108bd096e334867b0cfa1f748128aa523f654e41c6869a844b074c03e813f23fd048e0e9807d05ee04bc33d81d300fa048c26984e10266051453682f7255e253c401868b128215bc2b98537093a4a04731413b89a61384099814505ee46f4347894f255d048e09d807d05ee074c1ae8225024600a4065946304920d1a091c225043a0834091813b1136138426f82411461093e06594631d46057c1a1422580fa46f434781d323fe04cc0a2813b05ee0d744a78217842e08fca1f81f90c9a137c50880d9044747d41a34217828a04cc4a78ea307ce0904448413b80fa074c17b813b027e422c18f868f041a1394270865109ae4d6c4a5809b0be9054e83a8f990779048e03e82f703a6048c097c675048a160c32b943f027e422c9ad868f2341048e0e9807d044608341ae821d03f629b417b812302a604cc09792af1006030406694632a720bac9d0412faa7219a433e87dd204a1f9435e87df0f6a04bc10b8b02825f1654916930914d604bc7934153824607ec53689af07de4804334867d0fbe1f943ee87b50d7a40942ca8b03042e2ad2091c11514da0bdc09f908b0d1e26bc18a81530246061c06b81c5068628b210bca51042e294a111c07d237a1a3c0e991ff0266051453682f706ba253c95786690cfa1f9435e894f261254e453593212036181424e85f30bde0ae4211877e842f4e4430393211665085624d94f88403181c99041d3869a01f20cbc0571035057617a838b114d04be235901a80fb01f42e9835d025e01f40ae85f924820bea097c15d00fa04bc1c194ca825f013c1b1836506f601f40ae85f9248226cc027836300fa057409785f9248217244d69035145242bc3ef89d1288904be0ae807d0bf249040cb835d009e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196c1b2858d052615e409281391de627e20fac36513ae2ed40fa4375804a440c3ee87470fbe1d3c18c827506ea0e0c61683e7190d0e0e1c1802506320f1c1de43e78732191c8d2918a878f440c3f286bd0fbe1e2c3da865b07660d940c6858d0bfa0a4c35883f3254612949468ebf0aea22dc302860d0fda54342f7429390ce0d9414981fb0432082c92e83ef078d0a4e1b285fd10ce0b7c1bf8eb7052602ac1379215078f226c33d84e322da04c440183010cae4d1c33c43bda57e358a1bac02507060c6413a8be91716440c3ee87470fbe1d3c32d8b9907320bd41ba43878a7614bc5e14319804a08f65e2943d047900961b286a706320b7c8e48387004a15ba1c3c31905be0e0c1b291c921e20e1c0e683b1018e130c482431986ca0c64172831f0582071c48e431986320d9435391c90ade24140e684bb032d0c661c1831907790b0618f82c120510ef61b2838323920e1c0e683b1018e065a1c3d0f10d4e481c43787d0870722fc1b2437b8aee1a021bcd03716190dd64cd895d0f620caa1b2c02313220d4e90781d283f3098c1ba41d382de2b5c01181d303f22b7c2968d5c83f3074c0fc852d22061fa43b287df0e9e1cf41a3953913224f8464241f9a2061f7481287df0f6a196c1a38aaf14f60d4c2fe8aa103f251042c7435386a629ea0e9c02313220d940e985330a5637dc3238af515de3bd41c6826307560dd630294428643160c4b841f99dea0e3431f41d383a650f4299832114e5074e1b28347070e0dd40fc865b0a660e3488d81d3262a532c54143758a6629da1b2c3472a710d8e302928c86bb50443239502868f0d1c1d9837915a90d4ea1e8a66869b15dc93a42bf8d4e45b4a23943324020fdc0a3802902220afc45d434782de2b5c1a39389287a29aa1a3c02313210c8688187df14d6514c4c840258d4e07342b9941d096a009212fc5fb04bd005e0328016862303c482242b987aa4eea12fc0db2a7909061f78dbc843f49fc92441f98a662a1a0e9ca630a662c3a0cbc321063d021625d8085020106161fc82410af505be2e281238bb2061410f867b03a6174c3548123004617eca2d94970afa07cc0b783ff07f2065c9748933005e28445e280c901b2470c81481a3024a34da0cbd49707fe516c09183f91252087c33d81d3030a174c354816f0afa17ec14a835720ee24cc9d282d9032e07e2106c0b10355074ea4b857d28b606140e9857d0ba6525c2fd820d005e097a106c1850ba6525c09181f30afa17ec1ff8a110162036481481a70d1a081e97f857283e7516ca4b8e4906810616091857d28b6525c1fc83ff12524abc334821f0ba619fc3f286bd07f606140f99385069243741a98d41142a145c6a88517094a406c5b541f3830a048c2be945b292e0fe41ff8929255e0fec518821f00460614091857d28b6525c1fc83ff12524abc33485d30cfe1f9435e83fb21ba08fc96c8263132207cc77a8df683e7407428b834c830b048c2be945b292e0fe41ff8929255e19a42e983fb07de061415c81f306a6437418841f3843e525c1f783fb024615f4a2d83f907fe24a495785d30cd219fc3f28783030a083435e85fb03b2163441c90ed068e43741ab8375047e4b647468f811ece168c1388fe70c3a17b40f9848f040d0d1e33482b9062314cc517420d862233fa0c2c1230afa516ca4b83f907fe24a49578669043e174c33f87e90eca1f7481287df0e9e1cf41fd83ef004608341a990dd030a28041a3835d06c631c49c88d0a86c719fc3ee90250a664a149c88a9e86bb31f49f08aca868f2ef45c993911775061633f87e90eca1f7481287df0e9e1cf40c28a03068e0d746458bc927c22b621aed39113e50d1e6468bcb27c22b6a0c2c3470cfe1f943c187df0e9e0d741b18533154e06145404363a7462764554818585e206121aeca0b274628221a3c67f0fba40943f286bd146e0d1c80e8c73272234621a3c34d068e129429992b115c90d4e11f85b0841b048c2be945b292e0fe41ff8929255e19a410f85d30cfe1f7481287e50d7a1e0c1fd83ef00460d4c106835d06c60d941bd838310aa0804646438396c24e44596437586ae3f521b2c67f0fba1e6c1b1840b09ee331a1b1cb5f19162f2442a8ccc86bb087c011835d06c60d941ba88550a662a9a1b2d3a306ca2154554420d8cfe1f9435e8383041a34345a582011a15083633f87e50d7a420c106860725090e0e65f8cb3197a181c106437b961e2f2c1008bc886eb14cc53743658a6629c21b1c53315064e8c540435d957214cc9d18ab686a719a433f87e50d7a0d4c5a68d1b1a32080465a43538cd219fc3f286bd069a0d4c6a68b590402352a1a9ca690a664ecc573434d99b633646ed8cc4869328ec28b8a1e868f352c9c88c82830b4e7c1c6826303090d161bf8353079d0d061ff83f90afd0cce0a081aa86470c7c1d28321a17e0b0690682c0863f0dfc8dc4319923a241407f8c94862f09349ce43158a9e4f7424d863c861f44e448242f9a40250cc26994b9246a051a160d34f1f19091e1a88261066605b210fc1230afa087ca4b83f907fe516c494824707f64abc97485fb05820dfc83b89330272135c0b089b88583087c091857d292e0fe41ff945b1252091c1fd92af15d60b02123c5c5024615f4a4b83f928b60ffc49492af07f6087c2fd85d314220be406d80c901b2) (ReplayFast.packedGroup 6 0x246c65a86511a3a0cb433f939324de1f7c3f281fb169a0d443a786bd06fa0e6c68d90d5298a133a1cdced90c0e188c1d5839b2555194663982f10c2a346497881ff299e2d3231fd453106918562e686148c5b008c5d946159a3e185468d863f04ea18b4302891f1236347432d92ab07563a8433f82a303821f9435e86230ca2399230ac6150c5919461c68c728c7f2d340118bb30b8a345c68f926f0b9a3472316c5cd1a3a008c5d9862d169a1714a1e8d168c7b07ec0b7462d8bfa17142e68d1d0d6219d4122812e822b006c08a461b8eca1d143ab93e08c3319fc881865d1a79185e9fc8ba4844f089c10980348b0b168c24292d68a1b01a404a847d0dbd13e61508780896f04441ef8ac68267138427284d70265129e27e87da890707b4011822a8847108c767425fa326097c93043ff92d61f521f6c139273606aa147cead0f7907be27f850703dd015602a8e070d720a3c82043c188da411c8b743838b6a4992072c0e526c90d1e1249496864711d423187d2863b1bc43ba84f50906277470042e9807a01dca0580e91e5d0b666238828854f031c8d44273937e273c503926f141d096e50f8a5b081628ea121c9c1054d089612192e90a8e0892121c2430bba28e46e242438a8e12fc12d933f1fc1061e247861c80b30d4401380590472427c1a88027030e016411c85c50246166c26f423f843647e202cc0270bb2009c1228059030f009c1a8818705d20c8c2c28026830f175c1a88a390ba6105c9ff40598492048a013c35100b21a9c013899d030e08fc11c906f028e044419f83a304e508fe02c802704861a9c11f8273874a22ea11fc351133a061c35391e3047e0fb42f0834704c9061e27084e50c9a135c1fe83831eb101661a8802700b2061c11c90e6830f094402cc0270b9e061c013827306a208e42708059074a0f049f3405986a20b9416f833f22b6044402c837f02824d5a153ce2b1e8a3e0c7f48fd701d2001a02cc5e122ea051c02c834684e709340c3c0270bc20d440c385df04c207ec8a783a5071208e4270812501a20c942a3831d1f4e19a433f8ec917a108e632684a6830f08fc013818704724f9a11dd43d17d5061e8a78351074a061c1bf81a509f213820c3c3510766061c153423982824cc2013c2390476009c35383a311ae15ca11cc3510472009c353823b074a09cc1df924484e70d4435392270cea0e0c122826104562bdc00e805904e508e611d802706aa0e941d1835104721a9c1e785e320da12da139c15f05b2138a11dc0270d4e0d541a883c505ce0b742b9856f11a6072ca8585e284730b9c2f141899ef6120c7c1402786aa0d441d98a39004e06341bf8189074a08e42f1859f0cea09141c1823b259a06ac0a0808b05ca0964a01423b86a23d0c1398f811c5208ec07482df27b2256c7cf84730fd509ce0d881af1dc6456c78e423b86fe0c9428687b884730dfc1a891f683130d4430b90d50bc5009e1aa8a3906a20ecc1928027259a3a341ff83a3074a3d0c07181890b3e19d412283831f0208ec13a82df1f4a0a8411c423b86a20ecc19282731f3e08ec38b8735281e38fa0c4ca391e864b3474683b30bc61a941738e13079e0c547f281b51f4a06247ea80690906094412c8f811ece0a8437043ff86a228e430b85e305ce0f12013c35514720d4401385e30d4a0b9c1e283a5079e0c54112d33f1fc9009e1a883250cea09141c18617074a08947cf90690b060b7c01387b8844b185c1d28351048a3e047148325215a43143618f4327ee3acc1ff80d12442051c02982248c2f0d441228f810cea0e0c2cf83b3064a3f0ca8583c52852456c16f93d90e323c748938f9e83cf019c0f345f3811608bc8a242a78a8e4cfc7158f451e3e44bc75a41e783ce0a9c390450da2b614322f2c4df07f2268a2dec6511d4e226a264c4c9122916e610d81f28b63124c2b844b781ba12dc4028eba8b3b09642ce45a78ce2544a2c2c5d704c915fe2fd90388af74a942ab8ece8ab3132454245439a7614ec69144a3894635aa286c0d1034908369cd820c8a1314c48bd44f9a05e048227bd023019e0334065854d27f913262699209180912ee7db922c879f1a2c34783ce880f0bf420343c186fe0b7c17283c1024242fc0898d4325e906a60a081a909c50f0616f82e5236a0f0215fc023057e4804a1983ff028d0e6e1cd839d1cc912d61bf83a507910ab617e823f03de49e415643238d4e52bca8c8322857f267415f82f8894f194432a8a1288bf41bc99843ff85fe04441ff443b894a4cea211d0eb2605106634785f080e337f47388f2b1e9201c47a944178fe63704a008d3e880f082c58543ff848a433a1f6c05904550f9e17e90988797196c7d843c7a9ce1f3a1ded44b00d90e1e2fe923120ee0ff4328816111350cce0558332847308e416a408181364baa02fc0ab043202041fe814100bd0e0e01782fd047e4e32106d231027241e41fe820c863f1fd418cc73d0e9e07d210ac2150bdd00960118024832f2474482848d09760c7c0e3819706310dd6352951a8633256c1e5429386fe0d9c1e741f5a21a4d244b04025804a47ec18c827506ca16340fa83750a321ac45da852f13a6278414989f286eb0c641ba827503ea14bc2948c2b052632121bac1f50a5e2e1c5ca83871cd10a4e88187dd0e8e1f7c3a783e683eb0c64012837503ea)) (q (ReplayFast.packedGroup 6 0x64409d8f1082af36b42958d7082ab03a48be413585b2215a091d03f02e2045681f813923b9032e025828d1c0e410205ac48d1e2901c604991ac800f001c16f8070800f032c1b382e7000e1094209848d016a52bc925400786ce0b941738007091a02d4a5784c4816b214446d4007816a001c1b3825d1bf502d60038367016a097471180cb90a2045205ac00701960d9c17282dd05ce048c05a810184ba38b42d1824d1c1502d617382dd05ca0d9c06581010246100c003818d0766103c3bd877d0e0e42c405a81350aca38a42b2824b04a61dfa09ace271fc6092c1298f7f25a63d92091c12311ba025c6d04123a466126c1bf83c90d16468460491a3038e4a0ca69926a822b0d9c16f82e5092e04544ad4101800e032c1b382df1c4a01c68a991ec800f032c1b3818d0766040489486c90e0e001c05a80711fb615947ee407186ce048c08091290d921c1c1d9818d000e02d42a981d5035e06cc36286d10d8643143ba807105be04d441584e70a8d04d62a9807306ce04d40aa83250a9e125c7de8f1706760cf46fc93cf1ef642b47cd41358a0a3f4c039818d24a2159474a93cb1e49001e1b380cb1e7e0d9c091810122521b14368818d026a494400381570936256c04b8e6e82af0d9c7a34007831a0d9c091810122521b14368813524a2001c79e8e6f092e025c4ad400786ce001c1268f2882ab466c99c413586ce3d02038c07306ce0b7c172816d026a01c407480e101da434473b407186ce01cc0b681230196063417291290d8a1b44038815502ae02640cf895b11ba057c24b8f3f030e49447a041879ce6001c1268e6a82af055403891290d8a1b4436180cb031a0b7c16e8187286e36840ca81f30372055a0f9cf0d24a239820dcc15f00c606dc8ef82ab03ee3ccc9288e6c832b0d9c79f418786ce01cc0b6813505be0b948684155a2521b243838367031a0ecc0ea947b035e3b0c89486c90e0e06341d9947b00e21b14368836700e605b409180cb05ca02640cf895b11ba125c76f81551cbe396c003824d1cad055601b80a308ca3b82038d1290d921c1c36286d106ce01cc0b68123019606341d994af0a9a125c24d81550372067c038947b0366396477592511dd901c603881bd1d96055e76692511ca901c6039824d00e105561b38123295e153424d849708e644a436487070d8a1b44361876700e605b4065818d076607540aa819f02be055c7a58f491e9a39c41ec846508b9057e7ad8e7b006e493c7af415780c60ac486691df1ce905561b382e500e605b409a82df234d048e039836705be0b9408ac1c7039643048d3410181d203b47a040cb86fe0b7c172809d0926256c0e391b880d7032c2dc806a819701ac2e985d90b8a086c2eb801b06a212fc08a406b8bb2516c01180cb00b2392403540cb8bae006c1a880cb0ba6171408085fb05fa16041389305041e048c0c381158a8e0452091c5471c0640f408ac123082d04062e985c50bf615f451683a327b63dba065c5fb0afa0d442e993a707ce1714516406ba8b61764011805903e6494c011945b00b2171472485fb0afa516c33b8351004600cc01084d9264e01ac19c823f0ace166c4cc84e280d700842e9945b09b619dc1a880cb006601ac3d6833f07b60d1a065c03512524db2035c3a30bf615f41a88033264e28b419a823e805b041c292854080370d4401180cb003601644ce82be8037032c03586a70046006c014802d10a2516c0a3810102aa04542ef88b30802377a0aac37d28dd0456353806b10a2516c00d8023019600a40a38101013a026c01583a3045604543f385f6822b033c1a8861d0b9e04542db4101812e02641a8802305ce0b7c1df819510e621e44268847110207fc937886910fa173443a40cb80d60e24011902300de032ca2d802b003608ac42881d311f6227c43e897720e6231a065c06f00d60e941d186a706a205540658345079e467c0ab857111ba020c080909d224a091a0abd19f091e037404184bd0bd60a1c2db41558d4e15cc0aa806b067a0cdc1f594d482ab01ac1d280cb06a21a9c1a2806f0746055484d898a82ab15c424980dd01060404892816c819701ac1a883bf11c101ae35383511972478c0ab80cb00d63dbc34782e705ba057c14a815512b60c5c8cf898b0b610c5e4b9856a82bf026c04e83170be9032e1a8802300b200a4065815f0686542c751415782ae15ea14ac3511eaa0d0ca85829482af0d440ab93b702e515ee1a894af057d105e6c184171fc114d60e688f88657199c195874920fd1486269866f22da13841fc864929e50426084862c873718f487741098212345c2e981091a2e175c5b38d1b1a3e347430a8d1922061f7481287e50d7a181c1d58389230a0e6c65a925b0af60b148e48d1487370e6c68f44d1843605ba1cdcc730c2a46140848d1705e20e341cd8ed10d2e07ec3fa87fb0e9e1d9430d939f222e2b0413182c504ee2d3430188488737042468b86151a3218143038d1b03d2098c2e88ef51a39042630a8d191a3e4614639839b0212194468d4109871a0bc42bb8e971f5e54243fa87fb0ac61ed439e874f0fb2186c2c7910d2a5a04241eb846b0a42134429a46519236247c30a8d191a3e4614639839b099e177468e44cf871a2a6477a943d0756376435d80ef036a0aac3038fb8873731cc17886150b1a347c8c28d19123e) (ReplayFast.packedGroup 6 0x1e3c3bc86d11be23aac0b68009081a139c2788ed302ce03420b6c0f51cfa0394794406d9e5203d473e80c700323dfc2368043218e1e443b6806c82bf504c7be40e581be03146f881f701450296273882a801f3ca407b8f7301ea382c00c8f7f1ef611dc03480c701be00f48e980770b3e1b0c36686c70ece1d6c007861f0c423e148ca8f770366520ca44822b1ee1003e00c8f7f0eea46742738f2901ee3dcc23b8069018e037c25784b31efa154c9878f11012206bc00793650149021e00c8f7f1f06021c2ad8f80810f3e0c0438f7b02be39f479481ed011e01a400c8f7f08f2031c06f81b502da391436f86dd0f1a081438984ad1c16119423680fb1efa3de47b9805108a203920b6c1ed00323dfc23c80c70446382c07d8f73053e3dc411f87910f1e1de43c485ed1efa0f64232882b249a13d40b68f10847f031c00c8f7f01be12b4232822b8bda3df2111c0191efe11e406380df040a1e4423784ac840b00dc06386c7292107b600c8f7f08f2031c06f81ed1efa0f642329475095907b67c281ed1ee603ec7058f2900d2031c00c8f7f040a08ac3e482230f2108ae00c8f7f08f2031c06f80c90c120f049618f788447031c36392b8840b382c01b8f29011e00647bf80c71c8a1b0ca4841ed811e01a400c8f7f018e0a9431083111e51057e0438f7b00d23e0c06380191efe03dc7b98f2902be3df404a81ed1f0a0a94310831083db3df407a8e0b00323dfc7c180c7040a07b47bc420588f200f473c41ed9efa0f6479481b501ee3dcc03480191efe11e406380df03da3dc49b28779081a07ce2758f8083db015c7be80f51c1600647bf81ed03e60a242cd848283e7382c1118f6083db00647bf8479018e037c36186cd0eea1d6c89a84b30b3e187c2f5415f9e5206d407b8f7300d200647bf8479018e037c0af86cd0d8e1d6c9b291cf0149057e79481b501ee3dcc03480191efe11e406380df02be473c7c285ed1ee24d940f9877903d907ce79480f51c16031c004949083db031c00c8f7f01ee3dcc8e78f8508f2037c259861f01ea382c3db859f0bd5057e79480f51c1600647bf80c701be081407b8f73054a0a7c052c1631f09021e7c18087027600647bf8479018e07cc3c8878f0d8e1e2436880a51ee603dc07d8e7d1e52382c01b9490814b031c00c8f7f05460a9414f8f771f0a3dc41158e7d08ca02947b081ed048e3de402e92b91c1608fc0af8f28848f116c70d8525031a505c788423f819203041ed8445006a107482985bb272d08ae07a8e0b1f0a00647bf8e4d28163de20f9c0c700323dfc06f84ad08ca118c73e8f7901ee3dcc15281f2810f00647bf8f8308f2021c73e80f501ee3dcc0868e0b1e5200647bf80c701be081603187910f1a1b1c722800300ed043606380191efe037c25991cf0c3e04347c24087810e3ca20f9ce4d1f09021e7c181b5011e00647bf8479018e037c04386db0f1a07c42564087818e00640318e0b010e15b449140c780323dfc06484251f0210e4219842d1c163de47bd80fb01ea0f6c7268f731cfa3ca420d8f850c42159415282051f06031c0da87db03e614040328ed2840b00647bf8f810872382c07d8f73085a3dec2198f791c9a3e14152847b084a03241ed841b09ce3ca42b280f51cfa023c06f80c5238a3b4c03281b101f245f40fbc1b91d55031e00c8f7f1f0210cc7bc84391c1601442168f7b07b603044948f290aca03ec2b680c7078a08147bb41f380323dfc23c808f01be12c40f8c465027503e60cc863b2819031e06280c7018224a41d840e587ba17b42008f710b3648f47b0401981f203f473e8e0b235e00647c280fd1c1603940e78f8083df120c7b841cf886e10c47bc81759c9a3dea072c0191f0a03e479480e5036a06cc0d781b11f063ddc7888ed31b424732072c6c50da203f47058f2901f239f407f8f73018e039475581990a9238647ff81751ec1039636286d100323e1407e8e0b01f239f479480ff1ee6031407281b91ffe058a0dcc18d032206569108f10830f385c78841638bda3dc2072cf7d01ca058c7bd40e59f021b0c3ba86c700323e1407e8e0b00c603e473e808f1e5203fc7b980c508fa20ac20791b701ca139c275859f1eee3dc47c191950bce18bc25e831482c700647c2862b021b16d42f540199f02037c07f80fd01f239f479480191ef2382c01b84372922043436286d11ee6031c0b18f1103223ffc05081759ee209d493041638d8603fc7b982a501fa382c03180f91cfa023c79480df02c61b6c0d8816d83163b4a0b1c48509023dec09dc5111ef9043636587390d8a1b443638f73054a382c0318f610a92455c13e8eab031a064416a8f11039e044c7258e17090e3e0a00cc0ff1ee60a9407e8e0b00c603e473e8037011e3ca406f813b1ef612147c0843129221b0c36286cb0eea46dc36d86d10e723ddc0da81af03623e0c7888ed300323d848ab827d1bfd006608c80fd018200640ba8e5d22b619dc19b81ef1309006608c80c10032139c28384ff081a0f445634019823203f406280c102c6043419e898507be07c400c415f9be23aaa09dc807088203241ed905301fe3dcc15280fd1c1603e473e8037011e3ca409d91c51da6057c240903d1ef9057e0d880df224504ee07e8e0b1e523e0407f8f73054a018c07c8e7d011e037c0628f830aba121c0da917d031a))) (q (q (ReplayFast.packedGroup 6 0x96412e8e4d0be63d847b98f8502723ca423d82a50c4206c46eb91db1cf9002607b8f81018e3dfc0008009086610e47bc8e0b09ba059c2f940099f02031c7bf80f7001a3dec82b8f830ab6285c09c8167001e382c004904a801f3df47c18d21239a257a004cf81018e3dfc21c800d1ef6139c2828f830ab6146c3cc80091e5100367c080c71efe003408f80fa801b03942698f81018e3dfc216840301ee0004769850b0a1e14dc33b800f1c1601340458f29027e15940068bb71a66307c1cf82ef0655003e0078f2881f703942738f81018e3dfc21680f7142e146c0b387991ca2382a072cf81018e3dfc21680f70212039409c8f290aca2b1207bcf81018e3dfc07b80fb1ef205447bd8455021a05b627880e502ce3b4a0a8c44b1c16502c366875b023e0c8c09d410d81f63de42128f81018e3dfc0868f7b0896382ca0581510d91043607d8f79084a3e040638f7f233a05443bd40fb81ee10947c080c71efe000426e83f708a2110c7058f7b007639f48af8f2920ee15940728a3280774ae4366875b021a13ac7c18f29218e119401d40f7884a3e040638f7f0002139c26980f71ef603ec83b916d045e382c72881518f32146c08fc5651e5103ee06380f71ef6139c2128f811efe00048af8e7d01f63de41fb84511c16043672880850f323df428d855b0f563e0a07dd19d008611b41de40f7888645b2072c4eb09e23e0c95b8ed2818f00040638f7901ca3df41ea80f70c6e4ec47c18f7b1f0203e621494d91e5103de0638f7901ca3df41ea8001084a3e0407b813f0272457c73e804308ce0fd43b487730eea1b3495c8e0b0892417c7bd94c31da503de063916d0a8e4cfc7c140e58912031c9e684de818f113406340dfa8a21472063c00128c23dec0348f8100b64cb415384bf09824ec44c5861f08e6123c7c18f7d1f0a13ac31986391c0e3dcc73e82a5010a382c05382591e523b4c7b081b11bad029e0b3903e810b10c40424087a0023c42042d147257101b608b84de806f382c00cc4391f01001623692368007137c8b68239265100060008e7d01ea382c03180f71ee600147c18f29036a00647bf855f08f2000c06380df018a44ac36186c90d9a1c1c3ad924303ba1f2478882cb21bd00060028f831e5200647bf855f08f2031c06f808f01ca12b43c7878d0f261b44383806d03b6028c0008041006e39147b08e0b04a63dcc16380a680db01b47558f29018a06e2036c0191efe00147c18f290abe11e406380df007e06640368f79010a4444051408580323dfc064846525863df2036c46d2222386a002c00526b9003e2788f04800b000c00c8f7f09ce003c7bc806d1c16502c36186c90eea1bc4383919d1ef614147c08ed3000a40047bb8f11037a047c79485651c86063470b406d801e3de427380c700323dfc06f80f500da39f47948f7b0a0a3e047698565036203e475580850da61e1c28d408580323dfc70d818d0322205c788406d801e3de407a8e7d008600647bf846d09ce46743bb86d102d9003e00c8f7f001e11ec23b81751f09003e7c0800f00da000c327865501820144042850f07b624a4851408580060cdc851406d801e139c06380191efe382c794856500da3b4c2828f7b1ca201ee3cc851a80db3ca4063800520a20026364912a800b3ca40d884e7018e00647bf80df2a3e1efc192800507520ecc004400f801e3ca201dc7ab1ef9003e7bb803b1c1603ec1e28f810076382c07d8f73076a0a8c0d9800f1cfa031c00c8f7f0aca023c35a890b1206021440e403b8366003c73e808f09ce031c00c8f7f01be018c01b8f810aca0024a4886c30d921bc436d8707071e508c72181511e2206348e68ed2801f00647bf80f501ee382c7b98f29076a06cc03d8f808013159489d94908007031c00c8f7f01be021c7c080091c1601b473e80f71ee63ca42b28003021a003c01d94911eee1b241da81b32699043623d847708ea3e147bd8f7d09fa140c2f4403b800601b473e8f810012382c79480191efe159407b8f73010e003c8bc861f0c423e148ca84d30b5d003e00184e7001e3de479480091c16021c00c8f7f0182001401c803b1d563d840868f7b1e0a3b4c28384ff096d043600184e71e5200247058087018e037c2828ed3036242ea001cf810012382c0368e7d1e5200647bf856501ee3dcc03180c701be03140868f7b08ee07b47c282a50c42473c8bc878d000600e436d8eab035e4aec78841ed8012382c79480c7225600647bf806d1cfa3e04794856501ee3dcc04380df0d921c1c0f694951eed07b606480c5294615cc353913c821b003c7bc80c907b6110c20d400f9f020024705806d1cfa3ca400c8f7f0aca03dc7b98087018e003c17486c90d9a1c1c3ad91cf06463e147be83e3021a02f498b83b3076a3ddc9b889130b6a46ea036c06d1e51039600c846f1efd01b60048e0b006e021c06380191efe524436286d100da3de40f680e480db00247058037018e524436286d100323dfc062846d1c3637c40fb4009818a03d473e8f29001206340cc8191032a3aaa004c0f51cfa00647bf80091ef211b47c08f290aca031c06f8e1b0daa1b64383875b095a02f48c0400980123dec04380c907b61114253841a801303d473e8f81010e00647bf806d1ef200240f6c46502bd002600c8f7f08ee3ca407a8e7d1f02031c06290c70f22) (ReplayFast.packedGroup 6 0x45a476981051c0100f637d80010bda3df404d88dd1f06000c755803d23b6505c73e8f110a4a4b0201ec0010bda3df404d88dd1f06000c755818d007a3c440838525030100f604d88dd240e48ba01dc001012602540488f711efa3c4415d83dd0f5607144c592071e1500660018eab000250e41278e7d04ea470a007c0031d56072c0e38ed31e523c440c794de801b06348714009a81644c419140038012003c00c8f7b00063b4c00684df0ada072c3a5400d80323dec245800f001a00ec8b6841a807700647bd800f07c9003600c84471ef5000e001800f00d9000e00c8f7b001e3de47c0800308663dfc8b684df09aa5162001c0191ef6003c001800900763c440068e0b009a008c0a3916d09be193432a82290ada125c04494da801b3ca40078f79000600242a98001001900ee01e8f831f0213bc00c8f7b001e3de400485531e5215b40208e0b007601ec3644041889245b4084403d801e000c6f984de807700f4a484019801e3de47c080030012154c21484df022e006476984f126961e7c378831d2002061c7c140198012003c26f811722da3de41e98f810852000c2a98001239a3ca478894d91f06509c0b38e0b001b00f407480770d921c1ca11800c801f3e0400180090aa6003c7bd80191efe477473e803b1efa01040218e0b2572021436484eb09e21c1c7c18ed303963ca4a118194808701040078f7b00763df423e800300323dfc8ee8e7d1f0200242a9844f014e3b4c79484f101c6039408481910a1615140ca4041801e3dec00180191efe477473e8f810012154c2188e0b014e096412e8ed31e523d847b981b1008209f41278e671eee064478881c5244100ee00c903d1efd00660078f7b1f0210b423b80030012154c000801900620f747be91db1cfa039c2328053095a382c3c880870ef2029200ccf7b0086021c7058f81085a006401d8e7c810f3dec7c0842d02da0156228810880873dec7c0842d093a00242a984e70a361e7c3ba882b1efa1eac2b6400f80b63e0400180090aa600041ed80431c16111404581671da6043402a8f7f001e146c084879f02361bc491080868087010c7bf80558882152c245805b000243242df84c28087006473e804303e2014e7c0843925721b343ad86c90e0e038400180090aa612b423c8f831c2e047c78840438006000400683db0886044476981131e2206dc0818f810012154c086814f0dea1c1408f40198002457c001cf810012000c73e80191ef2010c7bf8f29033e3c440d78553031a03c40eb87050d8e502c70587090eb61de438084330ada014c7bd919d09ce05b2029c0530a2212b42318f7c80a711ec23a8f851efa24442f68f7706e23dc2021c0191ef2000c73e8f29033e3c440d781a1001206342a980010086382c01e80e903ae1c143638077084a4a5431992628087000c73e805300120004021848b0892434438d84c280873dec00c8f7907a63e0421480031cfa3ca40cf8f11035e0684029818d00120004868871b00860a3482094d91f05010e2a980011ee603bc0eb87050ef224d47c1848d08a6130a00cc0031cfa3ca40cf8f11035e014c0c680090002006409d8043022a382a021cf7b0aa603a40eb87050e0e1b1c0218f61284a10c47c04043a6ea0a2c14480551ee63dc40c4943a8033000c73e8f29033e3c440d7818d0012154c7bf80f103ae1c1436380190086382c707912a80873dfc00c8f7b08ee000c73e8f29033e3c440d780090aa6063407881d70e0a1e1c7c0856d085a0394769816703960344273851a8033000c73e80530002006409f8e0a8033000c73e8f29033e3c440d780090aa606347bf80f103ae1c14363912b00323dfa001c009031a154c0018f790086382c79481511efe006407092b9018e1b247c187071e6905460a88f111e52010c70580031ef2016c0048f81013203840c68553000204ec7bd843125721b1436486d10e0e075c2b481b31f063ddc24689a111b63dc47ff8f7282771104245813a82a33ca40218e0b00063de402d809f0012154c00081772846069c382868d0d8e4ae421285731f0215bc218848d1ef604ee261854b0b7e432201bc0371efd010e794813b1efe00240018f79008600047c0818d0aa605447bd842d08ee03947698167045d03960d894df09e20394380415180b604fe2228139011504ee0018f79027240fa07dcf85054a3dca001c0030087038c79440039f020fbc0218ed301f604ec7058167000504ee78880090aa610dc95c86c90e0e047ea118f2881f7010c7698111038640a2021c043031a00242a980fb09e23dec79494df0e061b4409d80a281f700244ce8043031a047c3bd86d501f6028c7bd813b88ce04ea08fc18d0012154c38394df1e5103ee1e984290086154c479840d10563dfc05e84851efa3e147948e6704ea527c7b9827902c503de14e80dc81cb1dd4378840d0026053a063c0f125721b14368925102bd00368af8e7c8013031c7bf8f8101ee00347bd80091da6003c07280fb02e6285a086c4e709de106c24b8f8281f7031c7bf811f1f0103960638f7f1f0203dc0068f7b00123b4c00780651e5203c42b281b1124e03ec7bc80e507c628ac7be40fb818e3dfc7c080f7001a3dec0048ed3001e3ca42b28927036203c403283db01cb09743fe8f731f0a473c23d82a50d59003e0328001086610e47bc8e0b09ba)) (q (ReplayFast.packedGroup 6 0x2d47bf80051cfa027c7bc8463010902d60348f7b00ca3b4c28280030df21124057d2cb230d02b67c1849b01e2038c0778f7f1cfa3dcc31880cb24e5012e7c180371f0a126c0088f77036600747be809500063aac00086dd0dc61b6c36887390e02028473e8097009602bc0c6818f015a3c4413a81c701ba0adc8898f72815f06cc00e8f7d012a1b6c380804300ed02860d980031d5606640028e190086075413a8f730766527a01bc0111eee06cc7c1801d1efa02540018eab0c0a0ac403a8f79014239f401f80e30332001401b80a51c1640fc0b886f91ef601a41ec90e923be040438080431ee5029603180ae806f000c75580a11cfa066407180751ef200447bb82b103663e047c1801d1efa025421280371c16018c21886df1ef643fc8e28ed2806f10940508e7d000a000c755819901c601d47bc80111eee0ac430281b31f0600747be80950002014404581710df23dec03486dd22fa1b442a98259006e3862050c0751ef23e047c180010142109405a8e0b00aa3dfc2469375014a477205ac057000210e42188f7f02763dea050c0111eee0ac40d9801d1efa02540018eab0142382c031803901d202be8539490814301d47bc80111eee0ac47c08f830006000404f8f7b00d202847bf848d26ea477422780a5870a52ac82084c0814306cc00e8f7d012a0004078856500a645f204fc445238a18d2042c01d1efa0f540018eab008e0fd43b786ed025606340c791cd1e2101ee2338de480eb000c9a84011802201c600184e480233e0c03a80111c16113c0e68001091a23e47b8825904ba3d847b980ef0002450c39940119f0607340008075091a23e47b88f81003a3df404a80031d5603a40088431039e3dec7c288070df20aac27393bf1da5004607480031d5600e47c181cd000201d424688f91ee2524436286d1002239f40cc80a11ffe09ec12a8f7280231b1485a86c321ee1b1c07480031d5600e403181cd0002123447c8f710712025c9ba91dd11ba02d446d8275031a3e1414e8f73291e01c4134923d002206bc09440759f023e0c00e8f7d00063aac0008f7f000a159473e809711ba3e1403a8e0b0072002421c949122f23de4361862100ae43dc7b990d124d646ac13a8f711ec20794a474075800a39f47c08f7f0aca03c47c1801d1efa000c755805500ea3dec03d8f7908c602e4042407b88a201ea042c463082101ee12e80051cfa3e0c7bf80f11f02159402a80751ef601a40258001012e23747c2801d1efa02547b991cf054a18840e887951a121de439c882b05b6139c1d9948d211101d6000809711ba3e140e6801d1efa125c06e829d056a3dcc8e786210f2a0ae43d18f790c260f6c222919880ab3e040018425086610b49668f791ef601068e28170807b1f1c8db8730800b000c755819900090076288809f1cfa01040258001015e02947c18f811ef613ac02080031d5600747888107031a00f47bc807b207a3dfc0428054808302947c1801d1e22027c73e8f8108ae382c03a80d101d63dfc7b9851123563dec21880bb031a010205dc4eb23ba074c7bc80df12690296aa2800309c1014e0c691da803b027c73e8001014a3e0c029818d1c2e0074057405381763dfc7c080a51f06124c9618f7900063aac0c58ed3020a491c373877511e6014a05cc76d0f22431a052c0bb1efe027c73e8f8108ae000c755855b01a2038479481b5017203c40eb87050dea1e1c4aa8ed30386046404280a5013a000406380dc81c3027c73e845701763dfc00680d19c1603b403a40c7853a012c8a9803504ea09b40f08ec11ee2099c9c5804c817315741e883dd07c63de47bd842909d602e205dc0bb1f0612247c092c30a2211847bc8f7b07a203e205dc1c70f5600c4814409f8006027c81e84e4813f000c755819d000901de12e8f7280eb3e047be80031d56382c01c80751efe10e403b86c30d921dd43cc80a52586027a052c55b1efa12447bd84eb0a3501d60018eab1c1600e4000848900ea130421280770d861dd42268f81013f3de449a805280eb154c7c080031d56382c01c80750d861b243ba8799207a3de421b89350a363dec2739498810f000c75580390912122c7be8f7b086213ac8a3807680bb007c89f4037802610947b0827d1ee6001431c84be80273d8413e8f73013e09ec00280030002113431c82b304ea42cc175802327e2380c4124005814a3dcc0438e0b000a004c02e859b006e1f1413a827903dd029612a8012810f0964009c0131ec2000c75580d1020e3c4404c8f7f01ce00fc000825d1ee609f48ab8f811e521b5c2b28e6728721ce405d81b51eee0b5c7c188dd018d004e00987d71c15004e0438e0b00063aac06881051da6041c78881c300263dfc073803f013e000413d891900ea1b0c36287750da249447be80a50922124c7bd8f8303e6207a068cf7f08de3dfc07380031d5600fc8e84085885a02147bd40c78c423e12002cf7f1ef20014053c4331f0100167bf8f7900063aac70d86d30dd6039c9238013000902962128001010a383c31c90b2810f382c7b093771ee50216212904b00f7000c900406d80063aaca0686f30da211a46f840538a223dea026c2b705863dcc7bb804381de4522020c0031d56041c81e8f79007b24d49929246807700ec37880691ee6000c75580010db60a9414f8f851ee2026c46e8f83007a) (ReplayFast.packedGroup 6 0x41408180fa820b1a84344864d09c245ac1aa919b03960402081c5cd0bae038c2ee84250d421a2432684df133a2304325901f120a238484d820722821a3ca7c41018d4215ba07dc5e1177503e62898fe481ef14dc24e920681db0494350841e81d719d409740e989ae1354113816e81cf20fc28c9197107d039688693e881c7008c5e240e184ae525a06fc4d329e5037688393e881a3514c3af87cd26a5032e2f083590449031e1c2814c817b008c1b740bb8cc2375205cc3f3087501960328e96816f177468440a58baa45b40528520816b198498d40438366010a058c385066502be1ad84f6815b06dca0d40a78b06381202bc057016102961fd929a814317f40b0409f8b06253a04bc66107261aea043c83f00ee175c7b6806b02de086c2e285d31a1218643ef873d010a320462f8b2b059e00ec2e28c7a810b18f4883407b82de3874110820f124101e62e98d0880ef20fc6138c1b0bae309488187e50d7a174c68485c51846181c1d58ed903822344466816f00764a940fd821b054612a424f9393163a02fc99087ee80e301c465d83250d6234e435080770a6e150c2b78d2c80ef538c0388cbb06c22ee469d837f18f20e6418f952a80eb1234a03407198f22f6c6848d3b071a01c45a982cf222e4cbc3b086070fc234d488185cd1a7101c669d838d1a1209d40388d3900460eac5dc860d27263bd47638ef280e33beca71406d989a36fc1c98cec80cb15dc30387f50fee1fe43da87af0d7a4c0c38684270c45018e335860707264d7a02ec67f0fbe1f9439486bd00ab40542cb932080a7134c22f405181b61182026c38500971aa40a6400d89a605bc90084df025a0032023c65f0cfa1f943d487830fbe1ed42bb840b0d0240442c9947d217210fa020d3030f6a1f343d990250c0e3a5ca7a8ecf0b4a424c312403b8c0e4aaa01cc1fb03a500de5108a0313c2488c517402d83f6204a010d29323110076303834d263e188a00ccfc31f7a10c470f401383820e82008c5831081003e0118b8e801b0fe4929400b8a7e3382004c65d1aae16a2002c38d0755000e221936a80033ca4000800b036a003c7bf800501e2157c73e80091ef2476c0c681d70e0a003400581b5001e3dfc2af80f1000a39f40048f790002476c0c681d70e0a1bd402b90d10022000c75583db080240c40c58ed3281a139c2e2936a801b003c7bf8f7b001a10b47c0400d803a3df41ec8779001e3dfc009881e8013003c0028e7d00163dfc2af801d1efa11fc0da84630012382c05380f1095a1e4c383800d03ad0046005800f1efe157c078801d1efa11fc0018eab084a00447bc804707aa118c1d3401180323dec212800f000a39f40058f7f0abe06d40018eab00021114705805300210066212800f000a39f40058f7f036a00747be800107b200647bc8f8109d6207c3bd870700a6460200cc01d1efa0f64005800f1efe157c078847f08c612b43c880130ef2207a009c1f30015003e03880191da6000c755800b0042503437a8705001e00b405b94df0aa6004c212801d1efa00040368e7d26ea12fc26082e1091e03ea016c00b00323b4c01080031d56041400e8f7d08fe06d404a90d901c603a473e81231c15008627384f50041006600780191c1600b4788809903863e040748063003a3df4005847f036a0254000855d010e03dc0aa402d9c16000c755801d1efa1ba40054019801e00747be800b08fe000c7558f810aba00dc00c802d1e21006681f80990386046400c8f7b0306201a00cc00b1f021574007801d1efa11fc0da8095000201a412c825d1ec23dcc077801922fa3ddc15291691f0900de27384eb0043201c7bd40139f02003c00581b500063aac2ae80111c16004c0eb80ef00ed004e38186d10026000c755800b036a003c2ae80111c16113c9ba827500a2381c380903f003a3df423f825d0c663dcca0384bf01de093c2458f7700763dea009c0031d56002c0da800f0aba0044705903f02e239f401081a30132070c12c80031d5638640078f61002615244b98f728043113c028800310ba017412c85d702de2b32008c039292243d4721400f80063aac0c6819923ba39f2005c01d1efa000c7558f831f02002c23e847509023dec7bf8f850022003c705803929221b0c37880211ef211048e283db1da60434a0640219f0600747be800b08fa3dec23a8f7f09023e1400880031d56003c705803929221b2438386c50ed61b0c87b80bd08e600041ea83f508ce116473e8957012e3c440e38d8d01ba25cc7b8804d1ee6063491e900f1ec1003e7c1801d1efa002c23e8f7b08ea3dfc0018449001e3de40108505015d00860018eab003a3df47698171020a4b3403d8e7c80233e040018001084a073c70583830ffa141401081710115003e020903e80173e047c180371f0a002c0e78e0b001e3dfc00280551cf9003e01b8f851f02002c0e78e0b015a10940088f7703663e0c00e8f7d012a000c00080751ef240fc0b881cb238a36347bd8f71055201a4371873904b209747b080791ee5002e01b8f8500223ddc0d98f811f0600747be809500063aac000800b1c1600e40749491014a1b1436482a305521b443838f731b1a028400781c71cfa159478882851efe063c27993751ef1002e01b8f8500223ddc056800b00960a8c03b400b9f0600747be800300ca002c0348ed31ef6)))) (q (q (q (ReplayFast.packedGroup 6 0x1804170905a80334804029802b006245b405380a904ca052c1b294cb107e0ea46098fbd00323f0c21680991f8102a6015920123120f848c7814b0bfa05342f786290d51029e1ed918881334f040b380fd29a2130a045d2010116014c7d990e3005645b48c483db082620fc1b2902c811745b401880bd00a605a48af80c91f6600ac0a584d3231238ec1f083db29f6022c2b986ef0d1653e2045d0590a15014e26984e10132052c018802b20f202940a184d30352022c26f80a70bfa04c404f80a900a6219c01983130bc5014e0a184d309be04c401888fd00a60c02054c0a909a2178c339802081530ea405e85fd271e538400c807103b1029e26984df029600ac83c80990352022c0a18131014a00c42e983752a3602f40a582970c02200c196918907ba0f6c2f7862f0825022e04580f5034d02968b69079240200c4337907d0056012ca3480210b82029204cd0790062134c04c93d524020504098819f014e19bc8b6850f07b6012c01a8ac70d16040a053c0a72402067c0a585fd029a02a435480c50786416a054d201026202640a088030bfa029c0a1907900624f548b694d1015209bc1808035250e2842054d07900624f5490094d1026202640a08803029617f40cf802b09a644742fa93db10c6151405440c5a40204c404c8141100617f483c803127aa00ac26980c50bea1f0c43140c58296053405386a90062441474940a785c2480409880a70c02067c0a09079005600c40a5810905360534351869d0ba602f40868981013200d41f1832d205203149969409002904369008601029605040988099029a200c31485ee814f1a941718f94814328746dc40538b160282025c14b00564bf48d9402b8bc200c4025802b004a014c6b2402b809645b41fe83f70296134c05384e1026220ec0154109a2420a6a053d16d07f644dc029c04b283e45b2025c04b0212014c053410980961784084805382961bbc900916d07fa0fdc098802b8056014a084c36504c9029e8b683fb15ad012e8b683fb0096042489b916d07f6008c0a5829707ee014e0538052821317840258d6522da0fec011814b052e0d940198052809717840a5804a806700cc053c5fd0b160422015c5fd0056026c06680a7020104261378100820b008c1804103a4f24402014c029028d00c6269803105fa0bfca198149004600c432982fd05fe4804a1985fd0cee134c2f785f5013609b401a916d07b63b9c94f850f028e126c0ad80a8820317c424a85f48063480433b8023255e162c2c48101006217f41709433013d00c60a584d328de268c41181410061040626981310052137a018c5fd28de52e45639119028d00a601481590cee110c84b40298052008c17c85c5253100a601780290062268a07dcfa11f7a0ed479e40f7a31a172c8dd40ed843e423a027c369009d01d68869071163101c62c185b50a2217ba027c5dd004601c402789d480e3013c1af81031789013e08485dd00e2013c07d86a10b9a45ac2f085d726d620fc6c7840b14a601d40818db91e1240248b990490946401203ac6a122d6363c28981031b7101c61f7804f01da0d5403885dd00ea202459240758d42489a038c2ef01f615dc1f780ed25e60c22027c0fb01da04241f780f7009e0a3c981404f8d4245ac03885d7009e0c6c6be899d0a5a2b8a027c04f00e2175c03a853f147d01c608080fb00ea3b3c3fc86bd01ee181c30f86a122d617842eb8071251a3522080c0fb00ea3b3c3fb87af0f3a03dc30381090c3e1a8434486590b9a45ac2f085d726d601c42d6840b045a1c3432184fb24d23f648ca8fd681ef178403a810907de03ec0808105084603dca7a4105809e0d542eb89e68203175c03a810907de03ec35085cd22d60d54080404f809e01d408483ef0c3e03ec35085cd22d60d542f085d70206040608085772606108ca7a87b30f2e1c342ab8c368203021c61c90671895013e07d80750c0e1a84344865902120fbc2eb804f04ba0f141c486970fea1ed498182930c3e040c89b404f8bae178403a8109009e1a848b581010b9a4dac07d8607058a0fbc30f84bf0c4a1f3420987b5260601c2027c6a10212175c2f0810101f601d430383ef0d1219641e283890d2e1fd43da95092606013c41f40758bc2043403a8a4f0d4245ac2e6810926d601d4a7080fb1476102c2898fd480eb043403a921913bd01d6089825d021a01d417780fb01da04141e78f3916ee175c0884105820a1a84344864d22d6144c83b8f8e82270434084861f0d4245ac2e6936b06aa26f40e48eb9078a03648a69043049a104c1214105821a1a848b585cd02124dac30f8355020a3ae48a682fa820b097408685cd0c3e0d5408283c521e2428c26389f0822336ec0ff84ba82031a848b58355137a0402086c61f02061a84344864d0606175c4ce901e80eb175c350916b06aa30f408483ef01f631542bb858f0f761e142f08c2700ea314428994fe80eb03ec1aa8c550aee04241f786a10b1e1ecc3cb86890cb245ac61e85e1184e102c2d5822d0c3e04341aa807513d904361aa8c55021a07ec0ff826105be2c9a086c35501f631542bb80ed0616301a084c6a1117104161e290f122e101d64828075020103ee07d85cd114103ee2ee80fb020704143508905105e081ca0340fb8d421a24326899d01f60c0c2f085d7203d03ee01180e30b9a) (ReplayFast.packedGroup 6 0x15dc047930307de137c27284cb024a3b52047cdaf0f661ef43a2892c811b2f9403e8b7503fe423c3a087a7245a023203ec4250b1a36d41b2943d00f9011e015842512f231240478db5287a2dd40188d852a4a145c02383271b5e1f7c3f287b50d7a17f475f858f07e207f410185c906ae09143228db301d600048488605046e188c06a87150e3212ac35781270d65023e212897f2042408c1ad869d0ab2368c6d98d850956144c9ff408d8b9a36ba03ed2a916e901360118be4804f008c013404b8cce39fa020c125026500d6020802b80fa0134025802b0fbe00d433f865d128e160c32f8641220602344b1816f03f6250c0629161119101f6026804b00561f7c881899f287a0422026c04b00561f7c88188a3009600ac3ef80350cfe197c881803112c500d601a88e5009600ac3ef8ef6806b00ac3ef9103009500ae015874f006a0244049802311520ddc464402b8e9e37a40258303009a222c015896d09a202b2015c74f1bd223b4026888b00960c0c3c5808d012a023c0fd816f03a602b4054838509be0fbc0f58471128e17249f488f7094a23ac1fb802b09c10136181874f0e52012c04780931bba031431e80ac806b012c01a867f0096196c084804d0096196c47f404d8096196c32f807d1566258a01ac04d006a02f4025802501924e244c1852f1289032602584d1017903160478093050502f605e88870fbe1d3c04988a31336222a05ec0c5004602f2062c7df0e52024c047828303f61d3c6f4804b004a05bc47a40bd809600943ef8729011e024c45e93af02de012a01ac04b009a02f401a801b013900d63ef804d017a1d3c06287df0e9e00d46f4938927d100d63ef87b5017a00d49c487a0804f00c40134035811a024404a808f069e0d2c17b886d293a08440fd922d0b22251c2ba86750cae00d478c8e89033e550a01ac675272e0fa401a40c58b1a02440478093111637a4441834f069621b4a4e84831d023c4c95d819f214902f63ef806b0e9e008c056cded11790136025804d0fbe440c48b404d8e9e008c064404b818a012c056804c8097033c025804d017a14c444b40bd819e012c05e8103113902f6067804b1022033c02580bd2046221c2f085cd1146175c44789470726019444c40cf809a02f40478093019e0414140872f0faa14c42e689470402263a082c04d019e02f429885dd1311033e05e8105019e042c08693731029043605e808f020a024c0678281021617344a38727204a1694421410b811e024c140872f0faa408c2e685d7128e4c8430388e5021a267a067c10b019e0436047809322c5042e08585dd11bd042e2ee90231079041601180bd020a008c05e88a5004617342ee88c9128e018c4614105978a408c4ea404d809a0414026810d021621da086c04d011e031442c804b108a024c140872721e637a4429410b8096013442280bd011e024c2e985c710e2251c6ee81ff0aee1bfc395404b809a012c4be852d10fd03264558de911cd012e025852d0a6624e2025c04d021621ac02587a50191012e05e869f009a219404880950a4e012c43040c98eaa0322085c04d0a6214a4432410980462322082c0231095040e2ee80bc8193013406280910126214c1bb8858815b14cc483404d809a25d4056804d819237bc02640f581521382064cefb018a008c2f080c9115622b444188b101ea177446140f5811e024c2528281059e484431340e58d3e0872064c69f1bc20322067c5dd0bae265a064c08f0126208440888191bd21d4c3968ddd050220dc2e9883c818b013c05ec975015b14ac4a8407da3fa37a2026c9690a5624fa01bc90d0115007e026852f0b1a19ec012807d06ca00641c288f10152137c1f781eb0bfa4af49f4867f0fbe1fa43da874f0eca16540fd801f19da3ed4626401f809a163401b867b004a01f41b28019070a23c405484df003e4a6419692bd0cfe1f7c3da92a30aea4d1c082865680fb013404e8025006e01f45a18b2116a219841f9867f03d61f7c3ee874f0e8e54149f4407d8a5e013604e8025009a00dc5a58b1f16ba198433f87df0e9e1f743a385190cc22cfc596885f282254d479b815d1d8a06bc085872521961422026c0370b1a19ec1968365070a23c4054906f06ca19ec01b80250b1a00641c288f10152137c1f7807d0a32007c94c85fd1296200c2f785f50c0a098c056851506f6334c0268c8b10be30c2026c365018e009433d804c815b3314641885f185102a626b84d5006602c401a407d83d600941b2867b018e01346b04037804a332401b809d27d214bc9458365004a19ec1c285fd207623c41c380bd1d0a2f143238a49009b1724354403786ca02a404e8037009a01f44778b2d070e27ca03ed0af0fba1d1c3ef85770cba0d940c6809d00fa008c3238b8680fb1d3c1c590192a6a5044a74807d1d8a13341e680ac806f02a41b2809d006e013649b8b59070e288201bc09d0cbe19fc3ef87dd0e9e1d1c01b8b1f2a0a2cb201bc67b004a0d94026865f0cfe1f7481280a906ca009404e85c916be35844a48387006d02a61b2809d20f2014c8b6841507de07ac4e4409d804608ec011926f1789026ea728555261502660728bc48117026c04e80cd019e3d3a015d4cb0bfa016c098809f00565194751402b80b600cc4994019a2da00640189201017a05a4045802b0296134c05394fb0bc6)) (q (ReplayFast.packedGroup 6 0x20fa03cc015016e17f403c8b5700ee330c00a80d128a634cc3e680e480f301dc03c8cb3002a02dc03c85fd01e62d2a083c38d063e4e42079c63f00f2181c00a85cd1a1501e600a80b700f214bc2fe801501e60d642e681070222181c31f4111802a169c6974107802a169c5a840f38bfa2d3c16781ff1842442c5fb40798bfa01dc3458015167a07fc2e692a7197a2e8483a4077809e00567b68077107e01e40118015013a3aa44b681fb01e61aa40e980c729dd03ce8c886b106a220fc6848023007a1f7c754896d03f607f404e874f0e7a0c9400481d31dfa202c0c6910d048a00040a282372316479438a839d020e1bf40c085092a4d00567b680770d62006c011937d1a223db403b883f0d6200f43ef943d02221d3c39e8115002a2cf40798ef5000a028c2c182630c0a106208ac6b1022a32cc2958cb6822b0e1401e87df0e9e1cf40518c710a5631d2088cf6d00ee01e435880231a1220fc0888115159e29e45568a9f00123bd400281f915910456011853317620d4c41f41119eda01dc358803d0fd220fc0118015022214cc08a8b0d16ae186c59e4115a87a2ec2088ca65287a29e203cc0771eda1ac403c8abe81e7008c41f8f6d111a2c345ab8b55002a2cf432d810c80f33db403b85c901e601e401e87df0e7a008c0888579024a0262088c023107e3db45868b550c8e0052079d22929c1028e1c681f480f300f43ef8023107e0274a2989d524523c0a03bcf6d004601dc0888079007a1f9435e87df0e52028c0b781fb00aa03ca088c077064a16340438f6d0046134458640f380d62e9203bc5d300463db4684811100ee1984079816f03f60172089c5a5017d01de2c6807682233db4011858d00ee04443ef873d022605bc0fd90371d51044e2c6807702de07ec81b8ba5176215fc74c41119eda008c2c68ef700ed03ce7b6858d004601dc330867f0b1a008c03b87df0e7a03cc0fd821b06f103ce0b78f6c81d708840b740e98bf6167206ec025226d001e00382928193008c5f340c585de2562061c0dd178901de03b8b84817f3be4704848707260bbc3b287450d7e0edc1dc903720ca03bc0da80c88087198c30385770f4e1ea491684f90b5100263038577064a00f40048ed90076436c1d587e509f21ea435e87170e1a4a9423b80f3018900fe0d982a300861c1c05f403d804600f401f91030cfe197c32e85cf1b2500f601f91030cfe197c5ec803d16d6030c6c8868306924aa41a940c38cfe1974881865f007e364c4b2818501d2137a01ec03f007a440c33f865f1b2e50f46c880a3802605ba01fd103001a440c296852b15be41e4517403d8cfe197432f9103007a17246c9403d8b92174c33f865d2206372433f865d2206008c5f9943d00622e0200acb2b004631fc41f8c8124de2e4a009c1fb007a1cac3e7805528b650f430f82750026098c13f828305920b44061849d007e494c00a825e807f01ac0fd803d0fee39241e5867f0fbe1cf4183830d0c8a0bcc0ce803f0145030e035820f28b607ec01e87cf0c4618142e28e030186494c4c091ca818700f43e78e49079619fc3ef873d220e31ac9528c6e814701ac72483cb0cfe1f943d483250c4211bc05186d30d9e1c5c11985a90b8a33f448792c901d63a82009c1fb007a1cac3e7805500d6516ca1e832503d2464c30286250c460b24168849d002a494c72483cb0cfe1f7c39e8307061a0bcc009828308de067401f80a30da61c5c119859b0185004e0fd803d0e561f3c02a943d232607a43028623093a005431282c90025030e2ec80870ffa096412480c2802b0c941f183dd0bb2095c12c8015010d004e0358221041e15f4a2d81fb007a1fdc19292531c920f2c33f87df0fca1cf43d49107060e1914179826b0e461c9438b8759215a16a408892c900263a82088d15119f900f639f87e125420c1a015c02b0079043601584ce821700ac2c2410980561aaa082c02b22f9040e01591b681d700ac8f740178056005a06ac02b2151033e015931c819300ac98640c58056391a05fc02b017d02f601586de815b00ac3724029a86600a2005c00b19ed02962de85e509c1025651e852f1445024e2e68bde81232f845b8943d1b49023681b92f680fb2a8c2998c84809b2f0c2998a7c801b01346da800d0bc234aa026c04d00fa2dd4046943d1b5102360068d2b07f6101431e800d1a560c343a287e90cfe19742e18dae80fb02440068d2b12fe25b40fd81d300be011e0199330801b01f46da800d0bae36a2006c07d1b6a1734006807d1b6a291462490231b46008c5f2804707de48c404a400d9b5e291403e8db506da008c006808d01263614a1080a528b902562988af481271094273840b1faa023e00193d280fb01f46d994c100fa36cc00686830fbe1ed42e98da92a0e357203eca4500fa0c940118be5011e17146d4804707e63572047c00d0d061f9435e808f19d2024c5ba901b094a3572049c4d10c3e19ec21285e280fb008c5f2867b148a312403e90ef0c7a36a2047ca45001a008c5f286830fbe1cf404781fb02de36a40ff8b7500de47ea047c023011e2f92048c4d11b51023e8838c9e801b29140478da9001a175c6da400d811e36a44bf8517001a3612047ca450122023c624409192fe024c6da90231b46144c048409392fe145c048c4c91b09023e0118be500fa008c5f285cd1b5e) (ReplayFast.packedGroup 6 0x4345888137138901c600985f900c6013402e926f013a490491489d480bb01740318055007901762e9801280ab1f7c39e80130c3e01ac6708023192e2f7488382f1010d00b6031803d0fba4094009806b009a0e1402a8053005a33846be94cb1b36442464b402d802601341c294cb00ba01340298063007a1f7c3da807100c6004c02685c90cb6354c9f48d9d12ce0434a8390db178a00b400a4071807a1f74812852f190a44246a2405d802601341c2806b2996332202ac4d100c5004e031802300260154048802300aa2f840358ce500c6017401e87df19361cf41788307010e003202ec06b00aa339462285fd00263694031800d0cc2008c5f0896f193604340088daa80ab01ac031804d011a003488187df0fba1d3c3a38055287a01745a08071181e025ca878dd926261ec4029918b18c5025e035912d181d01c6026806b00c6023402a943d00ba2d04484800d080e31947798125016244fa02ec063011a0154a1e800d00ba07f40388893165e001688187e90eca1f7481287df0e9e54b477a8a992616445c00281bb055603bc243872080e30234031800d00aa440c3f286bd0fbe1d3c39e804d070a17f405180710012321464c82450cea014c2e7801506c604ba038c063001a440c3ef874f0e7a0154026838501461fa43ee902502262fea02ac063001a440c3f487650fbe1d3c02a802300d601345d48097070a17f40388b891f6a2e5a038c08d001a025c2fe802300d62ea40318009172e2f7c1c68583048a19d4038902a812f01ac0118ba900c6440c3f4876516220b3c88b8b96811b0034009802317ba01ac6708063192e010e1c680431de901560fd805500bb018c00990ef12da310401e87df0e7a441c64b405583f60034011801317ba018c0358ba90cb6440c92e87e50d7a0fbc5e188b5009a11ac80d84df01522c42009c02300d6018c268805519ca2ea45a0809703f6004c8778c0e80ab018c0b78063011a0154622803d0fbe1cf40118be103f6441c64d4055812e07ec031808d00aa003432d805d00c613449c98b2e812f05bc031405589a2008c5c48b11007a1f7c3f287290d7a18f402a408d801a018c02684d1004606341c9808d12de2f845b880bb012e1d843fb82cd07723be470481b5090e033c383863d130e3e5c2ae94de811b018c04b806309a2008c167839b162101462be85fb0202174c930805104bd01ae035808d014a366c046806b018e006c62040c7809a01ac0468c9700462f74031800d06fe2b0a052c06b011a48aa008d1030fbe1d3c46a801113350236031804d06fe00941a8808d0d4e238c87c84b505810236031809d011a4d145b6408d80462f140468063004a00f43ef87b5014a07ec10582191ca604941208594814b4fa416f804d011a018c012803d0fbe1d3c035837f05e245541318373071201da046c851009901de7b7802680d70134035857f01c501ae035800d00c6440c3ef873d0c7a0232031c06312ee013403b8a43070e4aa203cc4cb07de2bfa03bcd65009a01dc00a820d148501de6ad80631b4e0fcc0118be316e607fc3ff8c9c80c7008c64e85c502ae174c6d88be300c601341c28d652712339c083800c80c73274006804d1aca15fc6738b730ba636c46ad8063094a00542e181570c0e198c03c406396e6174c6d8804d1aca15fc67382cf001a32741ff901a809b01dc13280a500c6408c0268a910a6630aa026c063014a1a7c02680c7001a29d4838812509c20db43269512814b26c42998a2280ef0d9403b40878fd21d943ef874f278a445ca3c939e80ef008c4c8897b00ee2bb40b785d303f62bc433f87df0fca1cf43c1830d024a480490584e515c2171400a83ef0a2e2bbc9d18ad280ef355403b81d3042614cc511893b014901de2e9807703a607ec068803d0fbe1fa439e8765061a021c2998a6b0336331a068c39b25cd031e03b9538816f175c51f40878a66356203ec5e1002901de026804f04ca00340e981fb272601f2026c0230099018e4d294ba80231814008404b80462fba024c36515ad010e32d83ab1de64e4c35d860d008a09dc82740358866005600a80351a4900562e68014806b344401a808700c601dc00a8023161a17740728d09107e3ce45d28617008500d605b808700c601dc00a80350ba23424303892f00961fd43fd80230e9e1d9458680d1278a086c7da8193070a29e201ac015107e17742bb839900c6198c6848607125e41d4291950900961fd4033823129d200d41eb810f009203ca043c0150bba021c05b8d09125e1fd43da873d221a049400a84e50bae0fbc981883e816f018c59590d71dfa3bec00a4087810e02dc684408780c600540638b1d29e2018c0638b2b071a010c04340c78212031c54692a70029042600a869f21f60054350869f0d1a3bf40838ef0808715dc30392671f5e4cbca8487f50fee1fe407780430ac61ed43d7871d26061c343ad846b2899018e08480b71a12018c00a808729fa07fc17682f117ee19c41ac81528213008c05b8d090c0e018c3318015170a2e4c03c8355174901e616792b480c7018c072883f00460054999807881e711ac08440b78bba0052031c01500c602da072c5d70029034600a802300f3013c5d240778bfa01e400a802317262c345df85dd00ee01e40118ba5071a005468482cf076e1d7481293910b9a2eea03cc0790bf6))) (q (q (ReplayFast.packedGroup 6 0x1fa43b287dd204a1f7c3a7873d000a154c1b2818d0cb601c459b888900ea1aec1dd92ab116e0e5c1ca860b01e2041203ac057000a0d9400f803d0fbe1cf43a787dd204a01c459b8009166a091432d832505a60b2c03c90950d2a0e5c305807480f3015c002855306ca007c01e87df0e7a1d3c3ee90250fd21d940388b3705960b4c444818d00f20eac1dc860b036a041203cc057000a0d9400f803d0fbe1cf43a787dd204a01c459b82cb05a6002459a82450fca1af419283970d26188c23c8075815a00041ab89f680e3028c985868d278d007e00f800500ae01ac58d896d03fa19fc8f586bb0fbe1f743f480ef0e7a1d3c8128075060a01c46ec83ab036a121c152807916322214a8b40798226014459b4071803e19fc3ee87470fbe1d3c002806b16760d74593401f8cb619845934005803e00f43ee90250fbe1cf40118b6527d2026c5e28895000a030a02bc36500ae02745988057013a01e403e803d011a02440714057897200542fc924100fa00f404687b500e2514c02b8091165a541c2e48b3481231cf430f82f1220e021c32385c9170101f62c6807c811b16343ef803d00fb177c005405780ae50f459485c90c8e2d1203cc09d27c901c602a89d480d7015c1b24065807a1fa43b2838d259e173c58a405780aa26a44ea4055a0f248c402b83ec80a30e4c00680bb0ea21fdc9fd92d4800b07f4002404d8d4e0b7c8e480530ade0734187402f805e452a016c033198900762d993e8802f0fe40284011802e002c2cd8010802f002ca2d927d002305bc005c0230016007c1b28011027200b2008c00b003a440c3ef865b0022007c0198017009a3eb41c9853700aa2c3c98a8063931a4de202ad1030fbe514c4e1404d970e514c58f40178066002c00e91030fba1d1c81287df0e9e1cf43f4801106ca014c1c293df002e2e1c0518bf8802f005c4ea40338a56003200ec00d0a5628ba008c00b06ca004400e8143027209cc0058365003a19ec00f85fd0e36022c05481410262027c029803302860c0432b867909be252c2d785ee803b002c00f8365005a008c00e402da0ee0fb4918939b25524dd40d28df90ad9007600a80110016003400f8365003a17f438d808b01e900769008c0d140a19f43ef873d0a56302c5d3908f167d002e008801d002a0124609800b19ae41e4503400b99ee145c00587f0803b30740268023005a2f1402a8f6b00390156011804d005a2f14024907901ce007600e87dd0fd240943a38016805b0134024818d004600b40319229138e27542a9883300a9018e330806316262de433f87dd0fd2409408940638aa60e4c0c68661262a4de44c98055a2060e4c3ee87e9204a1d1c3b280bf1df2382405a93610772183c30881bf059a0412026c015004600b462a8b230cb62e345ff82f110aa145c9688c38805b01240118385009a00743ef873d0e9e00b45c68c5501462ffa026c053002a4aa45ad402d80a654a41c280230cfe1f7c3ee9025009a0154031802d17dd018e83f805d8a7e003202acbd50632324a026c0111825005e7578f97008a0bbc330832f0eca3cb481383930fe2236405f936120ca121c15281b50b4208c407780bd002e4382008c011004a00342958a26803b4214a40401180220cc400e4011a71203749c48025223e4e24012801115f22862008d389004a028400a9389004a01346178d5f100217f43038d6900223282026d1030fca1af46ed852f189636dc2fe801127d100b618c8caa803b007401281d303f643bc54a401d86c2009490e40138a52003600985d700aa018c00a804d0026003424e918319be12ac2ee8ce4801b0154026800d005a3392006c055009a3384006806b19c50036006805500c60054026801d29ea51ac66a4055809e004a026c023009a004c02a85d717b90156011804d0026024c02680130bba2f84006805500ca01f202ac04d071a2e5a026c01300aa0174a6e804c80ab004c02a800d011a199c177805d009a1a7c0388079012901c6009869d012e0154006808d00ba01349a081ff16e20244038409780ba01341c2907711e202a204ac04d20f2004c2e6853880f315dc83b80792461023600985dd00261784009805d011a408c04a835b009a005483c8d9f0a8e36046e180f8812b0174046805500260d6c811800d009a41e4918854707de17842e68015012a0244a7a8eef0aae35ea04acd7f1b3a362407c408d80aa0174009808d0bba3112046c013011a1734621408d811a30fc006804d012214f483c8c348123233c211408d802600348c1870f0bba173424e8537188a3c046214055809a004c02e8055011a1a34a6e408d809a004c09c9079034a48ec9dc40718b9a2dba035c5cd0025018e2f0801280bb018c02e89c503fe288c009802d14820b3c05c807c80c702dc009405d809a004c77d809480ab015452385d7002501569b98012805b1774009c00d0026018c01685d300aa440a016c01300c601ac01685f90cb6013400f871b248201745a08893165e2c4408685c916dd017602e804d0026018c035802d0bf2007c920807117120bd45d4861f0b922f7c857808721b501c6a1e806280bb018c035802d0026013400f85f924821a8c5fd8c65172e29d4847402d80ba00b4009806b00c601342fc8071168249bc04e9241175101c60098063009a01742e4802d0cb601c44498b2f16de) (ReplayFast.packedGroup 6 0x1e00380118bba0012003c0050d3e460c988807c800b001c01e8029000a15f4995826f0091001e003805b001a01ec29580270a56004429580050012007c2e98019059e00e2002c03d000a010c09c903125520abc0e18e8e800b00cc00880050066005a002c037000a01040ff91070e7a1d7c39d90250e821e9c004801b071a4dfc01d802f0b9248b401f401b8082012c01b800503fe001c3ff80470035012e01b800503fe001c025805b8066006a025d1070e7a1d7c39d902500120e349bf803b0bbe00ba01dc6650075010601980268077017434c403980ba4b7201bc0230081001e0038038804b1e143a14009801200f400490790085002690085d70cde00242f0802501be029c8b6403180a6388a012c0090bae19bc8b6813d0bc2008c94b400980120092014c03b006d00960119201004a45b40258029006251a4a974031a40200948b6804b006200a2025c04b010100c6098805b0cee00c42698a9b1006475c1fb94190d1646ca040d43508861562012c03124020014092916d07de003429580271012009203ec56f040e1542024c5bd0091001e027803d123a1a9c003804f008501ee295801680f33a2c7d1827d1ec901de1c9813480eb4dc447484c6802b10f400a407188120052037c427002901ae216801480cb10ac00a4063885e005202fc4310029016621a801480af10dc00a405588520052029c439002901462058014809b144c00a404b86d602ba024c31309bd011e1f98014803b00745e24005800a05fa021c00514850106002921e807f00140ab403d800a099201dc00527e900e60028d64806f00144a9402f800a3652013c00516c500960028bcc803f00146a7401b800a334200cc0051ae9005e0028d788023323c002c005002e00dc0084017802e00140244017807a1f7c39e8005004626440428df6800b00bc008803d000a014c2698677055a005c00f916d286634a494c894b0166009a00bc005005e0044004d45b1c920d048b64005805e005400284d102de15f42e280171fea038407484a0800b001401c80090019001600280390032532c0178011007a1f7c39e804b195600fc7df910c803300e4002838500f6009c60e802f0022172400a939b000a2d6c1c2803d0fba1e6c0208019007600bc008801b00460014679802517d9006600d8023000a2f5400c8b68808300bc00885c9002a4e6c0028b5b007a1f743cd8c93194a00ee846800c804f001400d802f002200f43f286bd002a00fc01d8041004e31a459993b3194d0106008803d0fca1af400a801b004600149bc8b1327662eaa013c02f00220094013403b805e004401e87dd204a1f7c3a7873d0036008c0028ccb178e01c46444009805e004401e87dd204a1f7c3a7873d0036008c00280090a56332c0388bc6807300bc008803d00721a3c1c2801f02de516c2be85d30b8a03ac1078a2d1136036c50884de807300e40178011003e00f201cc01b0cf6174c2fd9164803f1f7481287df0e9e001488f80391942007c01d403f802200f43f286bd002a006c0028dcd1ade2df49d98cf6805f00bc2ef805f0bfa022c023403b803600148e34039800a0322017c5df000a008c2ec8027005e2e6c9bc804b000a008c58982cf007601940288b8c805f00342ec8005004e14ac6448d6b008635ba013c01b000a00cc665401b804e00bc00d803906fe00f43ef873d0046010404c4039801a006c1d994b08037006c01740378bb20122017c01110ce00bc2ec86a7004e01241bf8196805f00442ec8005148d009e00284d1004e00bc0268a18805f00142688ad6804f009c00884d1000a01bc1b38089263244da013c03f03f60b7c013947309a217f401b8eb700722ed409c80ab23c200bc8144039807200fe013806f007a1f7c39e80230185009e01880230bfa00dc02c4025807a1f7c39e87dd204a1d3c0384019800a335c42a8c92801703bc01f4009800a14ac64440058066002c00280090bfa00dc05480250b1a0b7c013835120c62ed426f91e1253240a2005c1d303f625b40118009000a4e2488d400986ca163433d80050032015430f83850012002c2fe808b2a5202a433f8d4309be1f9499883ef0d7a3b04137925d0c0a07ec31282c522a90026002867b00aa17f402b82f70ca6195401e87dd204a1f7c39e83850b1a00640068063198a334c5d38c61256600248868605199a04942f785cf09c638ec0d54063800a015c00686550cf641dc17b803d0fba40943ef874f0e7a0e142c6801900c627dc76d80a31781018e0358bce80af00f43ee90250b1a19ec002801900aa187c02b80090bfa022c054800d0162018c6458d4b1db63332031d23f0641015e01e87df000a0e140118bcf12da07ec031873d00ad01ae8408c9080c7030406682992066020202bcc910152420202ac057000a0d941c280550c020dd49028cc880ab00141b2805300ae16344a68ccf1aee0094026805507120b7c03b405780c6015c648406380ae018c6bb85c90c8e35ca031c05700462f3a02bd1030fba409402b930b0a6e01ac071802300c501ae88182f1010e4e4a02bd1030fbe001464693e90dde1c6c1c081d3172a07ec74e40559a9a29fc6b14005800a0094011801b0479007ea96930b0a3e0032002c01f000a01ac04e401fa87a00160028033167d0016002806b003e00141b280551399007e02b801f007a)) (q (ReplayFast.packedGroup 6 0x21c000400f8a524d52005c03f0001000e01c8001806e000c0058011013a0024000800300160064008802d003645349ee800f00fa010c02681de801f000c005801100364534000802d00323c1c00780330046014400b8607002a03f4263848f0056402a00bc01b0006002c000802d00323c1c00b91f08037000c005801126220254012801504a2000c00580fd0002006400880550036130c878848d1a25009600a82510006002c07e8001005a006478380110986123c2468026803714dc0144015800200b400780030066006475c805b00e2018402885770c0e0f1c3114001802200048518003001643c4261400180020044001800b011e12fa000c0030016009407e8011192a000c005802501fa0064783801501f64e8400d800f006600440118029098e00bc128800b091e3c1c000800c805f13c402684eb00a247c45e28c3700da0312000cd7f0002168c972859900810096001800b002200944de807500524532012c015001e4cdc0124029811215ba012d3a10006002c00c8f0701f6017c00d803304b600942788ed71bcd00966bf94f514690056001800b002203fc25f84c30112081a007c00300160044007914d0052009400c8009007a047400a8c57187600c462740158006002c008914d27ba00bc00c8015072647c46cb8031809a01447ea402f80223f0c79d81351f8a15746c540159afe01dc6e8400f804a006400880230112012c326800f1ba22fc462b82ef09c229d4843400f8112012c3268003001600640478f07004a00cc00884df09c215bc10383ef024a0054629800f187620240288b2513d241dc4de91dd0106096412e82910a6a03ea00ac089009619342708125011e00940088023002a01445eb8a891b2d0056044804b0c9a0044011801513aa41dc98040158112012c32684e1024a137c1f7856f011e0094001801120e21d0453a878314be005403989bc804b000c00c80110046015c027805d005e0224047804b005a193402880650ade137c27089bd07de04940399071004a0052017c011008e006402b8003001645340248009007a00b49ee80510b0d000e00480370006127401980190022008c01883ef01224dac04f803500d6014c2b28e2304ba09447d0800100ce00ac07d93ef1fae06d401790f122e23f62017c621005e0352015c02b005900d600c803126d6027c0788003093a00cc0088fd500d211dc031825d04b209447d28f670efe00040f19299006a45c4a7b8fc327423e7c0d990aa806b036424d90f102ca3f947e18ee309ea1bda018c003093a00640188fcb1e8601bc7ea8421247212648788fe50ada4f0c2af91f08063000c24e8019006a01ac7e38421247243c42b680a28007006401b80970012000c018803500d63f1c21080db01b201ec05140318006006401b8fcb00de0282001c019006e002401882510002019c042809b18ee01fc12c825d00660044046868b064a000c04f80f100b211dc0358fa51ece0a8427c87172862022c40180bd1d1a06d471d82151fc901660788067012e0c947d08f63054213e438b94311d0e38ec7e88475017a06d42a38fd680630164031800300623f5204dc009012e026a02cc059006a014c71040599f96016471440a380d63f1c24c84971f9a3f3c2ad91f080c701ac0318e28814300f47ea409f9e8601ac79e409d812e12fa03ac03f1d7100a60148074800b03dc002409b81960012036c02900d9025e2d38004812b456400240938052276a048d1830009023e6fa8004811b4a9c00240898d3e0012043c6850009021633880048103176c002407d805233b2016c029005901ee01483ac80f300a41d440718052281a032c029141501860148a0e80bb00a45d6405b8052282202bc02919f101560148c14809f00a460b404b8d120012024c02919dd011e0148cfe808700a467e40419b2214ec6c3403f86da0012015c029009a2f146778ceb23e230446768e9b0cce181c177857709d21f02005c0050bc200142e6803d000a3f7c7e9805f00aa389c7e4825d1f4601042eb825104b238ec0008f651fb6002c01584f9008e3f0416182bb1fc63e742d19002805700147e98fdf00be389c2eb825104b23d9402a8fc91c763f6c00580d70002078c94c825d1f460c947a0802b00120592015c0ef00023b8419481b10586042c7f1400b80520124192847d1fbe017c713805504ba3e8c00082a1007e3d04077800b1dc20ca42789271075e071478d400b805203bc23e81e3054201a40b385ff1d623f040228103008606cc015800b21861c2ca2780610b32049c104404980523f7c02f8e2704ba3e8c00082a109f21c5c0238fc11e8203bc28681ad0759011e150804301de3d02021c7170a1a06cc7a04041800a3f7c02f8e270bba09747418e8b1f4601a412c8f6500f2094400082a103c608d4a18878100c201c47f18041057a0b0c7ce8fc103ce0e4438f404180520c9400082a10c3a486c4748fe11f82070437083b51e8100fe0028fdf003200fc7e9805f00aa389c7e492cd0ac2097474585dd04a209642f58fa300023d9410b8fe2807f006401ec009011d00e61ac8004806f178400240338bae0012017cbc5189e03b46dc4029809e0012013c001118a4b942778edc803f007c0138e3100ae3fca013c05500ca38d200fcfef1c5e017c7f5401b81f601549d040198b9a001200bc04d1fa9) (q (ReplayFast.packedGroup 3 0x340058a32801b01e4004800d001e004400a801701a500560048447010238f409a4011801a01e400480150022137c27286551e620002008c009001e01e4403800b266e0044a8a8134801f003c003c009089a001a00cc44d004600540198020801f01e4014800509ca00dc000c001003d001600488071bc60012006c09101c602449f4807906064e5400c800d003600740bc817b02fa003c29f803b1ffa3d447fc87f50e7a030c04c8045216e460200ecf211e46258429f84ed09de1d448358c508037024400481772476007409a81252916139427081210886036420d40198012151a000c16b0001005e7ab8000802b) (ReplayFast.packedGroup 1 0x3002600040058092800300dc03c800d001200a4003800500320002003c00709c9003604880098012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30152 : (runProg 6 (evenMask 217) (s30152,get4 s30152 0) p30152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3939,(R Z7799 u108 108),(R u1 Z3 1)⟩,⟨Z883,(R Z4826 u12 12),Z883,Z883⟩,⟨(R Z1761 u102 102),(R Z5426 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z2813 126),(R Z6786 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4120 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4947,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6972 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4420 u93 93) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1282 u93 93),Z5044,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2230,(R Z5652 u127 127),Z2230,Z2230⟩,⟨Z3469,Z7284,Z3469,Z3469⟩⟩,⟨⟨Z621,Z4650,Z621,Z621⟩,⟨(R u126 Z1544 126),(R Z5306 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),(R Z5793 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3653,(R (R Z7593 u28 28) u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3999 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R (R Z4850 u12 12) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1816,Z5448,Z1816,Z1816⟩,⟨Z2888,(R Z6840 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z268,(R Z4250 u127 127),Z268,Z268⟩,⟨(R u7 Z1135 7),(R (R Z4968 u93 93) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2036,(R Z5566 u93 93),Z2036,Z2036⟩,⟨(R u126 Z3303 126),Z7061,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4482 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u122 122),Z5215,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u46 Z2302 46),(R Z5680 u109 109),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3519,(R Z7366 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z695,Z4702,Z695,Z695⟩,⟨Z1574,(R Z5338 u93 93),Z1574,Z1574⟩,⟨Z2626,(R Z5821 u109 109),Z2626,Z2626⟩,⟨Z3727,(R Z7690 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4046 u12 12) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R (R Z4880 u12 12) u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1845,(R Z5482 u109 109),Z1845,Z1845⟩,⟨(R u57 Z2941 57),(R Z6865 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4296,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z4993,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u102 102),Z5596,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3341,(R Z7173 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u106 Z484 106),(R Z4528 u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1389,(R Z5239 u109 109),Z1389,Z1389⟩,⟨Z2423,(R Z5706 u127 127),Z2423,Z2423⟩,⟨Z3568,(R (R Z7448 u28 28) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z725 7),(R Z4772 u12 12),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1641,(R Z5364 u102 102),Z1641,Z1641⟩,⟨(R u116 Z2694 116),Z5850,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3786,(R Z7736 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z88,Z4087,Z88,Z88⟩,⟨(R u84 Z1017 84),(R (R Z4903 u12 12) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5510 u93 93) u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3022 57),(R Z6917 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4362,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),(R Z5021 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5626 u109 109),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3386,(R Z7252 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z543,(R Z4618 u127 127),Z543,Z543⟩,⟨Z1433,(R Z5265 u102 102),Z1433,Z1433⟩,⟨(R u46 Z2467 46),(R Z5733 u102 102),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3616,(R Z7491 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z811,(R (R Z4802 u12 12) u102 102),Z811,Z811⟩,⟨(R u65 Z1695 65),(R Z5394 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6741,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3860,(R Z7760 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3971 u127 127),(R Z7827 u108 108),(R u1 Z7 1)⟩,⟨(R Z888 u20 20),(R Z4833 u12 12),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1771,Z5431,Z1771,Z1771⟩,⟨Z2832,(R Z6802 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u84 Z187 84),(R Z4197 u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1108,(R Z4952 u93 93),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R (R Z5536 u93 93) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6995 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4440 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5055 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2236 u108 108),(R Z5657 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3475,(R Z7298 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4663,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1553,(R Z5319 u109 109),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5797,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3663,(R Z7601 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4014 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z910,(R (R Z4854 u12 12) u102 102),Z910,Z910⟩,⟨Z1820,(R Z5455 u102 102),Z1820,Z1820⟩,⟨(R u116 Z2909 116),(R (R Z6844 u28 28) u108 108),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z287,(R Z4259 u93 93),Z287,Z287⟩,⟨(R u7 Z1143 7),(R Z4976 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2046,(R Z5575 u93 93),Z2046,Z2046⟩,⟨(R Z3315 u127 127),Z7090,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z461 u12 12),Z4490,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1358,(R Z5222 u93 93),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5685 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3528,(R (R Z7413 u28 28) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R Z703 u110 110),(R Z4730 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5344 u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2635 u52 52),(R (R Z5827 u109 109) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3746,Z7698,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4884 u12 12),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1851,(R (R Z5487 u109 109) u127 127),Z1851,Z1851⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6878 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4311 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1186,Z4997,Z1186,Z1186⟩,⟨(R Z2082 u102 102),(R Z5601 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3355,(R Z7195 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z493,(R Z4536 u102 102),Z493,Z493⟩,⟨Z1393,(R Z5246 u127 127),Z1393,Z1393⟩,⟨(R Z2449 u109 109),(R Z5719 u102 102),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3575,(R Z7454 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z748 71),(R Z4779 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1655 u80 80),(R Z5368 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5856 u127 127),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3824,(R Z7743 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4093,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1047 u53 53),Z4928,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u46 Z1933 46),(R Z5515 u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3032 57),(R Z6928 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4374 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1227 84),(R Z5028 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2190,(R (R Z5631 u109 109) u127 127),Z2190,Z2190⟩,⟨Z3413,Z7258,Z3413,Z3413⟩⟩,⟨⟨Z575,(R Z4623 u109 109),Z575,Z575⟩,⟨(R u84 Z1438 84),Z5279,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2488,(R Z5738 u102 102),Z2488,Z2488⟩,⟨Z3632,(R Z7535 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z825 1),(R Z4810 u12 12),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5400,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2757 117),Z6750,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3864,(R Z7767 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3983 u12 12),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,(R (R Z4838 u12 12) u102 102),Z895,Z895⟩,⟨Z1790,Z5436,Z1790,Z1790⟩,⟨Z2843,Z6813,Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4210 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R Z4958 u109 109),Z1123,Z1123⟩,⟨(R u71 Z2016 71),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7005 u108 108),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4458,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,(R Z5200 u109 109),Z1317,Z1317⟩,⟨(R Z2240 u108 108),(R (R Z5662 u102 102) u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3495,(R Z7322 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z654,Z4674,Z654,Z654⟩,⟨Z1559,(R Z5327 u93 93),Z1559,Z1559⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5806 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3691,Z7613,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4024 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R (R Z4868 u12 12) u109 109),Z932,Z932⟩,⟨Z1827,(R Z5459 u102 102),Z1827,Z1827⟩,⟨Z2914,Z6849,Z2914,Z2914⟩⟩,⟨⟨(R Z296 u102 102),(R Z4271 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1149 7),(R Z4983 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2054,(R (R Z5586 u93 93) u127 127),Z2054,Z2054⟩,⟨Z3320,(R Z7132 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u106 Z473 106),Z4506,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1370,(R Z5228 u93 93),Z1370,Z1370⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5691,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3545,(R (R Z7419 u80 80) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4743 u12 12) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5352 u102 102),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2642 116),(R Z5835 u109 109),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3763,Z7713,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4889 u12 12),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1860 116),(R Z5493 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2961 121),Z6894,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4323,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1198,(R Z5003 u102 102),Z1198,Z1198⟩,⟨(R Z2105 u42 42),(R Z5606 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3373,(R Z7211 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z518 u12 12),(R Z4547 u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 Z1425 84),Z5251,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5724 u102 102) u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3593,(R Z7458 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z768,(R Z4787 u12 12),Z768,Z768⟩,⟨Z1659,(R Z5382 u109 109),Z1659,Z1659⟩,⟨(R u116 Z2703 116),(R Z5867 u127 127),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3829,(R Z7748 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4099,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1062 117),Z4934,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1947 u54 54),(R (R Z5521 u93 93) u102 102),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3048 121),(R Z6937 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4392 u93 93) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),(R Z5033 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z5637 u127 127),Z2198,Z2198⟩,⟨Z3422,Z7262,Z3422,Z3422⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4638 u109 109),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1461,(R Z5289 u109 109),Z1461,Z1461⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z5745 u102 102),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3639,(R Z7568 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4814 u12 12) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,Z5409,Z1715,Z1715⟩,⟨(R (R u117 Z2767 117) u125 125),Z6757,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3880,Z7777,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3995 u12 12) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R Z4843 u12 12),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1805,Z5441,Z1805,Z1805⟩,⟨(R u117 Z2863 117),Z6832,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4231,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,Z4964,Z1127,Z1127⟩,⟨(R u71 Z2022 71),(R (R Z5561 u93 93) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7031 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4470 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,(R Z5208 u93 93),Z1331,Z1331⟩,⟨Z2259,Z5675,Z2259,Z2259⟩,⟨Z3503,(R Z7356 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z663,Z4686,Z663,Z663⟩,⟨Z1566,(R Z5333 u93 93),Z1566,Z1566⟩,⟨(R u116 Z2599 116),(R Z5816 u127 127),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3697,(R Z7627 u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4030 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R Z4874 u12 12),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1836,Z5475,Z1836,Z1836⟩,⟨(R u116 Z2923 116),Z6858,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4287,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z4988,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2073,Z5591,Z2073,Z2073⟩,⟨Z3328,Z7153,Z3328,Z3328⟩⟩,⟨⟨(R u106 Z479 106),(R (R Z4523 u102 102) u109 109),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1381,(R Z5233 u93 93),Z1381,Z1381⟩,⟨Z2402,Z5696,Z2402,Z2402⟩,⟨Z3550,(R (R Z7440 u80 80) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),(R Z4748 u12 12),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5357,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z5840,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3780,(R Z7727 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4896 u12 12),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1873,Z5501,Z1873,Z1873⟩,⟨Z3018,Z6908,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),Z4344,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,(R Z5007 u102 102),Z1206,Z1206⟩,⟨(R u121 Z2123 121),Z5620,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3380,(R Z7244 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z535,Z4594,Z535,Z535⟩,⟨(R u84 Z1429 84),(R Z5259 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2458 46),(R (R Z5729 u102 102) u109 109),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3610,(R (R Z7470 u80 80) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R Z781 u12 12),(R Z4796 u12 12),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5389 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6723,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3835,(R Z7753 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4112,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,Z4940,Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z5526 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3069 u127 127),(R (R Z6942 u80 80) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4414 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),Z5037,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z5644,Z2212,Z2212⟩,⟨Z3428,(R Z7274 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z609,(R (R Z4645 u109 109) u127 127),Z609,Z609⟩,⟨(R (R Z1472 u30 30) u61 61),Z5300,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),(R (R Z5752 u102 102) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,(R Z7589 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z859,(R (R Z4819 u12 12) u93 93),Z859,Z859⟩,⟨(R u106 Z1746 106),(R (R Z5420 u93 93) u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6772,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,⟨Z3884,Z7788,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3947,(R Z7808 u108 108),(R u1 Z4 1)⟩,⟨Z884,(R (R Z4827 u12 12) u102 102),Z884,Z884⟩,⟨Z1765,(R Z5428 u93 93),Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R Z6788 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u84 Z184 84),Z4191,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4949,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R (R Z5533 u93 93) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6982 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4421,Z387,Z387⟩,⟨Z1288,(R Z5046 u127 127),Z1288,Z1288⟩,⟨Z2232,(R Z5654 u102 102),Z2232,Z2232⟩,⟨Z3470,(R Z7287 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R Z646 u93 93),Z4651,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1545 126),(R Z5312 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5794 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3656,(R Z7594 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4002 u12 12),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,(R (R (R Z4851 u12 12) u102 102) u109 109),Z907,Z907⟩,⟨Z1817,Z5449,Z1817,Z1817⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6841 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z269,(R Z4251 u127 127),Z269,Z269⟩,⟨(R u7 Z1137 7),(R (R Z4971 u93 93) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,(R (R Z5571 u93 93) u127 127),Z2041,Z2041⟩,⟨(R u126 Z3304 126),(R (R Z7072 u28 28) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z436,Z4485,Z436,Z436⟩,⟨(R Z1340 u122 122),Z5216,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u46 Z2304 46),(R Z5681 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3521,Z7367,Z3521,Z3521⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4722,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1584,(R (R Z5339 u93 93) u127 127),Z1584,Z1584⟩,⟨Z2632,(R (R Z5822 u109 109) u127 127),Z2632,Z2632⟩,⟨Z3729,(R Z7692 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4047 u12 12) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z948 84),(R (R Z4881 u12 12) u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1847 116),(R Z5483 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2945 57),Z6866,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4303,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z4994 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u102 102),(R Z5597 u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3351,(R Z7178 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u106 Z485 106),(R Z4530 u102 102),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1390,Z5240,Z1390,Z1390⟩,⟨Z2432,(R Z5707 u127 127),Z2432,Z2432⟩,⟨Z3569,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4773 u12 12) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1650,(R (R Z5365 u102 102) u109 109),Z1650,Z1650⟩,⟨(R u116 Z2695 116),(R Z5851 u127 127),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3787,(R (R Z7737 u28 28) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4090 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z4921,Z1023,Z1023⟩,⟨Z1925,(R Z5512 u93 93),Z1925,Z1925⟩,⟨(R u57 Z3029 57),(R Z6922 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4366 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,Z5023,Z1223,Z1223⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5627 u109 109),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3388,(R (R Z7253 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z544,(R Z4619 u127 127),Z544,Z544⟩,⟨(R u84 Z1434 84),(R Z5266 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u46 Z2469 46),(R Z5735 u102 102),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3617,(R Z7524 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z814 1),(R Z4804 u12 12),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5395 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2713 116),Z6743,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3861,(R Z7762 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3974 u12 12),(R Z7829 u108 108),(R u1 Z9 1)⟩,⟨(R u84 Z891 84),(R Z4835 u12 12),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1773,(R Z5432 u102 102),Z1773,Z1773⟩,⟨Z2833,(R Z6808 u28 28),Z2833,Z2833⟩⟩,⟨⟨Z189,(R Z4199 u93 93),Z189,Z189⟩,⟨Z1114,Z4953,Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R (R Z5537 u93 93) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3201 126),(R Z6996 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4441,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5056 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2237 u108 108),(R Z5658 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3488,(R Z7300 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4666,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1554,Z5320,Z1554,Z1554⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5799,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3672,Z7605,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4018 u12 12) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R (R Z4856 u12 12) u102 102),Z915,Z915⟩,⟨Z1822,(R (R Z5456 u102 102) u109 109),Z1822,Z1822⟩,⟨(R u116 Z2910 116),(R Z6845 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z290,Z4263,Z290,Z290⟩,⟨(R u7 Z1145 7),(R (R Z4978 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,(R (R Z5576 u93 93) u127 127),Z2047,Z2047⟩,⟨Z3317,(R Z7097 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4492,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R Z1363 u28 28),(R Z5223 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5686 u109 109) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3530,(R Z7414 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4731 u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5346,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2637 u52 52),(R Z5829 u109 109),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3752,(R Z7701 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4059,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R Z4886 u12 12),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1854 116),Z5488,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2955 121),(R Z6880 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4312 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1191,Z4999,Z1191,Z1191⟩,⟨Z2083,(R Z5602 u102 102),Z2083,Z2083⟩,⟨Z3357,(R Z7196 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z512,(R Z4542 u102 102),Z512,Z512⟩,⟨Z1421,(R Z5247 u102 102),Z1421,Z1421⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5720 u102 102),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3579,(R Z7455 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z749 71),(R Z4782 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1656 u80 80),(R Z5370 u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 Z2700 116),Z5860,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3826,(R (R Z7744 u28 28) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4095,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),(R Z4929 u109 109),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u46 Z1935 46),(R Z5516 u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3033 57),(R Z6933 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4375 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1232,(R Z5029 u109 109),Z1232,Z1232⟩,⟨Z2194,Z5632,Z2194,Z2194⟩,⟨Z3415,Z7259,Z3415,Z3415⟩⟩,⟨⟨Z586,(R Z4624 u109 109),Z586,Z586⟩,⟨Z1439,(R Z5284 u127 127),Z1439,Z1439⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5740 u102 102),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3633,Z7547,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z827 1),(R Z4811 u12 12),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),(R Z5402 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2758 117),Z6753,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3866,Z7769,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3990 u12 12),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z4840 u12 12),Z897,Z897⟩,⟨Z1791,Z5437,Z1791,Z1791⟩,⟨(R Z2848 u53 53),(R Z6814 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4221 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,Z4959,Z1124,Z1124⟩,⟨(R u71 Z2018 71),(R Z5553 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3231,Z7009,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z418 65),Z4462,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,Z5202,Z1320,Z1320⟩,⟨Z2247,(R Z5672 u109 109),Z2247,Z2247⟩,⟨Z3498,(R Z7333 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u46 Z656 46),Z4681,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1560,(R Z5328 u93 93),Z1560,Z1560⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5810 u127 127),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3692,(R Z7614 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4025 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z4869 u12 12),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1829,(R (R Z5463 u102 102) u127 127),Z1829,Z1829⟩,⟨(R u116 Z2916 116),Z6851,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4272 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1158 71),Z4984,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2055,(R Z5587 u102 102),Z2055,Z2055⟩,⟨Z3321,(R (R Z7133 u28 28) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u106 Z476 106),(R Z4510 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1375,(R Z5229 u93 93),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5692 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3546,(R Z7429 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z713 7),(R Z4744 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z5354,Z1606,Z1606⟩,⟨(R u116 Z2644 116),(R (R Z5836 u109 109) u127 127),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3775,(R Z7714 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4067 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R Z4891 u12 12),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1863 116),Z5496,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2962 121),Z6896,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4326 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1202,(R (R Z5004 u102 102) u109 109),Z1202,Z1202⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5607 u102 102) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3375,(R Z7217 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z522,(R Z4548 u102 102),Z522,Z522⟩,⟨Z1426,Z5252,Z1426,Z1426⟩,⟨Z2454,(R (R Z5725 u102 102) u109 109),Z2454,Z2454⟩,⟨Z3594,(R Z7460 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z774,(R (R Z4788 u12 12) u102 102),Z774,Z774⟩,⟨(R u1 Z1663 1),Z5383,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5868 u127 127),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3830,(R Z7749 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,⟨(R Z1070 u93 93),(R Z4936 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,(R Z5523 u93 93),Z1977,Z1977⟩,⟨(R u121 Z3058 121),(R Z6939 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4394 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1244 57),(R Z5034 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,Z5638,Z2204,Z2204⟩,⟨Z3424,Z7265,Z3424,Z3424⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4642 u109 109),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5290 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R Z5746 u102 102) u127 127),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3641,(R Z7578 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4815 u12 12) u93 93) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,(R Z5411 u127 127),Z1724,Z1724⟩,⟨(R (R u117 Z2769 117) u125 125),Z6759,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3881,(R Z7778 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3996 u12 12) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R Z4846 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1813,(R Z5443 u102 102),Z1813,Z1813⟩,⟨(R u117 Z2864 117),Z6834,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4234,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,(R Z4965 u127 127),Z1128,Z1128⟩,⟨(R u71 Z2023 71),(R (R Z5563 u93 93) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7050,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4477,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u122 122),Z5209,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5677,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3505,(R Z7357 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u46 Z665 46),Z4688,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1568,(R Z5334 u93 93),Z1568,Z1568⟩,⟨(R u116 Z2602 116),(R Z5817 u109 109),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3716,(R Z7645 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4038 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R (R Z4875 u12 12) u127 127),Z943,Z943⟩,⟨(R Z1839 u52 52),Z5478,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2924,(R Z6859 u108 108),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z314 7),Z4290,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),Z4989,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,Z5592,Z2074,Z2074⟩,⟨Z3333,(R Z7154 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z480,(R (R Z4524 u102 102) u109 109),Z480,Z480⟩,⟨Z1384,(R (R Z5234 u93 93) u127 127),Z1384,Z1384⟩,⟨Z2404,(R Z5697 u127 127),Z2404,Z2404⟩,⟨Z3563,(R (R Z7444 u28 28) u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z720 7),(R Z4749 u12 12),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5358,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R Z5842 u127 127),Z2651,Z2651⟩,⟨Z3782,(R Z7733 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4897 u12 12) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1893,(R Z5502 u127 127),Z1893,Z1893⟩,⟨(R u57 Z3019 57),Z6910,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4346,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u20 20),(R Z5009 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2125 121),Z5622,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R Z7248 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z538,Z4598,Z538,Z538⟩,⟨Z1430,(R (R Z5260 u102 102) u109 109),Z1430,Z1430⟩,⟨Z2459,(R (R Z5730 u102 102) u109 109),Z2459,Z2459⟩,⟨Z3613,(R Z7478 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z782,(R (R Z4799 u12 12) u93 93),Z782,Z782⟩,⟨(R u65 Z1689 65),(R Z5390 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2709 116),Z6724,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3854,(R Z7754 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4114,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1082,(R Z4941 u102 102),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z5527 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R Z6945 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R Z4416 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z5039,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,Z5645,Z2215,Z2215⟩,⟨Z3441,Z7275,Z3441,Z3441⟩⟩,⟨⟨Z615,(R (R Z4646 u109 109) u127 127),Z615,Z615⟩,⟨(R u126 Z1539 126),Z5301,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2535 121),(R Z5789 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7590 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z864,(R (R Z4823 u12 12) u93 93),Z864,Z864⟩,⟨(R u106 Z1752 106),(R (R Z5423 u93 93) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6783 u28 28) u80 80),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3886,Z7790,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3963,(R Z7823 u108 108),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R Z4829 u12 12),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1767,(R Z5429 u93 93),Z1767,Z1767⟩,⟨Z2825,(R (R Z6789 u80 80) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z185,Z4193,Z185,Z185⟩,⟨Z1105,Z4950,Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z3106 116),(R Z6992 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4426 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R Z5050 u127 127),Z1296,Z1296⟩,⟨Z2233,(R (R Z5655 u102 102) u109 109),Z2233,Z2233⟩,⟨Z3471,(R Z7289 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z647 u109 109),Z4654,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u126 Z1546 126),Z5315,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),(R (R Z5795 u109 109) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,(R Z7596 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4006 u12 12) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R (R Z4852 u12 12) u102 102),Z908,Z908⟩,⟨Z1818,Z5452,Z1818,Z1818⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6842 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z270,Z4255,Z270,Z270⟩,⟨(R u7 Z1139 7),(R Z4972 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,(R Z5572 u93 93),Z2042,Z2042⟩,⟨(R u126 Z3305 126),(R Z7073 u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z440,Z4486,Z440,Z440⟩,⟨Z1341,Z5219,Z1341,Z1341⟩,⟨Z2310,(R Z5682 u109 109),Z2310,Z2310⟩,⟨Z3522,(R Z7379 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4726 u127 127),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1585,Z5340,Z1585,Z1585⟩,⟨Z2633,(R Z5825 u109 109),Z2633,Z2633⟩,⟨Z3739,(R (R Z7693 u28 28) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R (R (R Z4882 u12 12) u109 109) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1848,(R Z5485 u109 109),Z1848,Z1848⟩,⟨(R u57 Z2946 57),(R Z6874 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4306,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z4995,Z1182,Z1182⟩,⟨(R Z2080 u102 102),(R Z5599 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩,⟨⟨(R u106 Z486 106),(R Z4531 u102 102),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1391,Z5242,Z1391,Z1391⟩,⟨Z2434,(R (R Z5717 u102 102) u109 109),Z2434,Z2434⟩,⟨Z3570,(R (R Z7450 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4776 u12 12) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1653 u80 80),(R Z5366 u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5852 u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3789,(R Z7738 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4091 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1028,Z4925,Z1028,Z1028⟩,⟨Z1928,(R (R Z5513 u93 93) u109 109),Z1928,Z1928⟩,⟨(R u57 Z3030 57),Z6923,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4367 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),Z5024,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5629 u109 109),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3390,(R Z7254 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z545,(R Z4620 u127 127),Z545,Z545⟩,⟨(R u84 Z1435 84),(R (R Z5267 u102 102) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2472,(R Z5736 u102 102),Z2472,Z2472⟩,⟨Z3619,(R Z7526 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z817 1),(R Z4806 u12 12),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R (R Z5396 u109 109) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2746 117),(R Z6744 u108 108),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3862,(R (R Z7763 u28 28) u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3976 u12 12),(R Z7843 u108 108),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),(R Z4836 u12 12),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1787,Z5434,Z1787,Z1787⟩,⟨Z2834,Z6810,Z2834,Z2834⟩⟩,⟨⟨Z194,Z4205,Z194,Z194⟩,⟨Z1118,Z4954,Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R (R Z5539 u93 93) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),(R (R Z6997 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4444,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5196,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2238 u108 108),(R Z5660 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3489,(R Z7302 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z652,(R Z4670 u127 127),Z652,Z652⟩,⟨Z1557,Z5321,Z1557,Z1557⟩,⟨Z2560,Z5800,Z2560,Z2560⟩,⟨Z3689,Z7607,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4020 u12 12) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z4857 u12 12) u102 102),Z917,Z917⟩,⟨Z1823,(R Z5457 u102 102),Z1823,Z1823⟩,⟨(R u116 Z2911 116),(R Z6847 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z294,Z4267,Z294,Z294⟩,⟨(R u7 Z1146 7),Z4979,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R Z5579 u93 93),Z2052,Z2052⟩,⟨Z3318,Z7102,Z3318,Z3318⟩⟩,⟨⟨(R u106 Z470 106),Z4494,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1364 u28 28),(R (R Z5224 u93 93) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5687,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3531,(R Z7416 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z705,(R (R Z4737 u12 12) u93 93),Z705,Z705⟩,⟨(R (R Z1603 u93 93) u127 127),Z5349,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2638 u52 52),(R Z5830 u109 109),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3756,Z7705,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4887 u12 12),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1856 116),Z5489,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2956 121),(R Z6891 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4321,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,Z5000,Z1196,Z1196⟩,⟨(R u57 Z2095 57),(R Z5603 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3359,(R Z7197 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z514 u12 12),(R Z4544 u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1422 84),Z5249,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5722 u102 102),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3589,(R Z7456 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4783 u12 12) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1657 u80 80),(R Z5371 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5861 u127 127),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3827,(R Z7745 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1053 117),Z4930,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,(R Z5519 u93 93),Z1937,Z1937⟩,⟨(R u121 Z3046 121),(R Z6934 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4379 u93 93) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R Z5030 u109 109),Z1235,Z1235⟩,⟨Z2195,Z5633,Z2195,Z2195⟩,⟨Z3417,Z7260,Z3417,Z3417⟩⟩,⟨⟨(R Z593 u80 80),(R Z4631 u109 109),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u84 Z1440 84),(R Z5285 u109 109),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z5741 u102 102),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3635,(R Z7548 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4812 u12 12) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z5403,Z1706,Z1706⟩,⟨(R u117 Z2761 117),(R Z6754 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3868,Z7771,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3991 u12 12),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R (R Z4841 u12 12) u109 109),Z899,Z899⟩,⟨Z1799,Z5438,Z1799,Z1799⟩,⟨(R u117 Z2852 117),Z6830,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4225,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,Z4960,Z1125,Z1125⟩,⟨(R u71 Z2019 71),(R (R Z5559 u93 93) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7018 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4466 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,Z5203,Z1322,Z1322⟩,⟨Z2248,Z5673,Z2248,Z2248⟩,⟨Z3500,(R Z7353 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z657,Z4682,Z657,Z657⟩,⟨Z1562,(R (R Z5329 u93 93) u102 102),Z1562,Z1562⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5814,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3694,Z7615,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4026 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R Z4870 u12 12),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,(R Z5473 u109 109),Z1831,Z1831⟩,⟨Z2920,(R Z6852 u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z304 7),(R Z4284 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z4985,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,Z5589,Z2061,Z2061⟩,⟨Z3322,(R Z7134 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z477,(R Z4518 u102 102),Z477,Z477⟩,⟨Z1378,(R Z5230 u93 93),Z1378,Z1378⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5693,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3547,(R (R Z7434 u28 28) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),(R Z4745 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R Z5355 u109 109),Z1614,Z1614⟩,⟨(R u116 Z2645 116),(R (R Z5837 u109 109) u127 127),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3776,Z7715,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4068 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4892 u12 12),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1866 u108 108),(R Z5498 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2963 121),(R Z6902 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4340 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),(R Z5005 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5617 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3376,(R Z7223 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z525,(R (R Z4550 u102 102) u127 127),Z525,Z525⟩,⟨Z1427,Z5253,Z1427,Z1427⟩,⟨(R u46 Z2455 46),(R (R Z5726 u102 102) u109 109),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3595,(R Z7461 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4791 u12 12) u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1666 1),Z5384,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2706 116),Z6714,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3832,(R (R Z7750 u28 28) u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4104,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1076,Z4937,Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R (R Z5524 u93 93) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R Z6940 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4399 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R (R Z5035 u109 109) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z5641,Z2207,Z2207⟩,⟨Z3425,(R Z7268 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4643 u109 109),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5291 u109 109) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2507,(R Z5750 u102 102),Z2507,Z2507⟩,⟨Z3642,Z7579,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4817 u12 12) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u42 42),(R Z5416 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6760 u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3882,Z7779,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3997 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z4847 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1814,Z5445,Z1814,Z1814⟩,⟨(R Z2876 u127 127),(R Z6835 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4243,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z4966 u93 93),Z1129,Z1129⟩,⟨Z2030,(R (R Z5564 u93 93) u109 109),Z2030,Z2030⟩,⟨(R u126 Z3301 126),(R Z7058 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4478,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u122 122),Z5210,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5678,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3506,(R (R Z7358 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u46 Z670 46),(R Z4690 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1569,(R Z5335 u93 93),Z1569,Z1569⟩,⟨(R Z2611 u122 122),(R Z5818 u109 109),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3719,(R Z7647 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4039 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z944 84),(R (R Z4876 u12 12) u109 109),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1841 u52 52),(R Z5480 u127 127),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2928,Z6862,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z315 7),Z4291,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z4990 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,Z5593,Z2076,Z2076⟩,⟨Z3335,Z7155,Z3335,Z3335⟩⟩,⟨⟨(R u106 Z481 106),(R Z4526 u102 102),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1386,Z5235,Z1386,Z1386⟩,⟨Z2407,(R Z5701 u127 127),Z2407,Z2407⟩,⟨Z3564,(R (R Z7446 u28 28) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4750 u12 12) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1633,Z5360,Z1633,Z1633⟩,⟨Z2665,Z5845,Z2665,Z2665⟩,⟨Z3783,(R Z7734 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4076,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4901 u12 12),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1894 u53 53),(R Z5508 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3020 57),(R Z6913 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4350,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1213 84),(R Z5010 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u106 Z2171 106),(R Z5624 u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3384,(R Z7250 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z540,Z4610,Z540,Z540⟩,⟨(R u84 Z1431 84),(R Z5261 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2461,(R (R (R Z5731 u102 102) u109 109) u127 127),Z2461,Z2461⟩,⟨Z3614,(R (R Z7479 u80 80) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R Z783 u12 12),(R Z4800 u12 12),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5391 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6727 u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3858,(R (R Z7755 u28 28) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4116,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1088,(R Z4944 u109 109),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5529 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6961 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4418 u93 93) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),Z5040,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,(R Z5646 u127 127),Z2226,Z2226⟩,⟨Z3443,Z7277,Z3443,Z3443⟩⟩,⟨⟨Z618,(R (R Z4647 u109 109) u127 127),Z618,Z618⟩,⟨(R u126 Z1541 126),(R Z5302 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5790 u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3649,(R Z7591 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z873,(R (R Z4824 u12 12) u93 93),Z873,Z873⟩,⟨(R u106 Z1753 106),(R Z5424 u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6784 u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨(R Z3895 u12 12),(R Z7791 u108 108),(R Z3895 u12 12),(R Z3895 u12 12)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3967,Z7824,(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R Z4832 u12 12),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1770,(R (R Z5430 u93 93) u127 127),Z1770,Z1770⟩,⟨Z2830,Z6799,Z2830,Z2830⟩⟩,⟨⟨(R u84 Z186 84),Z4195,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1107,(R Z4951 u127 127),Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R (R Z5535 u93 93) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z3115 116),(R Z6994 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4427 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5054,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2234,(R Z5656 u102 102),Z2234,Z2234⟩,⟨Z3472,(R (R Z7297 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4662,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1547 u93 93),(R Z5316 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2548 121),Z5796,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,Z7600,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4008 u12 12) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R (R Z4853 u12 12) u102 102),Z909,Z909⟩,⟨Z1819,(R Z5453 u127 127),Z1819,Z1819⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6843 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z271,Z4256,Z271,Z271⟩,⟨(R u7 Z1141 7),(R Z4974 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,(R Z5574 u93 93),Z2044,Z2044⟩,⟨(R u126 Z3306 126),(R Z7075 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z446,Z4487,Z446,Z446⟩,⟨Z1355,(R Z5221 u127 127),Z1355,Z1355⟩,⟨(R Z2321 u61 61),(R Z5684 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3527,(R Z7392 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4729 u127 127),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1600 u93 93),(R Z5341 u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2634 u52 52),(R Z5826 u109 109),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3742,(R Z7694 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R Z4883 u12 12),Z969,Z969⟩,⟨(R u116 Z1850 116),(R Z5486 u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2947 57),Z6875,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4308,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1184,Z4996,Z1184,Z1184⟩,⟨Z2081,(R (R Z5600 u102 102) u109 109),Z2081,Z2081⟩,⟨Z3353,(R Z7193 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z487,(R Z4535 u102 102),Z487,Z487⟩,⟨Z1392,Z5245,Z1392,Z1392⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5718 u102 102),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3572,(R (R Z7452 u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),(R Z4778 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1654,(R Z5367 u102 102),Z1654,Z1654⟩,⟨(R u116 Z2697 116),Z5855,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3823,(R Z7741 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4092 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4926 u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,(R Z5514 u93 93),Z1931,Z1931⟩,⟨(R u57 Z3031 57),Z6925,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4371 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1226 84),Z5026,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2189,(R Z5630 u109 109),Z2189,Z2189⟩,⟨Z3412,(R Z7256 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z574,(R Z4621 u109 109),Z574,Z574⟩,⟨(R u84 Z1437 84),(R Z5277 u109 109),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2479 u64 64),(R (R Z5737 u102 102) u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3620,(R (R Z7527 u28 28) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),(R Z4807 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5397,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2749 117),(R Z6749 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3863,(R (R Z7765 u28 28) u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3982 u12 12),(R Z7845 u108 108),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R (R Z4837 u12 12) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1788,(R Z5435 u109 109),Z1788,Z1788⟩,⟨Z2842,Z6811,Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4207,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z4955 u102 102),Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R (R Z5540 u93 93) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3208 126),Z7002,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4449,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1315,(R Z5197 u102 102),Z1315,Z1315⟩,⟨(R Z2239 u108 108),(R Z5661 u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3491,(R (R Z7303 u80 80) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z653,(R Z4671 u127 127),Z653,Z653⟩,⟨Z1558,Z5324,Z1558,Z1558⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5804,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3690,(R Z7608 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4022 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R (R (R Z4858 u12 12) u102 102) u127 127),Z928,Z928⟩,⟨Z1825,(R Z5458 u102 102),Z1825,Z1825⟩,⟨Z2912,Z6848,Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),(R Z4270 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1148 7),(R Z4980 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2053,(R (R Z5580 u93 93) u127 127),Z2053,Z2053⟩,⟨Z3319,Z7123,Z3319,Z3319⟩⟩,⟨⟨Z472,Z4502,Z472,Z472⟩,⟨(R Z1365 u28 28),(R (R Z5227 u93 93) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5688,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3534,(R Z7418 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4740 u12 12) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),(R Z5351 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2640 116),(R (R Z5831 u109 109) u127 127),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3762,(R Z7708 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4062,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4888 u12 12) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1857,Z5491,Z1857,Z1857⟩,⟨(R u121 Z2957 121),Z6892,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4322,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,(R Z5001 u127 127),Z1197,Z1197⟩,⟨(R u57 Z2097 57),(R Z5605 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3372,(R (R Z7198 u80 80) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z515 u12 12),(R Z4546 u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1423,(R Z5250 u109 109),Z1423,Z1423⟩,⟨(R Z2452 u127 127),(R Z5723 u102 102),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3591,(R (R Z7457 u80 80) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z761,(R Z4786 u12 12),Z761,Z761⟩,⟨(R Z1658 u80 80),(R (R Z5372 u102 102) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5862 u127 127),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3828,(R Z7747 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4098,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1056 117),Z4932,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u46 Z1939 46),(R (R Z5520 u93 93) u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z3047 121),(R (R Z6936 u28 28) u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4380 u93 93) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R Z5031 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z5635,Z2196,Z2196⟩,⟨Z3418,(R Z7261 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4637 u109 109),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1443,(R Z5287 u109 109),Z1443,Z1443⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z5742 u102 102) u127 127),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3637,(R Z7557 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4813 u12 12) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5407 u127 127),Z1712,Z1712⟩,⟨(R (R u117 Z2766 117) u125 125),Z6756,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3875,(R Z7772 u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3994 u12 12) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z4842 u12 12),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1802,Z5440,Z1802,Z1802⟩,⟨(R u117 Z2855 117),Z6831,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4227,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,Z4963,Z1126,Z1126⟩,⟨(R u71 Z2021 71),(R (R Z5560 u93 93) u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7019,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4467 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,(R Z5207 u127 127),Z1326,Z1326⟩,⟨Z2250,Z5674,Z2250,Z2250⟩,⟨Z3501,(R Z7355 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u46 Z659 46),Z4683,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1563,(R (R Z5332 u93 93) u109 109),Z1563,Z1563⟩,⟨(R u116 Z2598 116),(R Z5815 u127 127),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3696,(R Z7623 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4027 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z4873 u12 12),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1833,Z5474,Z1833,Z1833⟩,⟨(R u116 Z2921 116),Z6856,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4286,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z4986,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2064,(R Z5590 u109 109),Z2064,Z2064⟩,⟨Z3326,Z7147,Z3326,Z3326⟩⟩,⟨⟨Z478,(R Z4520 u102 102),Z478,Z478⟩,⟨Z1379,(R Z5232 u93 93),Z1379,Z1379⟩,⟨Z2401,Z5695,Z2401,Z2401⟩,⟨Z3548,(R Z7437 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),(R Z4746 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5356,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),Z5838,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3778,(R Z7723 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4895 u12 12),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1871,Z5500,Z1871,Z1871⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6904,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4342,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u20 20),(R Z5006 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5619,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3378,(R Z7238 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z529,(R Z4590 u109 109),Z529,Z529⟩,⟨(R u84 Z1428 84),(R Z5257 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 Z2456 46),(R (R Z5727 u102 102) u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3596,(R (R Z7464 u80 80) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R Z780 u12 12),(R Z4792 u12 12),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1668 1),Z5387,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6716 u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3833,(R Z7751 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4111,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1077,(R Z4938 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z5525 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3060 121),(R Z6941 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4411 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),Z5036,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,(R Z5642 u127 127),Z2210,Z2210⟩,⟨Z3427,Z7273,Z3427,Z3427⟩⟩,⟨⟨Z599,(R Z4644 u109 109),Z599,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5297 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R (R Z5751 u102 102) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R Z7588 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4818 u12 12) u93 93) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1740 106),(R Z5419 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6761,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3883,(R Z7787 u108 108),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3998 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R (R Z4848 u12 12) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1815,Z5447,Z1815,Z1815⟩,⟨Z2878,(R Z6839 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z247,Z4248,Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z4967 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2033,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2033,Z2033⟩,⟨(R u126 Z3302 126),Z7059,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4479,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1338 u122 122),(R Z5211 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 Z2299 46),(R Z5679 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3517,(R Z7359 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z683,(R Z4691 u127 127),Z683,Z683⟩,⟨Z1571,(R Z5337 u93 93),Z1571,Z1571⟩,⟨Z2613,(R Z5820 u109 109),Z2613,Z2613⟩,⟨Z3725,(R (R Z7648 u28 28) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4042 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R (R Z4877 u12 12) u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1842 u52 52),(R Z5481 u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2939 57),Z6864,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4294,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z4991 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u102 102),Z5595,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3339,(R Z7167 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u106 Z482 106),(R Z4527 u102 102),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1388,(R Z5236 u102 102),Z1388,Z1388⟩,⟨Z2413,Z5705,Z2413,Z2413⟩,⟨Z3566,(R (R Z7447 u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),(R Z4771 u12 12),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1634,(R Z5362 u127 127),Z1634,Z1634⟩,⟨(R u116 Z2693 116),(R Z5846 u127 127),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3784,(R Z7735 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z87,(R Z4080 u102 102),Z87,Z87⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4902 u12 12) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u117 Z1909 117),(R Z5509 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3021 57),Z6916,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,Z4359,Z334,Z334⟩,⟨(R u84 Z1219 84),(R (R Z5011 u102 102) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5625 u109 109),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3385,(R Z7251 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z541,Z4614,Z541,Z541⟩,⟨Z1432,(R Z5263 u102 102),Z1432,Z1432⟩,⟨Z2463,(R Z5732 u102 102),Z2463,Z2463⟩,⟨Z3615,(R Z7482 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R Z784 u12 12),(R Z4801 u12 12),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5392 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6731,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3859,(R (R Z7759 u28 28) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4119 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4945,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5530 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6964,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4419 u93 93) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R Z5041 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,(R Z5651 u127 127),Z2228,Z2228⟩,⟨Z3446,(R Z7283 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z620,(R (R Z4648 u109 109) u127 127),Z620,Z620⟩,⟨(R u126 Z1542 126),Z5305,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2541 121),(R Z5791 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7592 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z882,(R (R (R Z4825 u12 12) u93 93) u127 127),Z882,Z882⟩,⟨(R u106 Z1758 106),(R Z5425 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2809 126),(R Z6785 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3923,Z7798,Z3923,Z3923⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30152 ok30152)
