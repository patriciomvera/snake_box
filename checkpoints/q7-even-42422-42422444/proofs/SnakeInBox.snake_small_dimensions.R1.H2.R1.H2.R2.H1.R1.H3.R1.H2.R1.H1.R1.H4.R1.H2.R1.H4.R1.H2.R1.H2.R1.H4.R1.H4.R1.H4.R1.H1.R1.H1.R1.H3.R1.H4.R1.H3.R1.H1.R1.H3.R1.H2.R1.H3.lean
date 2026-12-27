import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s14626 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 891795195497594902) (lf 286731) (lf 286731)) (lf 126458200121478) (lf 3424567) (lf 8265006135112823734324)) (node (lf 1482899) (lf 8120901705) (lf 1116978477548142599) (lf 9150593966940080570422)) (node (lf 127005875298467) (lf 1630363545428901930) (lf 1008923973335646294) (lf 1116998268758032448)) (node (lf 3691421747) (lf 8121147479) (lf 85768618442780) (lf 128651317035108))) (node (node (node (lf 1630343) (lf 1071961176328224810) (lf 1630343) (lf 1630343)) (lf 1941707) (lf 3195211) (lf 8486466143189543338036)) (node (lf 85772310036618) (lf 53332689952801) (lf 864790088797028363) (lf 117653516124218)) (node (lf 1417261) (lf 16175177901) (lf 126452897726564) (lf 1080987063388209224)) (node (lf 1499191) (lf 17181909238) (lf 1080949679992897564) (lf 630578720528236552))) (node (node (lf 139275) (lf 14966972615) (lf 3457387) (lf 8855491096656953032756)) (node (lf 1318945) (lf 15504007331) (lf 100064618414134) (lf 126450683117626)) (node (lf 8707709976289488437388) (lf 132507192058031) (lf 1117024658312331376) (lf 1008923970986836054)) (node (lf 12953559221) (lf 3195139) (lf 864785693166534700) (lf 7305703361494888349704))) (node (node (lf 3288604689) (lf 103367511432038939215151174) (lf 3383707) (lf 9150449851752004452406)) (node (lf 12013854883) (lf 1071983720075411622) (lf 8456192011) (lf 105561572573248)) (node (lf 11216124826914795126800) (lf 1085498367919390896) (lf 819740902544556060) (lf 1035951066443448416)) (node (lf 12953575585) (lf 3309863) (lf 94566456524844) (lf 855775198061051916)))) (node (node (node (node (lf 1204363) (lf 909831588668850202) (lf 1204363) (lf 1204363)) (lf 48933166964745) (lf 3440955) (lf 9150449850652492824628)) (node (lf 3691241495) (lf 1654938) (lf 85770362912779) (lf 100064014663734)) (node (lf 1368201) (lf 131407411962027) (lf 1080981567373705302) (lf 9150639008433912496192)) (node (lf 12148170915) (lf 8523800631) (lf 1116978477548503068) (lf 9150639029324633423974))) (node (node (node (lf 221195) (lf 1071965575716913222) (lf 221195) (lf 221195)) (lf 1712269) (lf 3424599) (lf 8486511179185817124916)) (node (lf 1279039888305635340) (lf 141302345490641) (lf 1008905279020367879) (lf 131948912115770)) (node (lf 1351106279510458404) (lf 69826572574827) (lf 131948912345099) (lf 128649974808648)) (node (lf 1499317) (lf 17181802684) (lf 9150638988642703196188) (lf 7305586267904576503816))) (node (node (lf 1187979) (lf 62128917192777) (lf 3482023) (lf 1116991672091082804)) (node (lf 53330676293661) (lf 1892455) (lf 1080963973643681803) (lf 1117019159478976570)) (node (lf 3154468903) (lf 1080995317913600174) (lf 136348771008632) (lf 1008923972731666518)) (node (lf 12685058205) (lf 3383707) (lf 1035922479140896812) (lf 7674737322161552801800))) (node (node (lf 14026940557) (lf 135254830145686) (lf 3506559) (lf 100062269603894)) (node (lf 8338730055520019054755) (lf 8121016421) (lf 105559827677195) (lf 8634040102376557953088)) (node (lf 16174686383) (lf 974947) (lf 1053928081825677340) (lf 9150621011627589025888)) (node (lf 12953460897) (lf 3440941) (lf 1116987274044571692) (lf 1071961174314958860)))) (node (node (node (node (lf 872488965) (lf 7674737335355692335136) (lf 872488965) (lf 872488965)) (lf 5436416009) (lf 3375425) (lf 98962757976116)) (node (lf 117657878806662) (lf 12913153249393488019486) (lf 864785690750451723) (lf 9150639002936354357302)) (node (lf 96768164659336) (lf 1071986469458690218) (lf 123152013983755) (lf 117654455763016)) (node (lf 1482805) (lf 16712130775) (lf 9150548916650155622428) (lf 1117021358905032810))) (node (node (node (lf 1269899) (lf 909835982286176326) (lf 1269899) (lf 1269899)) (lf 6375989319) (lf 3490145) (lf 1008905281033994292)) (node (lf 12684894365) (lf 140752589668560) (lf 1053941277911760948) (lf 1035945568885194810)) (node (lf 103915728511141) (lf 69826438324271) (lf 8456536075) (lf 1080990361923141704)) (node (lf 1581237) (lf 210015244632158) (lf 8264952087519248678956) (lf 855771899257683976))) (node (node (lf 1433739) (lf 1080987069898670224) (lf 3408249) (lf 100062269489206)) (node (lf 123156108116112) (lf 61029808136231) (lf 4832313355) (lf 136347898544186)) (node (lf 12819226795) (lf 7584210993) (lf 8264952078723155656732) (lf 117656200708182)) (node (lf 12886466734) (lf 3244303) (lf 8265105209906579554348) (lf 936823495189987336))) (node (node (lf 14027071633) (lf 66526963769431) (lf 810733698323546123) (lf 1116992771199664182)) (node (lf 55528894275589) (lf 8121016393) (lf 105561572507659) (lf 1008911876358930496)) (node (lf 16174686381) (lf 679987) (lf 864776895194464284) (lf 1080987064327864416)) (node (lf 1630279) (lf 3211569) (lf 819754096684089396) (lf 8191075027137100775446)))) (node (node (node (node (lf 581639) (lf 891802892078989348) (lf 581639) (lf 581639)) (lf 1695947) (lf 3547567) (lf 1116991671688036404)) (node (lf 5972877321) (lf 1843297) (lf 1116987274916986924) (lf 963875879145439290)) (node (lf 783720904639398026) (lf 16175177963) (lf 1117015861950873696) (lf 1117010363385823304)) (node (lf 20669964324) (lf 16577650871) (lf 8855446047466539712540) (lf 6051162634893771505672))) (node (node (lf 9887652990688889487364) (lf 16040730831) (lf 3424613) (lf 1116991671688265780)) (node (lf 2214846487) (lf 6913040483) (lf 1116991671687872523) (lf 1035951066443415610)) (node (lf 8707709976289488486564) (lf 132507192090855) (lf 1080992560946429963) (lf 1117021358502264904)) (node (lf 172627285393450) (lf 17248952545) (lf 1008900880973905964) (lf 6272631650169745866760))) (node (node (lf 1695919) (lf 52232775721031) (lf 3187075) (lf 7896071254737473241142)) (node (lf 11476967587) (lf 135805726941351) (lf 128649974464523) (lf 1035933474257174592)) (node (lf 35737416622125) (lf 132507057660081) (lf 819740897981153308) (lf 1035945570495938646)) (node (lf 21475369008) (lf 3440925) (lf 9150593961442522431532) (lf 7453178237092054122508))) (node (node (lf 1269907) (lf 8120901719) (lf 85768618082315) (lf 8486466144289054965814)) (node (lf 1368103) (lf 8121098313) (lf 126452897726536) (lf 1008911878103760960)) (node (lf 16174817457) (lf 1859763) (lf 9150449837458353291292) (lf 1117019159478976612)) (node (lf 98531217821735768159698950) (lf 3473717) (lf 1116991671687921716) (lf 891817189890899990))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8191246163922941165590) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1035945575865442438) (lf 3522871) (lf 864790091213045812)) (node (lf 1482909) (lf 14966939803) (lf 1116978478555529244) (lf 1035927976699265078)) (node (lf 8486322024707295297670) (lf 1630361895557480490) (lf 1035945568885194759) (lf 105561572802624)) (node (lf 3959857203) (lf 8121147447) (lf 1035913683047874588) (lf 1117024657037197412))) (node (node (node (lf 9664798854) (lf 891809489148756016) (lf 9664798854) (lf 9664798854)) (lf 1663117) (lf 3342667) (lf 9150548929844295155764)) (node (lf 1286173) (lf 6510288929) (lf 98965106786356) (lf 123151745351738)) (node (lf 26941055131685) (lf 1941677) (lf 126450683117579) (lf 1117015860944044104)) (node (lf 1396180759362289702) (lf 2105581) (lf 1116978477548732444) (lf 6051207670890045292552))) (node (node (lf 385035) (lf 16040714439) (lf 3539307) (lf 9150639001836842729524)) (node (lf 53330676293663) (lf 15772442787) (lf 1008906378532012043) (lf 131948912345146)) (node (lf 3288719403) (lf 131407411994831) (lf 131950456062064) (lf 8486511197877514797142)) (node (lf 12953559213) (lf 3318163) (lf 9150449846254446313516) (lf 792708307113869320))) (node (node (lf 9731940489) (lf 103367511405016791359471638) (lf 3408255) (lf 864791192469504054)) (node (lf 15235080355) (lf 1108012517094375590) (lf 105562176553024) (lf 8265105220901695832128)) (node (lf 11879702701) (lf 9445818464107209818288) (lf 864776894657544220) (lf 1080987063388242016)) (node (lf 17248559295) (lf 3326247) (lf 9150620983040286703660) (lf 855777397084340236)))) (node (node (node (node (lf 1335435) (lf 936853186835775520) (lf 1335435) (lf 1335435)) (lf 4899528713) (lf 3473723) (lf 864790092957876276)) (node (lf 5838921751) (lf 794653) (lf 810742494416699403) (lf 8855473083357955145782)) (node (lf 1450149) (lf 131407411765419) (lf 1117010364392734806) (lf 9150666030031676768320)) (node (lf 12148170899) (lf 7986798647) (lf 85770363273244) (lf 9150666050922397696102))) (node (node (node (lf 352267) (lf 114361960693840) (lf 352267) (lf 352267)) (lf 129756332376204) (lf 3244383) (lf 8634085131775761973300)) (node (lf 10805813403) (lf 123710025113761) (lf 1008905279020367883) (lf 136347495497786)) (node (lf 1351106279510458380) (lf 69826572574823) (lf 136347495727115) (lf 131948912345160)) (node (lf 1581239) (lf 1720444884563640414) (lf 9150666010240467468316) (lf 675614716802023432))) (node (node (lf 1187975) (lf 16174948559) (lf 3424627) (lf 864791188308705334)) (node (lf 6510092321) (lf 7449927751) (lf 1116992771199516683) (lf 126452293746746)) (node (lf 12819243183) (lf 1080995317645164718) (lf 9150359765465805717532) (lf 1035945568885309526)) (node (lf 12684992669) (lf 3178765) (lf 1053936877918814252) (lf 891787498916200456))) (node (node (lf 10805715081) (lf 135254360244374) (lf 3539327) (lf 1035927976699035702)) (node (lf 1351717) (lf 6913040457) (lf 1035933474257109003) (lf 8855401031261475225664)) (node (lf 132504104607919) (lf 974899) (lf 1080949679992553500) (lf 1035951068054077536)) (node (lf 141300197630113) (lf 3457325) (lf 7084369478396991160372) (lf 891789697939456012)))) (node (node (node (node (lf 2483134469) (lf 891800693055733792) (lf 2483134469) (lf 2483134469)) (lf 5973286921) (lf 3408193) (lf 1035926877187407924)) (node (lf 117659959222406) (lf 15101321431) (lf 1035922479140667403) (lf 9150666024534118629430)) (node (lf 1400875) (lf 1071986469458493610) (lf 1035951066443415563) (lf 1035945568885194824)) (node (lf 169328347856932) (lf 16712130743) (lf 963856090620674076) (lf 1117024657439916144))) (node (node (node (lf 1400971) (lf 936857580050448454) (lf 1400971) (lf 1400971)) (lf 7449862223) (lf 3514795) (lf 1035926877187637300)) (node (lf 103914654638221) (lf 123709957996704) (lf 1053941278180196404) (lf 1117010363385823290)) (node (lf 97318390243469) (lf 69826438291535) (lf 1080990361923141643) (lf 1117019159478976584)) (node (lf 2039989) (lf 17249018097) (lf 9150395803058917769260) (lf 7305631303900850290696))) (node (node (lf 1695883) (lf 5839151171) (lf 3424633) (lf 1116992771199549494)) (node (lf 123158188531868) (lf 131407143526599) (lf 123154631229498) (lf 963875879145504832)) (node (lf 16040452267) (lf 132507192107217) (lf 8633886960198017777692) (lf 8634112172065223917654)) (node (lf 105565935550638) (lf 3260687) (lf 8486466138791496826924) (lf 999873890375893000))) (node (node (lf 14027202705) (lf 6510288983) (lf 85770967138332) (lf 100064014434358)) (node (lf 11611185315) (lf 8121098341) (lf 117656804573256) (lf 8486511185782886891584)) (node (lf 106114751766673) (lf 1666396739890462770) (lf 7896071240443822080028) (lf 1117015861346893920)) (node (lf 47833655337027) (lf 3375413) (lf 864790088797077556) (lf 855775198732140566)))) (node (node (node (node (lf 1122439) (lf 891817190964641830) (lf 1122439) (lf 1122439)) (lf 15772278987) (lf 3211591) (lf 98964502806580)) (node (lf 5972959241) (lf 6510338081) (lf 94566456066059) (lf 1008911876090232890)) (node (lf 1053937981860438154) (lf 1941739) (lf 1117015860944044043) (lf 117656200593480)) (node (lf 1482931) (lf 2039929) (lf 9150593952646429409308) (lf 6272523563778688778248))) (node (node (lf 11611021453) (lf 13893198023) (lf 3457381) (lf 98964503035956)) (node (lf 6375612447) (lf 7181475939) (lf 98964502642699) (lf 1080987063388209210)) (node (lf 8707655931444491223180) (lf 132507192090831) (lf 1117021358502264843) (lf 1117024657037197384)) (node (lf 172627285393434) (lf 17248952513) (lf 1116987273641410604) (lf 738665111585325064))) (node (node (lf 927837190414745734) (lf 52232775720983) (lf 3219847) (lf 864791190724673590)) (node (lf 12013838499) (lf 135805189808295) (lf 131948912001035) (lf 1053947873035092032)) (node (lf 35737416605713) (lf 141303419117745) (lf 7084369465202851627036) (lf 9150639020528540401750)) (node (lf 21475368992) (lf 3522845) (lf 1035922479141126188) (lf 693631314334793740))) (node (node (lf 1466515) (lf 66526963769417) (lf 1035913683047514123) (lf 9150548930943806783542)) (node (lf 10847144907794593103878) (lf 1925227) (lf 126450682888203) (lf 1035933474257403968)) (node (lf 16174686353) (lf 16510632114) (lf 864776898818342940) (lf 126452293746788)) (node (lf 127008023109831) (lf 3522869) (lf 98964502691892) (lf 104463671689238))))) (node (node (node (node (node (lf 1204359) (lf 8781541974282720559126) (lf 1204359) (lf 1204359)) (lf 5436416071) (lf 3359035) (lf 8486367063997741006900)) (node (lf 12080873618) (lf 1818826) (lf 1116978477548142603) (lf 1080963973644058678)) (node (lf 1368229) (lf 13355938164155175485482) (lf 1035945571099918422) (lf 9150620994035402981440)) (node (lf 3959873587) (lf 8523800679) (lf 1053928081825792028) (lf 131949851967588))) (node (node (node (lf 1138699) (lf 108864402554950) (lf 1138699) (lf 1138699)) (lf 15906463885) (lf 3359063) (lf 963869284760207412)) (node (lf 2214830107) (lf 53332287299617) (lf 98960878764043) (lf 6711476282)) (node (lf 26941055131661) (lf 1957999) (lf 131948912345095) (lf 123153758814280)) (node (lf 1396180759362289686) (lf 2105533) (lf 85770363502620) (lf 6124994647185017716744))) (node (node (lf 647179) (lf 16040845519) (lf 3285391) (lf 1053941277307781172)) (node (lf 4362346525) (lf 128658297348258) (lf 100062269456395) (lf 136347495727162)) (node (lf 3288719399) (lf 1080995317913796814) (lf 131949851967499) (lf 8634085150467459645526)) (node (lf 12953559197) (lf 3449251) (lf 963864884029227052) (lf 104462732165128))) (node (node (lf 10805715085) (lf 122609976533143) (lf 3441023) (lf 963870381587365942)) (node (lf 12013887651) (lf 1108016365720617126) (lf 963875882433953856) (lf 963875880085143616)) (node (lf 106114751783085) (lf 1153054011731607728) (lf 85766739279900) (lf 1117015860944076896)) (node (lf 12953559217) (lf 3375405) (lf 9150638997438796218412) (lf 891817189219811340)))) (node (node (node (node (lf 1335443) (lf 104464342777888) (lf 1335443) (lf 1335443)) (lf 5973352521) (lf 3522875) (lf 963869282075738164)) (node (lf 118209782145171) (lf 1826911) (lf 819749693805658123) (lf 9150620988537844842550)) (node (lf 1351817) (lf 129207851638955) (lf 1117010363385823243) (lf 1116998269160849472)) (node (lf 12282388643) (lf 7986667575) (lf 8265105201110486532124) (lf 1117019159881777254))) (node (node (node (lf 614411) (lf 999913479236993104) (lf 614411) (lf 614411)) (lf 5302214727) (lf 3277151) (lf 8855446060660679245876)) (node (lf 10537361549) (lf 141302345490593) (lf 98962757812235) (lf 8456306746)) (node (lf 1351104630041640972) (lf 69826438324327) (lf 136348770959460) (lf 136347495727176)) (node (lf 16711688375) (lf 210015244697710) (lf 1116978477951549468) (lf 8191029983444245594120))) (node (node (lf 1433745) (lf 16175079633) (lf 3252619) (lf 100060390441014)) (node (lf 123708011454621) (lf 7449927719) (lf 100064014286859) (lf 1117021358502264890)) (node (lf 16040468655) (lf 1076488969238724782) (lf 7084360458003596869660) (lf 1080981565830103126)) (node (lf 864795044384964764) (lf 3195149) (lf 1116987273641525292) (lf 8191246156226359771144))) (node (node (lf 14026940553) (lf 1108007568553853078) (lf 94567060045835) (lf 1053942375476953142)) (node (lf 55528894275619) (lf 8121098343) (lf 1053947873035026443) (lf 9150548936441364922432)) (node (lf 12953460909) (lf 811091) (lf 1116978477548388380) (lf 9150639026026098540640)) (node (lf 9445602264933595480224) (lf 3522861) (lf 819754093060210740) (lf 936825694213242892)))) (node (node (node (node (lf 1105927) (lf 999887084515426336) (lf 1105927) (lf 1105927)) (lf 1663051) (lf 3440961) (lf 1053941275965325364)) (node (lf 2214780937) (lf 14967038159) (lf 1116987273641295879) (lf 1116992771602710582)) (node (lf 58827831877675) (lf 1062978719843958954) (lf 1053965465221333003) (lf 1053959967663112264)) (node (lf 20669964338) (lf 16577781975) (lf 1008892085149630492) (lf 5534653800828964536328))) (node (node (node (lf 1663115) (lf 8191291226307494019142) (lf 1663115) (lf 1663115)) (lf 14027448519) (lf 3539297) (lf 1053941275965554740)) (node (lf 12684861581) (lf 140752589668512) (lf 1080962875676033076) (lf 117656200593466)) (node (lf 103915728511117) (lf 69826438291503) (lf 1117019160485757030) (lf 126452293746760)) (node (lf 2040001) (lf 17249018081) (lf 819749695013699628) (lf 7674566185375712411656))) (node (node (lf 1433735) (lf 5839151123) (lf 3449251) (lf 100064014319670)) (node (lf 123158188531856) (lf 127008828350631) (lf 6711361547) (lf 1008911876090298432)) (node (lf 16040452263) (lf 141303419363537) (lf 9150395794262824747036) (lf 8855473100950141190230)) (node (lf 12819284142) (lf 3293455) (lf 9150548925446248644652) (lf 1071931485487562760))) (node (node (lf 7674638256168252833928) (lf 66526426882121) (lf 85765799510027) (lf 8265105215404137693238)) (node (lf 12148121765) (lf 7584129097) (lf 123154362794056) (lf 8855446067257749012544)) (node (lf 132504104607917) (lf 2023651) (lf 864776897073512476) (lf 1053968763756265572)) (node (lf 47834058006599) (lf 3391797) (lf 98960878813236) (lf 7305658333195195957270)))) (node (node (node (node (lf 1237127) (lf 1071961176059789350) (lf 1237127) (lf 1237127)) (lf 1925323) (lf 3227975) (lf 8265105214304626065460)) (node (lf 1269787) (lf 53332690018385) (lf 819754091852234763) (lf 105559827677242)) (node (lf 1053936882281627786) (lf 15906726061) (lf 1117015862219309152) (lf 123152013983816)) (node (lf 1548469) (lf 206716307161176) (lf 1008892086894460956) (lf 7305541231908302716936))) (node (node (lf 11611119757) (lf 14966972619) (lf 3539301) (lf 8634112153373526245428)) (node (lf 2080595991) (lf 7181492323) (lf 100059450884107) (lf 1117015860944044090)) (node (lf 8707709976289488486540) (lf 132507192090799) (lf 1117021359777448042) (lf 131949851967560)) (node (lf 172627285327898) (lf 17248821441) (lf 864785691287486508) (lf 6272640657369000624136))) (node (node (lf 3288473613) (lf 48934106488855) (lf 3416479) (lf 8486367065097252634678)) (node (lf 15235063971) (lf 1108016365720846534) (lf 136347495383051) (lf 1080969471201968192)) (node (lf 62126769446957) (lf 1153054011731837136) (lf 819740898920677404) (lf 9150666042126304673878)) (node (lf 175926222913568) (lf 3162407) (lf 1080958476085919788) (lf 720652912099065868))) (node (node (lf 10403111059) (lf 6510288969) (lf 1053928081825431563) (lf 1008906378800791606)) (node (lf 15503515811) (lf 1630363545429098570) (lf 136348502523976) (lf 1053947873035321408)) (node (lf 132504104607889) (lf 2023543) (lf 963856087936204828) (lf 1080992560946430052)) (node (lf 117661570228358) (lf 3359031) (lf 864790089333997620) (lf 999903580947988502))))) (node (node (node (node (node (lf 1335431) (lf 855771900465643546) (lf 1335431) (lf 1335431)) (lf 5973286983) (lf 3391803) (lf 8633941016587685855284)) (node (lf 1237015) (lf 1818778) (lf 1116978478823964700) (lf 1116992771199893558)) (node (lf 1450151) (lf 131407546245347) (lf 1053959967663112203) (lf 1035933475868033088)) (node (lf 12282405043) (lf 8523800663) (lf 1080949679992668188) (lf 136347898544228))) (node (node (node (lf 106507) (lf 999907981678854214) (lf 106507) (lf 106507)) (lf 1941713) (lf 3408215) (lf 1008905279289163828)) (node (lf 2214830093) (lf 12986944728738332016672) (lf 963869282075574283) (lf 128649974579258)) (node (lf 26941055082509) (lf 62129856929895) (lf 131950455947364) (lf 126450683117640)) (node (lf 9076653868811560468630) (lf 1941693) (lf 9150620974244193681436) (lf 855766401699463176))) (node (node (lf 81605370723245044590002182) (lf 1712209) (lf 3342703) (lf 9150666023434607001652)) (node (lf 6509830173) (lf 195719848542244) (lf 1080963975187660854) (lf 8456536122)) (node (lf 7449485359) (lf 1080995317913796782) (lf 136347898544139) (lf 8855446079352376918102)) (node (lf 12685058221) (lf 3547567) (lf 1008900880974020652) (lf 999903580008464392))) (node (node (lf 11879456909) (lf 122060220711062) (lf 3473791) (lf 1008906378532159542)) (node (lf 15235113123) (lf 7584145509) (lf 1008911876090232843) (lf 8486466149786613104704)) (node (lf 132503030849709) (lf 1153054011597390000) (lf 1008892084880883740) (lf 123153758847072)) (node (lf 106115557105825) (lf 3391789) (lf 9150666019036560490540) (lf 909831587729326092)))) (node (node (node (node (lf 89070240874630) (lf 999903581619077152) (lf 89070240874630) (lf 89070240874630)) (lf 48933703852041) (lf 3350935) (lf 1008905279020531764)) (node (lf 100065692762246) (lf 69825498701911) (lf 94561892663307) (lf 1035927978309894198)) (node (lf 1450121) (lf 1071986469458690250) (lf 123154362826848) (lf 1008923970718318664)) (node (lf 12282388627) (lf 16712130791) (lf 8486466129995403804700) (lf 9150666053121420951658))) (node (node (node (lf 1155211) (lf 122058542137432) (lf 1155211) (lf 1155211)) (lf 6375989323) (lf 3375457) (lf 9150593965840568942644)) (node (lf 12684861595) (lf 141302345375905) (lf 1035926877187244043) (lf 1008923970718318650)) (node (lf 97318390292621) (lf 69826438324303) (lf 9060728932) (lf 8456536136)) (node (lf 2039991) (lf 210015244697694) (lf 810742495758942252) (lf 6051252706886319079432))) (node (node (lf 1695889) (lf 16174948497) (lf 3375481) (lf 1008906378532044854)) (node (lf 105563922071696) (lf 6912794663) (lf 105557411708939) (lf 1117024657037197370)) (node (lf 11745452199) (lf 1974385) (lf 810733699665920028) (lf 1117010363385938006)) (node (lf 12886466742) (lf 3162383) (lf 94566456295468) (lf 909801897425715208))) (node (node (lf 11879587985) (lf 53332287348809) (lf 774704900767711243) (lf 1080963973643829302)) (node (lf 55528894341157) (lf 7584145481) (lf 1116998270033264704) (lf 963875881829974080)) (node (lf 11879686289) (lf 811059) (lf 85770363158556) (lf 9150666047623862812768)) (node (lf 5033746499) (lf 3178801) (lf 8264961099116549947444) (lf 855771900197208086)))) (node (node (node (node (lf 319495) (lf 104464611213348) (lf 319495) (lf 319495)) (lf 1486230763019452426) (lf 3522881) (lf 1080962874132201524)) (node (lf 5972959255) (lf 123160269340878) (lf 1116987273641295883) (lf 105557948629050)) (node (lf 129204227498147) (lf 1071985919098699946) (lf 1117015860944044039) (lf 1080981565829988424)) (node (lf 169328347856932) (lf 16577781943) (lf 8486511165991677591580) (lf 5903588682303826657288))) (node (node (node (lf 9887580933094851559428) (lf 999907975236354118) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 14966989007) (lf 3391845) (lf 1080962874132430900)) (node (lf 846764701413228684) (lf 140752589553824) (lf 1080962874132037643) (lf 123152013983802)) (node (lf 6936768500368374268044) (lf 110620845065368920025317422) (lf 1117019159478976523) (lf 1080992560946430024)) (node (lf 136352328237236) (lf 17249018049) (lf 94562832302124) (lf 8191075019440519381000))) (node (node (lf 1695879) (lf 1761367) (lf 3539321) (lf 864791188845625398)) (node (lf 2886000675) (lf 135805726941383) (lf 126450682773515) (lf 105559827742784)) (node (lf 1450033) (lf 132507191877809) (lf 810733703289798684) (lf 9150621006130030886998)) (node (lf 1581121) (lf 3326223) (lf 8486511174787770613804) (lf 855768600991186956))) (node (node (lf 1237139) (lf 5973401673) (lf 864776894657298443) (lf 963870382527004726)) (node (lf 98967590576290) (lf 8121000009) (lf 9060515912) (lf 9150593972437638709312)) (node (lf 132503030833297) (lf 2023603) (lf 8855301932278463594524) (lf 1080990361923141732)) (node (lf 56630687899719) (lf 3424565) (lf 1008905279020417076) (lf 747680007421476886)))) (node (node (node (node (lf 1368199) (lf 891803991590617126) (lf 1368199) (lf 1368199)) (lf 1712331) (lf 3293511) (lf 963869283015376948)) (node (lf 10537361555) (lf 53332690018337) (lf 98959939239947) (lf 1116998268757737530)) (node (lf 1053937981793255562) (lf 1974509) (lf 123153758814219) (lf 1035951066443415624)) (node (lf 1482917) (lf 17249018103) (lf 1035913683048103964) (lf 7453115184498247565320))) (node (node (lf 774704907479523466) (lf 16040714443) (lf 3391851) (lf 9150620987438333214772)) (node (lf 6375596055) (lf 15772475619) (lf 864791188308672523) (lf 123153758814266)) (node (lf 8707709974640019669132) (lf 132507192058063) (lf 1117024657037197323) (lf 136347898544200)) (node (lf 1414162721943142426) (lf 1157561459784024256) (lf 7896071249239915102252) (lf 747672310840082440))) (node (node (lf 3288473609) (lf 52232641372183) (lf 3359103) (lf 8855301946572114755638)) (node (lf 11476983971) (lf 1108016365720846502) (lf 136348770959418) (lf 1116998268757803072)) (node (lf 11215908654132681342992) (lf 1153054011731837104) (lf 9150404801462079504412) (lf 1117010363788755030)) (node (lf 12953575613) (lf 3227943) (lf 1116987273641754668) (lf 6272640659568023879692))) (node (node (lf 1286291) (lf 8120967257) (lf 1080949679992307723) (lf 8486511180285328752694)) (node (lf 15503646887) (lf 1630363545429098538) (lf 9060728904) (lf 1080969471202197568)) (node (lf 8855301943827497320592) (lf 8523817079) (lf 1008892084880998428) (lf 1117021358502264932)) (node (lf 126457663250566) (lf 3408183) (lf 7896071253637961613364) (lf 1071961174986047510))))))
set_option maxRecDepth 524288 in
private def p14626 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6c3e348f983b223de20b846a91eb055c08848bd89ea032c2714017828a005a1b2c3fd03b50d861b083a306c9086610c88bc91e70ee412682b691e30e641bd48ef873209a2476c2ab116e0a1a475c3a3043608aa46ec1cb064600f409e440f806a00cc207443d91ba10f2473c31f11cd23a621683f891cf00d4017824d0455112e1c6844a91cb06c404248e1838e2382471c43b0815238607a813e90db21b423248df834a0f1c22b48cf84a208aa465c03500620a2243bc439034920861c1818510ed20160178031016d0dce1b9846486db0da41b682608feb0394073837a879f00b411783ce8fdb017403087968fbf0e141d6473185ee0bcc39842ed85da0bc4174872a88bf117c2274533803a14ca3eec2bb058d14de460883c8a6700841334513900a0b343fa44fb828605143ef44eb809a074a26bc03302a2016a257c04f009a0d22249c17d082911ee08a832910410fa619483ac876f0ecc45a424986320ea20bbc8cf0a6e0fa4249832304920ed41d48177038e102426b88cb095d09261f484930646144c12483a903960a2c23d42498a260fa424984fb119e14dc01383b7076613ac2998249051611ec01e80cb04fa1f743f6807101a9148e1d983a887d3148c1f484af119e06cc29b43e9804e00ac1b7c0ef025a0fa40be8419032e0dbc16348dd87f6064a46dc0c10569236610e88b891af0eec0bc835e91ab0ee41d448d383020692468c21d0511233e27d82f70a45028603c80a0918f231c466c409119705f444b48c9851a0a1a180c3290601231e014802b0379231610e828491870e9c1d2835c83a305440e8441f87760ea20bbc0290056071c20f416782ce05da460c87903b504ae0ae812a87db0fb4096441f89ae12bc0dfc183037d1076016802b06050f46229839c86070aec18143c382a2075200bc017083e10741e183d1000203ea032c02f00ca016a45fc2bf061d22f614a828480fb01f405048bb857e0d2245cc293050922de03c80ab01410b5e01e80b685a70b0c00742c585a60b5c1bd41eb858a0dea0f3c1eb03ce0ea21adc31b06290d661ad835907510ae615c82c6916b0c7c1d4489b86960d24207c2bf06290cee19d805a87c7103c1f14337828a0b341a8833690cb0afc1714839830606e222ec23503f9116e0c9845987ea104c0ec4455809a07420f1c1e307510f761ee80fa88930c5416180f68277036c07b413782760e9c09b444786360ea2222c31d0279018e03180228883105c0ed443987ee0fca1eac01707a902f605e889a8867219413443cd845e0f3213ac275107100e6013803883f300640fc4217805a085a01bc027006d0dce22a837288531154214440188aa100220cc45508710f9e22e83e6879f11641e744178832105a206c41908190fee20c83fa87db10641f643db88320f6a218c433086110ee2248440885b112421d440f881e111a1e0c4450859000e22d83c1000522ce1c783a0823f00cc08f41198066046208dc033023521260198848823b00cc08e4093803a024a01fc02f007d024600e8090814300c40504201804208020fec02103f922c61c788848207007c08148af80ee023a456c12d07f20fae22483ea9157070c09c4869877a21a2047c01d011d22a61da88a787220e82425c3bd0386211a011c01b0045080e01082028847103c21143d38066212a07dc01701f5011e1e9804682d305a402d4421805e00d4115441b8836116c21048a580de016a0bbc17700b5228e12683669143093c02d43d787ae011a1e7c3cf008d0f561ea80fa913f036409e489d829a0d720a5c14b03a1226e05f888f03762266231840788ba101a099c02f00ce04cc01f487988a61052202c8790809114e22a8452912f060c0ca487f83b221fc20248899112064a44ac387051e0eba449c183032511860c281ba88bf118422f888e889b060c44943df889a0f7a449c19301c606ea439c46108090fbe1f7816087930f2422f83ae87c3005c1f043d187a2011a20ec44d08390f8606b80fa879b07bc12f81f882bf057c1e6845b07e10f0e1e183e0887f117421f43d587c2011c1e183d48807057c1f7c04707de11641e743c7878e100a071c8730809038607080e306f5224643e8887910e117a447c37f075d21be4378404911b060c445c39d032a222622883f588ba0fd2443c3c9089e0e72442c3b30741220e1bf839c9103036c007487f8792104243ec389075d21ee06581da90f30f2420881da90ef076c0d283fd88220fde23083fc878b0fdc0ed83c5082921d622f887388c20fca438c1810329112e04581a486e7112c1b9486f88c2113a436c3c508020692212c461084905f622a83f682d705f40b5805a90d70ed41d047c98f921f4410287ca8f93083410387c887bb05841ee845907dd21a60e183a883ff00840ff839503f901ae00d806b0045219e0298057001d036e06d80dd06f521961ca8267004208ec0ff4863804208ec0fe4861833e021242fc37504d1217615783a890b70aa41d4485984d2099c1ca8857846a215601081fe90a7006c036802290a30e0c13f839c909f072c1d4484d838a0ea2425c1530235212606f8118886f117421b484786460ea2422c3ad1087113c420c46108bd20fe1c08279073920f61c1839c907706140dc410381be053c0814275907609c413a86d490771b4c13d86e290731bb437b826f0dbd) (q (ReplayFast.packedGroup 6 0x190417c86148f8f183c17c862c8f87012406a8804854b09e4140870e853b0a7441682a5101d0a7614f829d10150a86406882b054220ba3e0c15d03b11ef61bf888a8e6f23e41d6424385c60b7c12181fc8e531cdc17982f90e511cde3be82f70e6d1e6e0ae879a8f770a2c2d443ed818a0fb23dcc39705820dea0cbc17d032d1ebe37b828b0af11ea61ca837a8f470bdc392419983321f723d0c62f051615523cfc1db11ee21f23cdc0ef08b508fe3cd823e8f3b0a3c1d54437849a10da0ccc8e903311e6e44e83668f3323e420d479787222212299c0ef0a6620f20bdc24d06b905a60bd81688f2b03bc399c1810325041e083835e8e63060407581928b0f0274143423f847e0d3229ac44108d514ce0c088888a43225c0ca81810ca114660b6850f804604421e6c1c30799142e17982f70c2d106620c87dc8a0b031c2ba450184fe0a0438e44fb85e60bd439c44e388120f461bf83d0894722dc15a446d800e13f2233c00709c5117e1da83a8886f0ee4158441b87120eb2071c0e31071100e43a83ac87db0f1443843e1870a0cac1d542ab81d60aaa16ec38f05b90f560be8198837f06fc0718892879f117c1ce4305857a0cb418243cd82da05021e5c84100210dd61ba883c869f0c0419483478876119c1d64345819214da155c1570281099e178876084af001c251414f8b120bcc2c340df81be053c08f423182de0502117c899075908b61c4889084270ba4398420f829e21220afc027005611f4237815f08f1081e26a81ef805200ac0df41e9848a054c02d412d81de04b20afc41d01de0fb42214145894a0c7c25b82f50959049e17a82ef05f21de2092c7c9041607ba06bc2e705ea0bcc39940bf8e5a0bb439340b986f602ce160800e80bf072c02ec3b90025012e1a28059068d00e644383aa806f05740ee401781660ea200ac1151075004619587de800f035c00b820b002e008400e800704262002003c0070172005c008828d0042026404a88130072089c42e40118416084c02b804b04a20d3c010801f003a005400288231002207c02f80bf028a087c11488310fd600b411783cf00220fbc1e58037024e028c4308818802f02e4003828d0a6604941338021003e007400d80150f861f2c3d587bf046202fc167821f04521f3c3d083cd00ba005a092c0070042006c09287cb003a1eac12f801f0f7e0a3401c8533059e141411382e107520d541da820e824b001c14680390a66089c1038021003a006c3d483a904b60ed41dc815e80730e9401c82b48173001c05c80d703d200e4105812483d30e94146853300ae012c010801d003600e415a825106ae07a43e587a90f66096c14f850083d3007c01082e1051a14cc00e801b040e1eac3df84e504be141205cc0d7000e02e402b804b06b209441da82af03d2082c107c007051a14cc00e801b040e1eac12f815e83d30a342998021003a006c09287cb0f52096c0afc50905f2142a092c021003a084c10740b9851a0ea405c82b511f6035e06b820b0249035e010801b0f9102e61d48055009607a406a82b106b20c8c0bf4007800e082c05c40d181ae0f5205cc007004207bc06880070172008400e82ab02be083e4008095102507960a483e082bf084c00340b98172008441b820f106a0ad401c81e0824b00840f740b9841600841098837055207ba003c0210036001c3e44039800a0674058808480270c841d4400781a2106c113885b033a004c002800704ae0212009c0d10836087c11482270026216c0ce824d00aa012c00280b9007205fc0e580848073008400d80388173007c00d88f480270aac05c8013033e001442d81c5010902e6010801b10b6079401cc7c1040e1f0a009c1d702ae004c0e181408027049400d87ed00aa0074003811908da02e411680130f461eec04b87ae8027004c0af8038845b007c00d814502861ef205cc01b0fda008400f801d002a1e743cb879f0f2a13ec05c822d0805049602a801b000e048408c81250f32048c3cd4125824a049c3dc441b8042006c3e982070f99078611383a881a303440f0851905ee143a1bac45105cb0fd443841ef8422084c41940d184fa0a64068802100361f2c13e81ee84af072c07b41ef81a210dc0f0801f00361f443e987bf059e087c3e781ef05c908261ba826a83f30e5410440d1886e015c02580210416084c0fc88331026094447d80d083f3084c010801d012a2002068c0d1083e03520f7c1ef045a015c164829704ae106c0fc42e58a6a0bdc29042e185ca0dd4170426186e20dac1304437842210da3dbc21d061d10de13e8205003600843e5441b8836085a213c437084d1eb61e2889688b7060422d44e58042006c3ea82d10f95078647e81e084cf099c280827d09e5099e139827709e90826010801d04d507860da81e100aa06bc0e9882e83c3078427281b504ce007401088030412012c06a88bd0fe113960da81e104ba06bc010805503a6209a133c021003a006c3e987ad04ba1f320f0c01d0042099c00d8501102a1f4c0f084e50096006c06580d50f6d078600e801b0f5a025c3e381e10f6d20560da881491770b8c45d82e4902b007401082670a02139440a804b003a032c06a87f0902b0074010826709ca140402580d50196026440a48fd80ae008400e8297072209aa068c04b01aa071406848fb80ae012c18f82508f8f) (ReplayFast.packedGroup 6 0xa343dc86008073257c143828d0512071c1d283a70072059c322846b082e07643e38157043e0d9a0b3c0390396071c145854f04f6110201cc95f050e0a5414682890396232c4b0828b129a11cc10e85690aca09ec01c83250652059c2b5496192be0a1c14687b90d460bdc35b495f83960282424c6bd051615b2285c50b1091059e1d283a702cd25761d288a692af03143d6416782ce0d7a271c4e303752306460888291ff03043d64879864a055c1af47b99246223a3cec0eb0899191644786308947242c14984a28c87027446446418196190231ec3870f3909261dd824881af01cc06b40dd81ba03da1e8c17507a118ae190862a86e30c641b8462b838623fa30ac18d0f71181e431845d04550ac61da82b08aa701fc05944b1896218ac2a986070c2a190c322863d0c83076c43c894e8c7b12c431585530196181a31ac321109d185631a861512ae190417588b10c79255e4ae86148aa7154c0da895692bb0bd431a492d839624b23e4c0c90f3d154e1dd84b10c560a2c45a81c50aa512c63e48643096219044ae838f0c7a0b9c31a495d8f9221ac321495b830a112a4acc38703b223de47b83ae8f9312c43e449578f92190a4aac2b11047087c14244b1896210da259c0c5104512c618f83b9096212cc1268433056d254e4a9878b065a1e3a4a9c32906561e22193c78d0f260c9c3c84951872a09aa48ac315061e054c1a54433922a0d9a03ec293121622e403e84328fa31f44158485d84d601dc42e43fd87fa068a220c883079e115c14d844085470a8c3d6494f84fe220a4a6c37f129a0ebc1e7846b054611024a6c28d05360a1c04e888c926f0bd4179873e83cf0ecc49b406f80de079a0c4c0210311237e02680ce902b0ca440a48378d46032c34b42ff85fe238c0dc42498386004a093c3b9049102fe05f8127106e0bdc1788776906f049c41b87828f6f0c6c3db4837824e20da445c31f11a921d6399887508350cf61dd832102ea0d9a19dc33d067505260b88321114503460a480d087df060444543e380c20fba1abc185011609e446f42db88c2027446483ce842708741ad417f838a107a06bc14d06ae05fa05fc0bf0426035c39d414384360582091c14302450b5616a82db06f5058618d88be8247048c0b040d18056034207dc3e301f5233646681ba82730c840b88138929720f43444949839a0ea24a3c38f12430ce44904945818a20c24a1c60f112e1a8a3f6c3870fd9250606587ac927f0a34462493d81de23ea470c02f0066238249dc3bb038a22d2005c00b127511160178033088924ee0b880f692730e943e1493782e20d7a207c31d081d24d608a883b1132106a499c3f3022a21cc41d493191360c4a497c38d011621da496c3210a4504e60e380f5027120ce41981da911b22340ed4915922a0d72495c34106bd24a615f8310924f02841444915848a24520b9c2bf02e5219603c828686e30ce445f42a190fe20ea131c401085206941b8826280e30ac403882b4853b0d24432834a83c3078415b423b876a0ada099c29d054104be099812f01d1080e11d8202915722ac37c80c70af522ae06580c50b390f4619088aa84e309c41e8437386e60eba490c2bf05bd10e61c4843890db0e24436887c83cf079c06740e782360464073830e911b2484209438187022232492c38710da2252172c2e508c51ef60c187bc924721d444b4921880e06ee0c181ba923f027423047ff8042007c00e87ff0fe60b443fc44f7800e0ba427b44f5800e13d248ec1850345241e19083bb02ea0d7a0b9c319120d05960b9816500b5246e0e388469233071c1d449178396211a48ac14d11490826046820892270234135885504d1041608281a684870e5c07f82429223045441c490f851a0ad2486c39705c523ae12588ea8807100c449490b85260a1a3afc1f70ebd2426089809d0379241e19c831087630a341d84903841e240a482c035001d08de11b829692070b8443088629203027c14347cd90c21f3247fc175028123a647485b291fb0f140c9423d847a0a2242ac24110a9062e0c585e891a70e2446944398e6610e446948df86fe237c44148fb822a221a47cc397119e0dea47ac6bd051e1aca152c27f054923a62fc81150c85062e3c881150da106260c4818b001d233e0c6818f001d0d361a6836090070dfc401403986fe00e245ec09f051122de1d78899037922b6366832d0d91227603f800e845f08bc0de489188021192444c07b06f519ee1bf867a81ab013c06a488781c6224a1e5c3cb07e521a618e886890c30e5416f485d811e09aa42dc6d30116195a42cc5e301de18fa424c64705ea1862422c2bb05f920de175878a906b179c07786468cf70e1c1c4867a906723dc1d648318a6a106a416c38f10d50f2614683c8905703bc21e47dd85ee17f205cc39501711f5616087d4879f0dfc1e743d1912a0f44232443d887a1f723e9c1810fa504a60ab812887cf0f9c209482383b621e441f481f87120e343a443c186521e62023c04707820a4240cc87d10ea1cca3e9c0ef0fa50d1e1a3881585760bfa409c181092721ec2498194901f013c14b4803908a0e723f8c32908351fb61c287128fd70ca41c483aa8fab03f417141dd819607723e9c8ad03251f464578858847b08f414b47cf805e00d40248053119d1f360fe82e08f9709f4139860c8f93))) (q (ReplayFast.packedGroup 6 0xa441dd84a30d5a1c6c0c2844b07fe0fd443881b10c3502f627f8533010e025405e84630ce60eec447828d12a902f61fa864d077607043df409589fe021c0f2825b07be0d142938543012a10ac0628641017910ae320857e812b160438e80c901290d1644184f706890f7e0f283b907be06142158437051a21b4251885a8857154c04a43df8d2e154c0fcc1f90f3d096e356858b04b60a46145872484b71b842a981db0a9a10542a78453107e1c6a0f2c6730aba195c29781e50aa6076a0f2c411108207e444740bd830a0e0c0ed879f106620841fe841305d208cc12d80bd080e0a4441d842b07be07922a9c0c111e5153e04e890a868b1a5c2b283450d4513fe116893b010d13de066844e8967032c29b41f9851a10da043c0870e7e19c435581f90b120a2c39182ed077a128c07c871887df04541a340f98116061407c844a85db19c436f82db818a02520fcc22d010e1aac338872d0e7e06c40fc8618845b020c0db41f9819a0fcc44980eb03f213da066c84110e6033443e414f8116249207cc3ff0aae21b2066c28d096502563cf86430a99021e04380f903ce1fdc06682db0a16053c1f6809505e60dfc1ab83ef0e2e08b427f42db83ce03e4043858105b6154c1de84a30a9d0b6e07c8581010e184406683ed0dad03e60f387f7019a03e417682f300421c8427f82da8aaf0a3420384b3923e0a1a176c0210e3a09fc16dc94f08a2101c16d40f9836e021e0d880cd03ce1fdc17680bf030a0e0c04184b3029e0bcc04a80d1018a0ff43cf8833104203e41468325010e096c2ab87168967020c259807d0ae11fe608a8814845b0ef425140d1830a0dfc193883d0a6e11442278457045a02ec20383f7082e08cc41d81a303b2018406840cd819a19a23fbc72f126e1cf208ec7f5023907060e088b48a9f14242a747f38382222a3edc2790d411efe44b85ec8f7b162413f857e8f4b219404244b38e5a1b5c2c084b30e21167614587228ae316042a9c28b0e39153e3968711070218422a1c57105161b52299c55d0a5f0a2c33345278aca0a2c3514303822a0c0a0b7c16302de016a0aac04d02aa143a067c04f019d144e30c82790c19142639682790e210d96065836512b513fe179827f0e4113f632685b70a6617d227cc7f503c1106620c840889ef13dc30c41e1839607820f3c1e70d5513de07785cc800b00142ce41e9800a07a2239c00508e513d6002888082cf00140b344f3800a154a219c005086505a600281688167001405940b9800a02e219dc0050675139600288f882cb00140b244d7800a2412263c0051139130600288ce896b0014452446d800a135a032c00500c905ae002816a80b7001402d400f800a003a233c11505fd0b4e0ec811302ae2372167c1af0b69095e0d7864c83f305b43e241e78d4a0bcc35441e1864600f409f40cd8cde0bcc33840958dba0bcc36f40918642079a02bc37b00ab0014169401b863a0ea2003c0770121001600d81b5003600140038021819a0ef40e281e0800b006c00288e4800f006c27a800708da06ac0d884c104ae09fc1ba401f863a0c4200ec0cb054d006e00e801b000e1ef427e80550042007c1708057053a0e540fc85430a1209e404a41f9872a001c0fc827909e507e604a82f30a5d006e00d800709f1007600d8007003a13fc00d800708da13e404a827903f213ca04ac01f00420b841928802803b001c45884f88037015427b801b07660e841c981d30722001c010801f003a1304279808b0fe60b3c3fc401b89ee0b24233805700aa0d2c00d852f0a4e06bc0e9854f012a1ffa00dc4f7035e006c27b81b300aa074c16480570696119c01082e70a8612d4263838503020ff416687be8037015416480570696008400f801d003602543ed851301360b3c3d24095812e025427244f789ee11b23edc021003e00743fb82cf10011f6640e87bf859e20a2272c01f003613943df445b82ba116a12ec25d0ff91f1e0ab87c5839600f419181408f730ee43dc47bd80ae0154010801f071e22ea3dcc32112311ca612e87fa8df31c8c17a876e8c8b06140c185ee8b3b2224440457b8d9e0bd435544fb8e521dfc27d878e84bf009c01687d884bb097412f825b10490976413825d105d15be01c813c80e30ed414980708ad71b3c38589570c8d15a644787848aaf217c43041e9806607a2193c83d1086106a039c07304a1019e4a98326807f0ee412683670456019c01f454f8a6a004212cc25904b61fe21bbc37706f20b7a01fc03f0455121e10e81608907153c24181cb0b4616ac17a85888907072c2418487074a0e9c0b8835f06ce0cfc1a088a08a9f072c2d381cb0b12072c17585a287fb0ff40ed454d880a1182239c8cf001e0b0c47842a385ca21f214ac35103b1059e079800e80e301c406782b4814f20343e280950ff50296060890e80730e9425180390386072c0e388ab014e02942ce8557128215ba052c0a505161eb435f40a78af60a2c37c40a5851618c201cc95f12ba070c0e581c700721ebc05280a7051615b41518554814f18bc35e89570b35029614481c7039625744248223014a0a2c4a08554814b18bc2cd87ad014a029c3ed403982ce00e40e181cb052a0a2c2b1429582ce00e40e181cb052a09ec220c28b0ae10a560b380390386072c0e387bd051615320b3c1c3038e00e44af869b050e) (q (ReplayFast.packedGroup 6 0x67c0cd80810236058406b837a862f03f408842d9857e0b0c0d981b1062e066c08d82d8862f162436f873f0ce2031441883250f6d0b660b08124858706c401f82bf0366021c0cf819b033a020408d837b02c2049411480d7022f0c74207813f022e114a06bc2c301ae0442161c2bf01fa083c16c84d7062d035e06b82e082c3218c162816080970b0c025433d807e17a401f87910da2005434a4309807e0144029830885671b1408a85de80970154025803305650c261a4830883a701640e943098066073c29e849909be152423d8540860f22b436842cb859a0b2c40d404b80960154184830700a20cf208cc31b06b604641874357818e031437b43418516169a19fc3b5123505ce0b982bf06e20ce4481433d8566219c1a5423d847a0a1a193c28b0b450c4e18d87cf00a90c46457826885930c641b3411b857e1ea2074c059023603a20a9c6c30f0a1a141ab874c8233054c08c42b386220c4c01a8054854b08d403941d580b20752140c7bb0ed905ae45c890b052601f410f816a84f702cc2724279806600bc09f4267818a098e2bb80cb0b31092e12580c50a0a1bc212fc02904bd093e1c68262849715d40658594847f0314065855084630c8c01d823082c7050409f8163023d06260c480b882eb0ca431e416b81560aca034c0cd07e500fe01f806907bd00fe037803f0129040e0c28466807f00fc034810305e20bdc037868302ea09ec0fd8266820701bc0e38321027203d40b8810302d60502116c2930fa100fe06f806905ee0bc4319806905e20be401f82f70eed00fe034803f045a0bc417b806f0d060e0c140839d08a20fd417882f700de1a0c0b887310f8908b617882f700d201bc14081750d0500fe01f814900d20bc417b859f0516099a01fc06905ee0bc42cf828b007e099a0bac2f105ee01a42ed8775047e1b02034c06901bf01bc04a40d18f520b04229409587360252034c28101be034403482f905ee01bc3be884b0dfe1a1429285290242093c3c240df850201a417b824a81a301a417b822d00d20be417b878505f20bdc037868510a2113c06686c280d3034403480f501a201a40e3832102e204e40a080df02d7018c088406980d20e6c03781b680d3034413c80d1120e0d0419e833f02ea070c19080f3023e04f4034816a84f30cf41e8862b00d2037c28c40d183f60a9414082f7059201bc1ae838304f20e742288407064e12cc068435d8cb619f4320868881a31bc406886b6864f170437e80150d390a960bc83bb11960c7c1af83670682016a127c327049e0f3a13fc32502f509e63c085e1047e1b1a127c331049d09c61dc835e849f20f422b8417064e08cc29b81d901760f8a125c06f0736025417c84fb0d0a1774361823f907a21bc00a41e380c2011a0efc1df03c507260e488d484130e64489405b849e092c02d414987720522037c20900dd00fe1dc817b063e093411f803e84cf0bdc133406f84e201bc178871d00de0bc4138872f0c8201bc178827103561b5a037c27100de1dec03781ab0df619043b0427180de0ba417b81ab0db21c7c320873484cb0c7c1b340e781ce0c4a0b5c3bb119605ac495805a84b70c6419c835c83cf00e409f406f835606a403781e70702096c320827883cf099403781a904f20dfc441844f1082079c19283ac83cf05ec0f34265835201bc104827f070108260f381fb91960ee418f824d086610da06ec8db03b501be0c881e700de03fc1cb88cb041221841bb82e1054a07ec13281a702d20d841388229063e093c06e846d0add082603788cb09821ea405c82c5041105ee1dc831f02f50a461dc8290854b03fc4308397119609a404680b284e30d84429811084b71f74301406f83ce06ac12d83b908b20c7c148806f11e5096e12d82a5035209c2152c1a904f109c615282710703183c17b8626854b183417b861e84f3186c17b863a84b709e412d82a504e21b9417b86d2854b1bc417b86d484f3128c13c86410e820bdc387427984e20a9417b82790d450a9615283810d6d128e25187a30ecd128e22c84a305ee0a2c2c544a38516169222cc8cb09e6090a12dc6e105ee1c0a0f3c3df03ce096c22c807c84b706ac12d82f305ee1c8436e825b05ee0e6c32087f683cf096c17982f70e2e096c1cd81a90a16096c17b839b03ce09e613c838085db23dc0ed425b873602fc12d872b08b21684140878503561bfc06288c084b7096c17684a3014601f2251c3df05f2160422cc8cb09e61392229c081001d10ae22c889284b7096c0d486370e9a09e441f844f10821e1436185690c86138a12dc1ab05f20e6c3fb850904b61b5a176c2ed04590406080890c85db06ac17686ff0c821e12176c1ab05d90f7e1cd80be85db0be41cd87f70c821b5a12dc88308ae105c14a8802845b1c7417c876283cb03ac0f041c181d61f1a043c087012a19c40e084ff0b1216741dd86ab030a1cfc1c4872d0492128c2e6871901161fcc30c88770f29070604a873f045a162417686aa817b0ce446b409589fe021c04a83bb017a07941ef825b0a4e03341f9828b0382250a12dc08709fe025405e81e504b60eec21580cd09460fcc43887f30a2510ce21988f288570eec25187da87bf021c27f8095017a079412d87bd068b0eec0bc8291863e228a12dc883089e0334352852704921fcc27e41e5817a021c04a84ff0b16) (ReplayFast.packedGroup 6 0xaec1a3836b05fd099e1c483ee84c7019c36441c1912e0fcc1fa887308260b4c41c406784c6019c382819104ce055c0e08893110e0fd4089841305661da413488dd0bc60574148878a8383064415c81c110b21de20e0c1c104cd0ae60c8826884cf019c382826703b10ace033887b0e0909a603387050c7e255c2d341c98392099e0cd84128393076c0ec80c102ae0b5c3e2809d0f3902661dd863480cf1b240e4806710d21da41a081c90492019c434809880cf1de4133878903561a343c6806707120eb42318407087e211410a891f0511099e12481c98392169c133826911b21b24024863f03561a343ab826d90e20fcc1fb895a84d3012431f85e303561a343c486c9126621c20e4c26304d2178c13683f310e607242f1878912221b22136c77903561e5434642699276026449d85e303561a343c486c90f1a019c49a426785161da2131c0490c7d07a60f4872884bb012425842598be217ec4ad862484631804316815d0b61037e30280cb0c51029e05380df0e75038e0718896814f029c1188721036a1b744a086a884630ed439e86a9035e19bc0c288a9011e06d436e80dd8116112c4368401051a105406e41a38712068c448887c843714d444a40a78092185a047c25d0e22023c389871b0fda1a8410d82e90e320b9c38b83b3046203bc47d840308561c541928157014d08c6047871305ce1c5c2e2808f0e261c6c35082e90e3206bc0488665064a248c20d421b811e1c4c36981b505d21c62047c23104361c6c047832504b20976024860c84b30b9420d42318462098c38b4231811e0ce412c823102e208c4148870f051624b42be42318e361c4404783250b8a012430680ef046221d4332423180de06bc38c408f84ba1c64388818904ce1c5c047823084cf0974131c71905e61c4212ec2310e220e3c15f80490c1a06d416e82df0da6218c07f88bf06e2199418e87170f361712118c23104b300fc38c42318e2a0124306871b11621c5c0d7866504570b943f8421b835e19920fcc5ed01de16d2058c0b1039907ae1fd8896836f0a3c4ac416f8e3a032c36b411b85920d32063c263018e099c37a40d780de0622053c31906bd01ee07782b880ef01dc053859a80ef01ec024862f0eca01dc3408181009218bc08d85d910561be406b81730ed9046e28e81ea814f01ec02480a3010901ee024862f0eca01ec08d80ef014e176208dc1990eda046c06b40a780720c8c03b87650752012437c83bb036d01de024862f0eca14741cc84c1014e003403b8209017e09ac08d80ff04821db40cc80eb01de176401c816f0462143a053c0490c5e1d9428e8085014e17640f5c1eb0df1029e07780a683d705c40b387c4814f147423981990ed9020604080a683d3096412e41e388d622520e3c3af0da1026618d8099038e067a0e4c3bd038a111a04cc31b0132071e468809f009506ce2e780ef0c3506a607785d6833f23143db8213101e07a207ac0f50f19035e06b872281130c6c462821d0111039e10d80e6833b00cc017813c83370fd444b40d981ee0364224408981120c3a0c5c39b02a9026618d8098826b24fc43e403b91ce09341dc831b043a111c115803b026a0cec1b1418985ee02520b0c2930f49056e18c80bc82ab01240db414d829a055209dc049027504e61048084825f036c0f541178192153202dc05b06c103d63af873e809306a402440e985661dfa06bc2eb0ed1025e04b85aa817f003c03b8268811f0e5c07f89208113091448a4049811201243dc80bf01ae0124044808f01d206cc2d680c501ea101419e40f5836616b434a86d1018a03442a6408f8112012404780e9863e0722047c0d7036602fc02480890772023c2af80c5045a19ec13f8832811f035c0d980bf0092022414c808f01d20b6c2d48481090a152c07a85a281d315b406281f881af022402487b901ae06c40d980bf0e02170c330869f030a022402487090576045413f82fe81af02fc0d881b30d3e1c34330808911b203e437640bf8092022401f808f833a049a044c1b3017e00fc02480e901121dcc06b81130272062a044c0e9036602fc01f8049011e1db435e86810a2e1d9428d8389030a03d42ec8139022620ec1508347081210342038331065e100423584130896069443e81db0112078a07ac1850712005408a8409081a0a841a3840108d6056c0ac832f0896069443e8089008d023e07481b3017e0124047811701ea071c0b8832102720504089803d007e032c0ed8413080e20ec145855e822f06cc05f80e9011e020c01f828b0b52157c2a580cb080a0052047c0e9036602fc01f84df0ca6032c3cf828b051a0a3c2b6883112021acc183808f072a062413640e9836206cc05f803f01061eba06bc6d10d2a032c202883a81a3027446840bf8106028204dc3570136032c2cd409b86ae15e204cc219043a245204bc28b0edd0206040809b012e1e9a040c7b101321fba024c1b3017e020c04081090142066c0118049009e12bc17080d103f9028605088d08103020c04080b3843e249a040c1b103660b0c06b811701d203d4040819b024a0c8c47080d10166114c16a8607025e0442074c0d7058606cc0d88117036606c40cf819b0102049418480d10166114c16a80e903f9045e39d85890dbe1cfc33887390652251206bc2d90452035c07a81c7022d035e16c82bf0362)))) (q (q (ReplayFast.packedGroup 6 0x12e43e984ca80b7012426e81ef097101560da805480b3238c1804055809212e402a853b00af13740f7840b0876107429540558a56012425c8053090a009c01584dd03de102c1f5812d092e009400682b300aa067a029c28b0a35014618d815e80970164073403982f20eec132403585920582019c033006a01440298930806300240aa400d805e00240aa8039001a01fc465800f0432019c01e8165001500be1c8807f036a020c01c8079076a24e402b84f509f10036018807f015a00341c88079001e13d41d1805a801b00240aa816d11ba00240aa80ad02da02ac0188039078607b41d184c70017227c0a04009801200bc005804b073204ba004c00b010a002400640858072211c191800b017210840ce83590f9e0abc40282d2805f0c8c017803904f2002c1cc826b11de2154006c8f104f613cc006402f807209e41cc808d001e1fd40f08049005d016e3fa81e6805f0034042400b831a063c005802f001d002e0b5818d0096061c0c780390646003c0b187cf00160672025c04b06f206340c7805a80eb032c47e405b863a135c18a8033001d015e00787c30109012e1cc88f100b6015c18e81710095015e01c844500ad016e03f800d819e042c0d583990012003405f80cf00ea016c06982ad027601e601c884680eb02340c783990209016e024807900b6088c144405b873202341358209019e063c03a8009001a03dc01c8323027a0b140a8805a80eb0e64004800d017e0234135824101ee06bc01c8847064604f4086846d00ea0aa41df40cf811a063c1cc8049027203fc0d381ab019e115401140cf831e012409c808d073206ac07f81a702960442032c2010249001e03283a5074e213c0e180d311da00fc1d283a71232213c0e1813106ce001a032c3a5074e213c0e188df019e246446584b500ca04dc08f800d01090b5e17382eb014d0b2644b813e857b01240b042b1876a111c16f80a08037072c00d42a3835e073a149c42b01de004211fc0cb0435041e19c810682030b0408042318562191a0a1c3430285071e2b585aa80970afc02541ad8dbe05742e640c98e461cfc2c486df0192086a0b7c28b0ac900460d6872f038e1b5c00881af0cd20e240b783b3063e0edc126823082df06bc334816f0e3908c646182bd06cd071e0da81ad8e5a01bc043401180221cb40e3806f0cd100460e38669002206b436b41c780221b5c0e3828d0362184414386a5013a2332110c95b011d071e0d080110dae06c4308872f10fa118c1fa852082df012440986108023071c3528087002208840eb80830c2205bc3d642218d4a021c33481850e5e0ed445480dd011d00462c080110e4e0e3c145886b0e39071e03781c680231cbc053801108d601240f58610838f06bc39641a38356021a0b0c1030c5e05840c48626820706d4081862d0c4e0bd43074103834618a408188b102c1040e0d18629038e0ce408186270312024431741c7838e00fc31741c7834622c431441a3838e18c4300813f034617bc322841b08ca1004231840708c202741c58103089620cc30e80c1047e00e416b41a3827e191430085ef0c620e2c08184a909560cac1998335059a068c090891d07fa100405d841507c60762081c63104b218b411086010462040c31481c7059217ba12cc3810c5e0ecc45383810c5e18c40d7861d0bde03e409f41078766251c18c810682070964243810284b30884081833904620c943008631070218bc0d787990bdd08861c081b50c5d071e1c081af0c5d040e1c0862f020606bc2f741038c6212c4081862d070218bc0da823107821802081c1030c520e04458862e820704fc25883810c5e16c40d785ef020618c20b3c7f909610586037862e827f1adc09f86bd05ee1a8a09fc6b7009217dc0d78161036a04fa0b0c6b90c9e01242fb81b50d361afc1f6856705ce1aec3cb86af0116058209fc69b071e193c26981c711621aec3cd83ed0b72159c01c807f098e0c8c01e81670fea04fa0e3c64f0d5e022c34d864f0d7e0fb44698567078e10042358415038e106c0ec83510d75071e32786bf02c310e4077892d0b71019e1108288800f096400382a3060e15ac0b082d90526071c0ed869f0e1a0e1c03341c7882610441fa8841032a225c1b581c685b31acc3d686ec854701c443587a506fa0e4c1c7828d05b20c2415182ed0c96197432f830b8796225a184c86b07260c2433189570ca90c2643883f307ee060422586b512ae1bba16cc2d90ac2164c0c0892f10e10b6616c855b0ac603e42b942d98f3e1eb42ac40078182001c12c82d9060f16b42b685790b56225c1f983f5108221cc20981bb03b202741a883b1050d0b6612c856b018a1a7c386816105b20e1c0338293851a1e92033c89707e621041f083ab00ce0c9419484870e11096612c82930aaa031430442938182001e038886b0476001c1c98853039e020212cc7a5051a0a4c183886b06fa0e4c12c860b0bd617cc07c85fe84b3076c20a8411080221041d78258860f191c30486490c4625641c3835110650bfe359808b0ca50b7e05788d085bb012430c42db80920732158c06f031218da134c8230561045608a826885b3031437642bd82ae0c9439b4103857a0cb408142d586160f4a169c04901090b261c5832b0e6d0b0e08a832903720bfc206836908d60fa215cc8bd001d0ace04f88d084d3) (q (ReplayFast.packedGroup 6 0x6140288047070a00ec00882d700aa023c02485af0122022c19281a511221f7a02ac01105ae1e5c01d40518076014402a8057076609b4453808e80af015418580a680ab011c2db805100a600ec0da80910d2e0c944188149106d014601d8257008e014405380550076024419289230fbd0156167803a80a70b5c008405185ce0042023c047007601240d785ed00a2060c3264051807606bc0248121002207e42f680510325011e0238011009200ec0da85fd0f2a01461fc842d00f5011e008804900760b9c0538047083620c4231846501960fd4200879504b222a411085f4808f012401d801105ce029c1d98385004a0c94166835f02ae0764209841507ea10043ca891d0be9009619180110086009402485fd0bea16bc30d8047014e05740ec8413063610fc0b3402580220c8c01285cf00861b840228673008e1e6c0534047874e0edc01d40258086011c01280450cad00960218047063e029c18d86db06520aec19185bd0f2a0fe41f9843b10820bf43f582150049011e01d83a7008e0edc05340478646011c18d85cb008a08ac2da404781de057422d842b0c9a01160d7803a808706d401dc01100760624037803b85ba1aac02185890076068c36f80a7038217340d6829280871aac0d189570dbd0106006808e80770b7401d85cd002203bc35588fb089a034439c403b82e200ec047804305220102021c0490c321aac19081cb0392107c36f40418492032201dc009010d00de36280ef0bf100b60f4800105961f62000c74b000200b40378262805b06bc000c7590cf200dc37380490c4200043a1818904c60ed435881eb08d621f414688ff0569000633c818904c60124310800105ca04d43a987f10eaa0a2c496858e80031d643a5802d009218842e980ef035e19e401b86e70f2a0fd420983f3108220640ed829b000100de0da802d8e96035c13140018a061d6443e81db083608cc0ec80610176051c000402b81960f12000c001008d000e0008002805300041eb4027810a20e200bc21d05660c4c044819f01720ae407282128003005c037802909c2015c0158027099a20ec204817d002e0a84016838307fe24740208001008614c417482f30f2a0f72014c03b008a00a40158027002e0dfc1178325005a118c4478451082600dc44181d903b6055c1a8829f0992130c18c8270808b00a40158027002e0dfc117802d07fe00dc17d8001008a010c48e808d054100ee00b818909a900de01f8016804f009c01b80170312005c29482f90129009e01b8017004e0624008803f05e20c6405e8176805b0124203802d01ae005a01bc06f002d00b610384ac804f005c03784e90312005e00b8055009200b424884a10056009c1b784e8802f00b401b80170092122a00bc037002e00b401d8029004e031405483d902fa21c40d7848c806f00dc00b803b0052009c01580c506de02a41ec817d10e206bc26240378092005c01d80c5006e12dc25684a511620bac0bb4017802e014c00b805508ee00b4237803b004e00ac02883b308fe04ac1f2887300b5014600b8055032200b40288948805b016401684e080b3005c0168489005a00ec145851f118e0cfc25d4057809212ea029c04908e100b60168017014100b602a805300ae00b426c84ed0a720a2c28a87b912ae12c2016c05300ae00b402c80710516019a038c029005606f426d4067805200ac0de849f0f7204fa02cc02d00a6015c0f784db0516052409f402d80ae00b4015840b08761074182817700760e3c145886b0a21015e00b847d00b6102c21d841d08f1014e00b802d0056014c145847d00b2016a029c05700a5016e00b8029005606f423a4057805a00ac1808443081a005c014805b037a015c23a405b8076015426784e703de0cfc2504057805a00ac180844307b600a401380c50151014e02a803b002e00a401584d90a2a06f4038840d0a0e11ac1c383af051a09a201dc017005a00ac242803b0a7e0a2c28d807d0a8e14341c38053069e14ea029c017090a0a2c28d854700fa14341c380290056231426e828d116d00ee00b848500a614ac02b8055002e049c024803b0399005e00b84dd002e012446384b8802f015402d81af002e073c014802d004e202405687e6804b0a341424017805202bc1468017035e009426784bf08c2226443e4025809206bc00b80af051a00a40158025093e019c24e4025804a02bc1468017035e01e4058813f097a032c3cf40b1805200ac45b81bf071203bc2624079805200ac03c848e802f009405782830a3e06bc270849b09e200a4013802b039e133423087d7081608941f5812b0a8a0ecc00b80cb100d02be14380af004e00ac05682a30fc502be1438025004e083c16a81d1015e04741c8838f040605dc05687e90fc20b443f240af804a0c3416a87b6811b0cdc16680fa806f009c0158036804b24b401e81cb004a0c8c017823d013e003c00581570106023405784db09aa0bd426840af918e058425081b7094d023627088c70975021620681e280b70ed448b8055009202140a2805b08bd021602d845f118e1344042831f09b502161da82ef116605da03cc48d00cf0e2445b405b876a02c405a80af056e087c12f403782560f9c01b4055836a015202bc53b083a110c206805a80ab019c02a805710d214ea02bc04900ae12e2033c497004e00ac29580490356) (ReplayFast.packedGroup 6 0xfc118812100ca010203ec03f04610196033805f0075010600980490082019418f88d5068a0a440b881cc80cb019400f808701d2025407c8071009206ac083406f8772093412d406580fa0102029c00702560bac0094041823a01040298049023e06ac086809b0f590106024811f00820e2402c405380a6029202ec28b01a1014e145805280b70194003404380860582023c10300b90106047828b00dd00ee01e81cb001a0c84020803b012204fc07380c5112a1194235841703b20aac1ea403b807a00340e581c100ea058407281b7043622540ab80c108c6101c01d40418132003405080c901ba038c0228183112a009c232811303ca065a004c00909f500fe00382f50025002602080bf011a00fc0678049096207ac2358009049a0ee447f82b68013011c02d80bb019a225405e8009016d00fe02080bf011a00fc023c4fb015202e402340cd822e02ea05cc0a900820c7c16d88d4815302a405c801300b6001c0468049096203bc44983f3019a01fc17580bd001e1854095411780b6010405f87c9051a0a1c046809d022d00fe0e0825c802700fc0094037807e00da097c03f11e904b601f82fe813700fc04d4097807e025a095c03f04c503d601f80f480ef00fc03b4127807e23a2092c03f1069047e01f87a0823b00fc424410d807e1eba085c03f0df1041e01f81c6820b00fc2bd4103807e120a07dc03f092903de01f84ee81d300fc3ae40e7807e1aca072c03f0c45038e01f869e81bb00fc37b40d7807e1c2a068c03f0b55033e01f85a8819300fc30440c5807e17e205fc03f0e1102f601f8690817700fc3b640b9807e14f205bc03f0eb502d601f8660816300fc2f340af807e1762056c03f0b8502a601f85e4814f00fc2f440a5807e1a02050c03f0e19025601f8792812300fc368408f807e1dca046c03f0d99022601f85ba810f00fc3674085807e194a03cc03f09bd01d601f864880e300fc349406f807e16b2034c03f0ba9019e01f85b280b700fc3c84057807e1642029c03f0abd010601f86cd00a600fc020800d0eb609243c787910a7a001c26380f905de1a4430a826280a700fc140884b0081011e01f8280808300fc020803f009212c42f2801301de1b343c88069112501060d5869080670bac003401783960c6c0938033098d004e3c386c50026005c3a740138d8a004c3b2890b013a23340234013864e012431c80130e021b140e080490c72010407480e280830104024801311b2015c46840418f0e1d3c3628017870e012431c8017075e014c2314017809218e432188cc8027012400b801300cd005e00985df038a075c02d83bd0f0e1a1c02486390302222c22387830efe0b0c36240138362010400986c50c72060c3c387650f0614b40ca83f3001a005c420874f02ea1dfa009c0a30776004a033c6c512761e0c31c81830bbe14b43c3801705861dfa02dc1ab0e0101664668897013a0fcc1e4828680af1d943808639013a1b14065888c8027120c009405590fe06ea029c19b0d89011e0248638808b011c37586e5008a001c1758001035e041c32c86ef0dd21a64029814902f616fc192826680a7011c37586e5008a01242ff86990dde06bc32c83b30dc60a2c066857307e618d43ca85be808f007c37240458dda00fe037803e8087233409f403f8316062401f80430a02011422883f5112e0dd432840459106252a021c3bd045a062400382f9068a054a020c3bd122d00fe0c481b1000e00fc17c8636807f06c40c48007007e056c1788632807702dc484813c805f09f4003402b83020372012c2ef000d007e17a800680230fcc1fa884108260a541d64007809200ec0da8007003e00ea003c0070db200ac012803b00220ed4003802f06fa0e4c335887107e60fd44208413075e02940ed402f802221ac01d402b8076004441680070e69009601d80070c26007e4168011808a00ec0da801f0daa1104008801f009217f432b86e10d2e03341f9879501f201042de401f8092007c30d86730e4a00940158732804b007c392861b0516162c00881b303821ab200fc03b008e007c012857f00920fb40814025803e011c01d80430092040c012802f1162171c053879b00210096023803b003e01240818181011e0094028c3ff0895009601d801f0092040c1fa82c8803f011c01d80cb0f3e0a3c0478025005e009402380cb0086076c208884100a2029c3f8801f0516161200fc1db0822210420d83250826101c15f801f022620ec0b74025808e032c02181db082221043cf8051014e1fc414680250d4e161c2a64051916200ea012c0470196010c0ed84111082106c192879f051e023c01282bf1252083c43040478cce032c02386670a66003410d808e808f011c05385b502ba012400885ed03f210ac3264047808e01242f64047808e16d401d8043020e19b400880ef11f61932023c66700760094145855d0396148a021c0070e6a19ac38f801100861b64028828b0b060034047889508c60fd4438804680a3001c2e480490c2606040778074808f012430940078086011c02880250076014c1da845f03960ac4493821f000e0ada029c03b0e4a0a2c2c5892d00a501460228049008e19cc30d86e10b9e060402884930e49014602380490c36004401d879507e60fdc45482210d59011e0238051009201142f6404780a2011c02485f4808f))) (q (q (ReplayFast.packedGroup 6 0xe0208003000e002c0048049002a01f2005c003002d002600480070006004c002804900ea0394093807d070e09fc1a340078006002c0068049000e001403a80e5018a05840938895051e02342318465080e10a413081b8801b000c006800b81060192001c0210006002c006c8c500ae0914025400b80060084005803d00360efc4758056800700a40058021001a0644004800300760092001c0130576064400380050006039c0448037027e04bc046843d058e109c130400383060aec002893d01f601a40578051087a0e1c00c821b004e0dcc07680f100c20954129801f00060fc40914029801a004c04880290012070449e80a680530084036805280430084017802900a600c403780588063029c009893d001100a60178021001a001401480690032055c148803f016100a6009800501de23ec215844d112600240ae809d07e62104029802900de03a2017c1fb020a004a010c0130042017c082402183820036051800b001a00840238025807e0092010c0130016038c0c180ad01de064c1fc842d00f600e2006c00b01c6060c0508005008a001c00980dd04ea0a3c00680ad01de064c1fc83f3085a10941b682c6801b002c071819b08c6002c0518005005e0704050889501b9001e0188041001a001c0f8800b000a066c0e083ff01ee01144ad808f016a0084095403180aa00c400280e7011e04aa02ac00b02a900c6020807903e2008608084c6801b00340038013004203bc0488055000a039c047812b00f200c42724055800a021409684388063004c010800701de003400280e7011e00c4095400d801a001c0c18013004203bc02c8055087a002202cc013003e025202ac005001a05cc07a400d800e004c01080ef11260fd420983f31082001402a844d0f8223ec04e80090052003407440558042001c00980ef00160014022808f007304ac0c1800b087a007c004817301ad00a61c388c9075d00860038005011201a4053838700b100664ac864300a9001e003804900ca019a003c0490026001c03a800501ca031403e808f025601bc004827f0229001e03a80c50016032400280e5002600640b0821b036e225403080c302b2118c04780b9000e00a421f812b084601b410b8038802b01bc029400b8042012400581ab00ba014c009806d001200fc04380b100e2049400a400b80ba01040e183230f9e00f4263816d001501b60a1805680bb0c7c0bf804080af001414b88c480a302bc147806880730c0c004402f808a070402b401780920192006c17300a500160288013003e0174002800d0492008404b400580a201740d8801700a60e54009801f1196008403b802f007208c4092819900120c6c15f800503be205a02ec051001e0552028c00f07220c44007839110ba2214120885511960e841d18051001a131c279813b01fa1fd43e6814d113608741a44051872222a40078885036a073c069801d101a02cc04d880a801f06bc02088cb00fe003c30a8052804b021c02480d7038208c2010c0210049005620c8014805700ac40880a50f6900ae05b80a90f6500960da80408023009400b80b300220e3c429886b11961174458800d098e0a9409d8316804b02cc00888cb09e6005c0598011071e232c17180e1098d0076125801f018d005e10f8013003e00740248231002600444658227002e02c40928853004a00ac018c2bf03320022015c4e500e2060421e81190011009600982c101fa041402480130306224c21e83f900120fac1ad80d9022604a408840178452089c0088017058203cc1e681550062090a00bc0250452089c00e8049002608c40438183002e002421e80eb02c6072c020401790d2005c08340258056007410f80250022094403680730026042c00f839511960a2402880fd01b60442028c00f013e0172015c025003a094410f880f05090096008823504720b8407f8235003a004c0088853115e254400f8071017a03a200ec0411196004400e80fd098d0076465801d046a11740ff800d10a604ec0b48110803b0044170835506a6213400888cb09e624340aa401180a600441d988a7003a00ac1238049036a026405d80250c7605843e5861f112a023c045824f08c900961c58181004a01143a0875101960ff41668830804b0094381876706ca1b1a012c181004a014401ac3f5006902ee000877b0ec2009431940998066000404c87070ed60d94365409981321bcc0b083ed0116165c21c863503510266046828f112a11a421882a701be00960c0814e802306d4015801d0342004442b8099004a08dc04981e9000200cc3a6409989d6074c128401d802200740d780bb0d0900760d781b50056007404c83b3114e02ec32d8689047e19da05dc03300390266019867c803b004401581af0cfe1a2c34783b3114e00041478247036a09cc32e801d085e10d442084170c7a077411388788023007c008402587222172008c011004a06bc3414011803e00940248633036a1dec37d8389002221c2015c24d00a622a443583930126214c015800110ae026405d808b0d16007c34140bd8132022c05dc801014a1eaa015c053036a22a4024886b07260ed401280330e9a1e1431b86ff00561a12003c1f3000d02e60fa8006816f081400340a98422001a052c20b000d026e1068006813309dc003408f83ee001a046c26f000d012e18d804a80cb) (ReplayFast.packedGroup 3 0x2e0048109000a003c0498027004a007c011804d009e203c14e80310039002600780050126002400581fd03aa0202005c011003e009c1d187cf006e0024012802b0faa131c0054037800a00da016c005005a01ac01bc01100b500c601088ba805b00840148009804e0014018829700120a1a00ec0170059002e005801c800708ec001403180160352017c8b1000500a61d08002804f0ed40014025873e000a010c38f0005007e1d980028033002c02240178016073a004c00b001100561d186068027000c0098767006622c43b540138ee2007c3b3400d800a0802005c1b50005002605580d2800f04fc0b089570b19)) (q (ReplayFast.packedGroup 2 0x203c08d834b003900060168011000a002c0018007005e1d040198000800f001400580190e9219d440f804902c200243a3800705ca0fa43a2801b0e821e6c2e8400b802200b400182bd0006005c0c8801300060a1c04e800a80270a340c88013070e0ebc01a8462801704cc02140098016002403180050029) (ReplayFast.packedGroup 0 0x3c0008299001200140148021001a024c008805b021e0424011804d009e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14626 : (runProg 6 (evenMask 217) (s14626,get4 s14626 0) p14626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h52 h64 h79 h84 h92 h93 h102 h106 h108 h109 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have good : Claims4 f s14626 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z7274 u108 108),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1815 u97 97) u100 100),Z3575,Z5345⟩,⟨(R u106 (R u74 Z476 74) 106),(R u12 Z2262 12),Z4113,Z5492⟩,⟨Z958,(R (R Z2743 u54 54) u61 61),Z4594,(R Z5641 u114 114)⟩,⟨(R u57 Z1239 57),(R u57 Z3021 57),(R (R Z4996 u100 100) u114 114),(R (R Z5859 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7659 u31 31),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u102 (R u98 Z1956 98) 102),Z3663,Z5385⟩,⟨(R (R Z646 u79 79) u93 93),Z2463,Z4263,(R (R Z5523 u93 93) u100 100)⟩,⟨Z1076,(R u126 Z2813 126),(R Z4674 u114 114),(R Z5690 u100 100)⟩,⟨Z1341,(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z5044 u114 114),(R Z6727 u108 108)⟩⟩,⟨⟨(R u7 Z302 7),(R u71 Z2021 71),Z3806,Z5412⟩,⟨Z758,(R u121 Z2548 121),(R Z4322 u100 100),(R (R Z5572 u93 93) u114 114)⟩,⟨Z1128,Z2858,Z4724,(R Z5796 u114 114)⟩,⟨(R u126 Z1539 126),Z3319,(R Z5241 u114 114),Z6832⟩⟩,⟨⟨(R u7 Z342 7),Z2210,Z3881,Z5441⟩,⟨(R u65 Z851 65),(R Z2662 u116 116),(R (R Z4419 u93 93) u127 127),(R (R Z5597 u100 100) u127 127)⟩,⟨(R Z1205 u20 20),(R Z2927 u116 116),(R Z4965 u127 127),(R Z5838 u114 114)⟩,⟨(R u92 Z1638 92),Z3505,(R (R Z5302 u114 114) u127 127),(R Z6962 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7364 u31 31),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1827,Z3593,Z5350⟩,⟨(R u12 Z499 12),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z4119 u127 127),(R (R Z5498 u114 114) u127 127)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2758,Z4610,Z5648⟩,⟨(R u121 Z1270 121),(R u57 Z3031 57),(R Z5000 u100 100),Z5864⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7781 u31 31),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u102 (R u98 Z1963 98) 102),Z3719,Z5398⟩,⟨(R (R Z673 u10 10) u30 30),Z2488,Z4285,(R (R Z5529 u93 93) u100 100)⟩,⟨(R (R Z1098 u30 30) u54 54),Z2827,(R Z4683 u114 114),(R (R Z5694 u100 100) u114 114)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z5052,Z6757⟩⟩,⟨⟨(R u71 Z318 71),Z2047,Z3830,(R Z5417 u127 127)⟩,⟨Z774,Z2613,Z4359,(R Z5579 u93 93)⟩,⟨(R u7 Z1141 7),(R Z2875 u127 127),(R Z4732 u127 127),(R Z5801 u127 127)⟩,⟨(R u126 Z1545 126),Z3341,(R Z5253 u100 100),Z6864⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z2238 u105 105) u108 108),Z3885,(R (R Z5448 u100 100) u114 114)⟩,⟨Z859,(R u52 Z2668 52),(R Z4447 u114 114),Z5621⟩,⟨(R u84 Z1215 84),(R u57 Z2939 57),(R Z4975 u93 93),Z5845⟩,⟨(R u92 Z1649 92),Z3530,(R Z5312 u127 127),(R Z7008 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7469,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u52 Z1837 52),Z3614,(R (R Z5357 u100 100) u114 114)⟩,⟨(R (R Z541 u76 76) u79 79),(R Z2423 u45 45),Z4203,Z5504⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z2767 u125 125),(R Z4651 u114 114),(R (R Z5674 u100 100) u114 114)⟩,⟨Z1288,(R u121 Z3047 121),Z5027,(R Z5871 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7819 u108 108),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u7 Z1995 7),Z3762,(R Z5402 u127 127)⟩,⟨(R u74 Z690 74),(R (R Z2501 u108 108) u110 110),Z4298,(R Z5554 u93 93)⟩,⟨Z1113,Z2840,(R (R Z4691 u114 114) u127 127),(R Z5699 u100 100)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R (R Z3235 u31 31) u61 61) u64 64),Z5201,(R Z6784 u31 31)⟩⟩,⟨⟨(R u71 Z325 71),(R Z2081 u100 100),Z3859,(R (R Z5425 u93 93) u114 114)⟩,⟨(R (R Z806 u76 76) u79 79),Z2632,(R (R Z4375 u93 93) u100 100),(R (R Z5586 u93 93) u127 127)⟩,⟨(R u71 Z1169 71),(R u52 Z2885 52),Z4945,(R (R Z5806 u114 114) u127 127)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z3385,Z5278,(R Z6874 u108 108)⟩⟩,⟨⟨(R u71 Z369 71),Z2248,Z4059,(R Z5452 u100 100)⟩,⟨Z884,(R u52 Z2674 52),(R Z4467 u127 127),(R Z5632 u114 114)⟩,⟨(R u84 Z1221 84),(R u57 Z2947 57),(R Z4979 u100 100),(R Z5851 u127 127)⟩,⟨Z1765,Z3546,(R Z5326 u127 127),Z7199⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7548 u108 108),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u109 (R u102 Z1899 102) 109),Z3620,(R Z5361 u100 100)⟩,⟨(R u12 Z555 12),Z2454,Z4248,(R Z5512 u93 93)⟩,⟨(R Z1070 u93 93),(R u126 Z2800 126),Z4666,(R Z5678 u100 100)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R u121 Z3060 121),Z5039,Z6717⟩⟩,⟨⟨(R Z270 u38 38),(R u71 Z2013 71),Z3778,(R Z5406 u114 114)⟩,⟨(R u7 Z710 7),(R u57 Z2509 57),Z4307,(R Z5567 u93 93)⟩,⟨Z1124,Z2852,Z4711,(R Z5703 u100 100)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R u126 Z3304 126),(R Z5228 u93 93),Z6794⟩⟩,⟨⟨(R u71 Z332 71),Z2194,Z3866,Z5434⟩,⟨(R u65 Z843 65),Z2657,(R Z4407 u93 93),(R Z5593 u100 100)⟩,⟨Z1184,Z2920,(R Z4952 u93 93),(R Z5810 u127 127)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3454,Z5296,Z6926⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u12 Z2252 12),(R Z4099 u114 114),Z5476⟩,⟨Z917,(R u52 Z2683 52),(R Z4494 u100 100),(R Z5637 u127 127)⟩,⟨(R u84 Z1226 84),(R u121 Z2962 121),Z4989,(R Z5855 u114 114)⟩,⟨Z1791,Z3568,(R Z5338 u93 93),(R Z7258 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7275,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1817 u97 97),Z3579,(R Z5346 u114 114)⟩,⟨(R u106 (R u74 Z485 74) 106),(R u109 Z2336 109),Z4114,(R Z5494 u114 114)⟩,⟨Z969,(R (R Z2744 u54 54) u61 61),Z4601,(R (R Z5642 u114 114) u127 127)⟩,⟨(R u57 Z1242 57),(R u57 Z3022 57),(R Z4997 u100 100),(R Z5860 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),(R Z7714 u108 108),(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,(R u102 (R u98 Z1957 98) 102),Z3670,Z5388⟩,⟨Z652,(R u46 Z2467 46),(R Z4266 u100 100),(R (R Z5525 u93 93) u100 100)⟩,⟨Z1077,(R u126 (R u102 Z2818 102) 126),(R Z4675 u114 114),(R Z5691 u100 100)⟩,⟨(R (R Z1363 u28 28) u31 31),(R u126 Z3201 126),(R Z5045 u114 114),Z6750⟩⟩,⟨⟨(R u7 Z309 7),(R u71 Z2022 71),Z3809,Z5413⟩,⟨Z768,(R u121 Z2551 121),Z4343,(R (R Z5574 u93 93) u114 114)⟩,⟨(R u7 Z1132 7),Z2863,(R Z4726 u127 127),Z5797⟩,⟨(R u126 Z1541 126),Z3326,Z5245,(R Z6835 u108 108)⟩⟩,⟨⟨(R u71 Z361 71),Z2213,Z3882,(R Z5442 u127 127)⟩,⟨(R u65 Z853 65),(R Z2663 u116 116),(R Z4422 u100 100),Z5618⟩,⟨(R u84 Z1209 84),Z2928,(R Z4966 u93 93),(R Z5840 u114 114)⟩,⟨(R u92 Z1639 92),Z3506,Z5305,(R Z6973 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7456 u31 31),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u52 Z1828 52),Z3594,(R Z5351 u127 127)⟩,⟨(R u12 Z503 12),(R u62 (R u46 Z2364 46) 62),Z4191,Z5500⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2761,Z4614,Z5650⟩,⟨(R u121 Z1271 121),(R u57 Z3033 57),(R (R Z5001 u100 100) u127 127),Z5866⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7787 u31 31) u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R u102 Z1974 102) u110 110),Z3753,Z5399⟩,⟨(R u74 Z679 74),Z2489,Z4287,(R (R Z5530 u93 93) u100 100)⟩,⟨(R (R Z1100 u30 30) u54 54),Z2830,(R Z4687 u114 114),(R (R Z5695 u100 100) u114 114)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z3232 u61 61) u64 64),Z5054,(R Z6760 u108 108)⟩⟩,⟨⟨(R u71 Z319 71),(R u102 Z2059 102),Z3837,(R Z5418 u93 93)⟩,⟨(R u12 Z777 12),(R u52 Z2619 52),Z4363,(R (R Z5580 u93 93) u127 127)⟩,⟨(R u71 Z1163 71),(R Z2876 u127 127),Z4935,(R Z5802 u114 114)⟩,⟨(R u126 Z1546 126),Z3372,(R Z5254 u100 100),(R Z6865 u108 108)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z2239 u105 105) u108 108),Z3886,(R Z5449 u100 100)⟩,⟨Z864,(R u52 Z2669 52),Z4451,Z5622⟩,⟨Z1217,(R u57 Z2941 57),(R Z4976 u93 93),(R Z5846 u127 127)⟩,⟨Z1652,Z3531,Z5314,(R Z7018 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7470 u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u52 Z1838 52),Z3615,(R Z5358 u100 100)⟩,⟨(R (R Z544 u76 76) u79 79),(R u109 Z2428 109),Z4235,Z5506⟩,⟨Z1023,(R Z2769 u125 125),Z4655,(R Z5675 u100 100)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z3048 121),(R Z5028 u127 127),(R Z5872 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7823 u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u7 Z1997 7),Z3763,(R Z5403 u114 114)⟩,⟨Z692,(R (R Z2502 u108 108) u110 110),Z4300,(R Z5557 u93 93)⟩,⟨Z1114,Z2842,Z4699,(R Z5700 u100 100)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R u126 Z3301 126),Z5206,Z6786⟩⟩,⟨⟨(R u71 Z326 71),(R u57 Z2097 57),Z3860,(R Z5429 u93 93)⟩,⟨(R (R Z807 u76 76) u79 79),Z2651,(R Z4396 u93 93),(R Z5589 u100 100)⟩,⟨(R u71 Z1171 71),Z2907,Z4948,Z5807⟩,⟨(R (R Z1604 u79 79) u127 127),Z3386,Z5280,(R Z6878 u108 108)⟩⟩,⟨⟨(R u71 Z370 71),(R u12 Z2249 12),(R Z4066 u93 93),(R (R Z5453 u100 100) u127 127)⟩,⟨(R u84 Z891 84),(R u52 Z2677 52),(R Z4478 u100 100),Z5633⟩,⟨Z1222,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4982,(R Z5852 u127 127)⟩,⟨Z1767,Z3563,(R Z5327 u93 93),(R Z7218 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7598 u31 31),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u102 Z1900 102),Z3644,(R (R Z5362 u100 100) u127 127)⟩,⟨(R u12 Z564 12),(R u46 Z2458 46),(R Z4251 u127 127),(R Z5514 u93 93)⟩,⟨(R Z1073 u93 93),(R u126 (R u102 Z2806 102) 126),Z4667,(R (R Z5679 u100 100) u127 127)⟩,⟨(R u92 (R u74 Z1317 74) 92),Z3071,Z5040,Z6719⟩⟩,⟨⟨(R u102 Z289 102),(R u71 Z2016 71),Z3780,(R (R Z5407 u114 114) u127 127)⟩,⟨(R u7 Z714 7),(R u57 Z2512 57),(R Z4311 u127 127),(R Z5569 u93 93)⟩,⟨Z1125,Z2854,Z4715,(R Z5705 u100 100)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R u126 Z3305 126),(R Z5233 u93 93),(R Z6802 u108 108)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z2196,Z3868,(R Z5437 u114 114)⟩,⟨(R u65 Z845 65),Z2659,(R Z4411 u93 93),(R Z5594 u100 100)⟩,⟨Z1196,Z2924,Z4953,Z5812⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3458,(R Z5298 u114 114),(R Z6928 u108 108)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z2259,Z4103,Z5479⟩,⟨(R Z940 u20 20),Z2719,(R Z4495 u100 100),(R Z5638 u114 114)⟩,⟨(R u84 Z1227 84),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4990 u127 127),(R (R Z5856 u114 114) u127 127)⟩,⟨Z1808,Z3570,(R (R Z5339 u93 93) u127 127),(R (R Z7261 u31 31) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z7277,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u52 Z1824 52),Z3589,Z5347⟩,⟨(R (R u74 (R Z487 u66 66) 74) u76 76),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z4115,(R Z5496 u114 114)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z2745 u61 61),Z4602,Z5645⟩,⟨(R u57 Z1248 57),(R u57 Z3029 57),(R Z4998 u100 100),(R (R Z5861 u114 114) u127 127)⟩⟩,⟨⟨⟨Z194,(R (R Z7778 u31 31) u108 108),Z194,Z194⟩,(R u102 Z1960 102),Z3716,(R Z5389 u127 127)⟩,⟨(R u46 Z656 46),Z2472,(R Z4267 u100 100),(R (R (R Z5526 u93 93) u100 100) u114 114)⟩,⟨Z1079,Z2825,(R Z4681 u114 114),(R (R Z5692 u100 100) u127 127)⟩,⟨(R (R Z1364 u28 28) u31 31),(R u126 Z3203 126),(R (R Z5046 u114 114) u127 127),Z6751⟩⟩,⟨⟨(R u7 Z310 7),(R u71 Z2023 71),Z3823,(R Z5414 u127 127)⟩,⟨(R u12 Z770 12),(R (R Z2556 u97 97) u114 114),(R Z4347 u114 114),(R (R Z5575 u93 93) u114 114)⟩,⟨(R u7 Z1135 7),(R Z2872 u127 127),(R Z4727 u127 127),Z5798⟩,⟨(R u126 Z1542 126),Z3333,(R Z5249 u100 100),(R (R Z6852 u31 31) u108 108)⟩⟩,⟨⟨(R u71 Z362 71),Z2233,Z3883,(R Z5445 u100 100)⟩,⟨(R u65 Z854 65),(R Z2664 u116 116),Z4434,(R Z5619 u114 114)⟩,⟨Z1210,(R Z2929 u116 116),(R (R Z4967 u93 93) u100 100),(R Z5841 u114 114)⟩,⟨(R u92 Z1643 92),Z3527,Z5308,(R Z7002 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7457 u31 31) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u52 Z1835 52),Z3596,(R Z5354 u100 100)⟩,⟨Z535,Z2401,Z4195,Z5501⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2764,Z4615,(R Z5652 u127 127)⟩,⟨(R u121 Z1276 121),(R u57 Z3034 57),Z5022,(R Z5868 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7788 u31 31),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1990 7),Z3754,Z5400⟩,⟨(R u74 Z683 74),Z2490,(R Z4291 u114 114),(R (R (R Z5531 u93 93) u100 100) u127 127)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2836,(R Z4688 u114 114),(R (R Z5696 u100 100) u114 114)⟩,⟨(R u92 Z1427 92),(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z5056 u127 127),Z6761⟩⟩,⟨⟨(R u71 Z321 71),(R u102 Z2070 102),Z3854,(R (R Z5419 u93 93) u100 100)⟩,⟨Z800,(R u52 Z2620 52),(R Z4367 u127 127),(R Z5582 u93 93)⟩,⟨(R u71 Z1165 71),(R Z2877 u127 127),Z4939,(R Z5804 u114 114)⟩,⟨(R Z1547 u93 93),Z3373,(R Z5256 u100 100),Z6866⟩⟩,⟨⟨(R u71 Z367 71),(R Z2241 u105 105),Z3907,(R Z5450 u100 100)⟩,⟨Z873,(R u52 Z2671 52),Z4455,Z5623⟩,⟨(R u84 Z1219 84),(R u57 Z2945 57),(R Z4977 u93 93),Z5848⟩,⟨Z1656,Z3534,(R Z5315 u100 100),(R Z7027 u108 108)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z7483 u108 108),Z88,Z88⟩,Z1871,Z3616,(R Z5359 u100 100)⟩,⟨(R u12 Z551 12),(R u109 Z2438 109),Z4245,(R Z5508 u127 127)⟩,⟨Z1032,(R Z2770 u125 125),Z4659,(R Z5676 u100 100)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R u121 Z3058 121),(R Z5036 u114 114),Z6714⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7824,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u71 Z2010 71),Z3764,(R Z5404 u114 114)⟩,⟨(R u74 Z695 74),(R (R Z2503 u108 108) u110 110),Z4302,(R (R Z5558 u93 93) u127 127)⟩,⟨Z1116,Z2843,Z4702,(R (R Z5701 u100 100) u127 127)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R u126 Z3302 126),(R Z5210 u100 100),Z6788⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z2099 57),Z3861,(R (R Z5430 u93 93) u127 127)⟩,⟨(R (R Z809 u76 76) u79 79),Z2655,(R (R Z4399 u93 93) u114 114),(R Z5591 u100 100)⟩,⟨(R u71 Z1174 71),Z2912,Z4950,Z5808⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z3388,Z5283,(R Z6880 u108 108)⟩⟩,⟨⟨Z386,Z2250,(R Z4067 u93 93),Z5474⟩,⟨(R u84 Z901 84),(R u52 Z2678 52),(R Z4486 u100 100),Z5635⟩,⟨Z1223,(R u121 Z2955 121),(R Z4985 u114 114),(R Z5853 u114 114)⟩,⟨Z1770,Z3564,(R (R Z5328 u93 93) u100 100),Z7220⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7604 u31 31),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u109 (R u102 Z1905 102) 109),Z3645,Z5383⟩,⟨Z599,Z2459,Z4255,(R (R Z5515 u93 93) u114 114)⟩,⟨(R Z1074 u93 93),(R u126 Z2807 126),Z4668,(R (R Z5687 u100 100) u114 114)⟩,⟨(R u92 (R u74 Z1326 74) 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5041 u127 127),Z6724⟩⟩,⟨⟨(R u102 Z293 102),(R u71 Z2018 71),Z3783,Z5408⟩,⟨(R u7 Z716 7),(R u57 Z2518 57),(R Z4315 u93 93),(R Z5570 u93 93)⟩,⟨Z1126,Z2855,Z4716,(R (R Z5706 u100 100) u127 127)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R u126 Z3306 126),(R Z5235 u100 100),Z6806⟩⟩,⟨⟨(R u7 Z337 7),Z2198,Z3875,Z5438⟩,⟨(R u65 Z847 65),(R Z2660 u116 116),(R Z4415 u93 93),(R Z5595 u100 100)⟩,⟨Z1197,(R Z2925 u116 116),(R Z4954 u100 100),Z5814⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3498,(R Z5300 u114 114),(R Z6942 u108 108)⟩⟩,⟨⟨(R u65 Z424 65),(R u12 Z2260 12),Z4107,(R Z5488 u114 114)⟩,⟨(R u84 Z947 84),(R (R Z2740 u54 54) u61 61),(R Z4506 u100 100),(R Z5639 u114 114)⟩,⟨Z1228,Z3018,(R Z4993 u100 100),(R Z5857 u114 114)⟩,⟨(R (R Z1813 u97 97) u100 100),Z3572,(R Z5340 u100 100),(R Z7262 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z7298 u31 31),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u52 Z1826 52),Z3591,Z5348⟩,⟨Z493,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z4116,(R Z5497 u114 114)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2746,Z4607,(R Z5646 u127 127)⟩,⟨(R u121 Z1265 121),(R u57 Z3030 57),(R Z4999 u100 100),(R (R Z5862 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7779 u31 31),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u102 (R u98 Z1962 98) 102),Z3718,(R Z5397 u114 114)⟩,⟨(R u46 Z667 46),(R Z2479 u64 64),Z4279,(R (R Z5528 u93 93) u100 100)⟩,⟨Z1088,Z2826,(R Z4682 u114 114),(R (R Z5693 u100 100) u114 114)⟩,⟨Z1393,(R u126 Z3208 126),Z5049,(R Z6755 u31 31)⟩⟩,⟨⟨(R u7 Z317 7),Z2030,Z3825,Z5415⟩,⟨(R u12 Z771 12),(R (R (R Z2585 u34 34) u54 54) u58 58),Z4358,(R (R (R Z5576 u93 93) u114 114) u127 127)⟩,⟨(R u7 Z1139 7),(R Z2873 u127 127),(R Z4731 u127 127),Z5799⟩,⟨(R u126 Z1544 126),Z3339,(R Z5251 u100 100),(R Z6853 u31 31)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z2237 u105 105) u108 108),Z3884,(R Z5447 u100 100)⟩,⟨(R u65 Z856 65),(R u52 Z2667 52),Z4443,Z5620⟩,⟨Z1212,(R Z2930 u116 116),(R Z4972 u93 93),(R (R Z5842 u114 114) u127 127)⟩,⟨Z1646,Z3528,Z5310,(R Z7003 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z7458 u31 31),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1836,Z3613,(R Z5356 u100 100)⟩,⟨(R (R Z540 u76 76) u79 79),Z2407,(R Z4199 u93 93),(R Z5502 u127 127)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z2766 u125 125),(R Z4650 u114 114),(R Z5673 u100 100)⟩,⟨(R u121 Z1277 121),(R u121 Z3046 121),Z5024,Z5869⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z7791 u31 31) u108 108),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u7 Z1992 7),Z3758,Z5401⟩,⟨(R u74 Z684 74),Z2500,Z4295,(R Z5552 u93 93)⟩,⟨Z1105,Z2839,(R (R Z4690 u114 114) u127 127),(R (R (R Z5697 u100 100) u114 114) u127 127)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z5196 u100 100),Z6779⟩⟩,⟨⟨(R u71 Z322 71),(R u102 Z2072 102),Z3858,(R Z5424 u93 93)⟩,⟨(R (R Z805 u76 76) u79 79),(R u52 Z2623 52),(R Z4371 u93 93),(R Z5584 u93 93)⟩,⟨(R u71 Z1167 71),Z2878,(R Z4940 u100 100),(R Z5805 u114 114)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z3382,(R (R Z5257 u100 100) u127 127),(R Z6870 u108 108)⟩⟩,⟨⟨(R u71 Z368 71),Z2247,Z4055,(R Z5451 u100 100)⟩,⟨Z882,(R u52 Z2672 52),Z4464,(R Z5624 u127 127)⟩,⟨(R u84 Z1220 84),(R u57 Z2946 57),(R (R Z4978 u93 93) u127 127),Z5850⟩,⟨(R u1 Z1672 1),Z3545,Z5320,(R Z7193 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7535 u31 31) u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1893 u38 38) u45 45),Z3619,(R Z5360 u100 100)⟩,⟨(R u12 Z553 12),(R (R Z2452 u79 79) u127 127),Z4247,(R (R Z5509 u93 93) u100 100)⟩,⟨Z1056,(R Z2771 u125 125),Z4665,(R Z5677 u100 100)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R u121 Z3059 121),Z5037,Z6716⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z7827 u108 108),(R Z269 u38 38),(R Z269 u38 38)⟩,(R u71 Z2012 71),Z3776,(R Z5405 u114 114)⟩,⟨(R Z702 u110 110),(R (R Z2506 u108 108) u110 110),Z4303,(R (R Z5566 u93 93) u114 114)⟩,⟨Z1123,Z2848,Z4703,(R Z5702 u100 100)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R u126 Z3303 126),(R (R Z5223 u93 93) u100 100),Z6790⟩⟩,⟨⟨(R u71 Z329 71),Z2189,Z3864,(R Z5431 u100 100)⟩,⟨(R u1 Z823 1),Z2656,(R Z4403 u93 93),(R (R Z5592 u100 100) u114 114)⟩,⟨Z1182,Z2914,(R Z4951 u127 127),Z5809⟩,⟨Z1606,Z3390,Z5293,(R Z6923 u31 31)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u12 Z2251 12),Z4071,(R Z5475 u114 114)⟩,⟨(R (R Z915 u66 66) u114 114),(R u52 Z2680 52),(R (R Z4490 u100 100) u114 114),Z5636⟩,⟨Z1224,(R u121 Z2957 121),Z4988,(R Z5854 u114 114)⟩,⟨Z1773,Z3566,(R Z5333 u93 93),(R Z7223 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7614 u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u102 (R u98 Z1951 98) 102),Z3649,(R Z5384 u114 114)⟩,⟨(R u109 Z632 109),Z2461,(R Z4259 u93 93),(R Z5519 u93 93)⟩,⟨(R Z1075 u93 93),(R u126 (R u102 Z2812 102) 126),(R Z4671 u127 127),(R Z5688 u100 100)⟩,⟨(R u92 (R u74 Z1328 74) 92),(R u92 Z3104 92),(R Z5042 u114 114),Z6725⟩⟩,⟨⟨(R Z294 u66 66),(R u71 Z2019 71),Z3803,Z5410⟩,⟨(R u7 Z723 7),(R u121 Z2544 121),Z4319,(R (R Z5571 u93 93) u127 127)⟩,⟨Z1127,Z2857,Z4723,(R (R Z5707 u100 100) u127 127)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z3315 u127 127),Z5238,(R Z6814 u108 108)⟩⟩,⟨⟨(R u7 Z340 7),Z2207,Z3880,Z5440⟩,⟨(R u65 Z849 65),(R Z2661 u116 116),(R Z4416 u93 93),(R Z5596 u100 100)⟩,⟨(R Z1203 u20 20),(R Z2926 u116 116),Z4964,(R Z5816 u127 127)⟩,⟨(R u92 Z1633 92),Z3501,(R Z5301 u114 114),Z6959⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R u12 Z2261 12),Z4111,Z5489⟩,⟨(R u84 Z952 84),(R (R Z2741 u54 54) u61 61),(R (R Z4510 u100 100) u127 127),(R Z5640 u114 114)⟩,⟨Z1232,(R u57 Z3019 57),(R Z4995 u100 100),(R Z5858 u114 114)⟩,⟨(R (R Z1814 u97 97) u100 100),Z3574,Z5343,(R Z7264 u31 31)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14626 ok14626)
