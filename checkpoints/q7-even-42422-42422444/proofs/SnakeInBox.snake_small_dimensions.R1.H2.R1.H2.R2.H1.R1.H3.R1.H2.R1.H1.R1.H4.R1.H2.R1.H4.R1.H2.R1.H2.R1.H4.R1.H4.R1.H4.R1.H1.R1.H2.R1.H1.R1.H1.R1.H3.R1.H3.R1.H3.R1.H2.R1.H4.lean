import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s24542 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008911878976176192) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 8855446061760190873654) (lf 11611185315) (lf 11611185315)) (node (lf 13893214411) (lf 8781560015069509140550) (lf 13893214411) (lf 13893214411)) (lf 132507057660081)) (node (node (lf 42333143932933) (lf 7896017195049270280216) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 9150621006130030886998) (lf 1433647) (lf 1433647)) (lf 14430150867) (lf 3293455)) (node (node (lf 46732801187861) (lf 810733701947621404) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 8781505937789120135176) (lf 105015642841255) (lf 105015642841255)) (lf 15101305045) (lf 3457357)) (node (node (lf 85772310036618) (lf 8486322028001467220020) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953452704) (lf 8781370836397368541204) (lf 12953452704) (lf 12953452704)) (lf 9076870068535266394278) (lf 819740903416971292))) (node (node (node (lf 1204359) (lf 1008922874092453972) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 7896125303430559924288) (lf 12282290339) (lf 12282290339)) (lf 8707854109071898132676) (lf 135255098540210)) (node (node (lf 1187979) (lf 918817891968040984) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 855768599447978010) (lf 16040452267) (lf 16040452267)) (lf 1761367) (lf 3162407)) (node (node (lf 7822230220957885309074) (lf 9150620974244193681436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705079) (lf 6272559594774731063308) (lf 8120705079) (lf 8120705079)) (lf 6510338081) (lf 3539307)) (node (node (lf 990878240020267148) (lf 8265060178308352278580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5704884293) (lf 7674701301061115166742) (lf 5704884293) (lf 5704884293)) (lf 16712081641) (lf 1035922479140667403))) (node (node (node (lf 11074084997) (lf 1117015861950873696) (lf 11074084997) (lf 11074084997)) (node (lf 15637815433) (lf 9150593972437638709312) (lf 15637815433) (lf 15637815433)) (lf 7449862223) (lf 16577781975)) (node (node (lf 5435957257) (lf 8265060162915189489688) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 5682272789415183171592) (lf 12953460909) (lf 12953460909)) (lf 6510272597) (lf 3375413)) (node (node (lf 963853893275631750) (lf 9150404810258172526636) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124061) (lf 6272586616372495335436) (lf 4094124061) (lf 4094124061)) (lf 15504007331) (lf 3441021)) (node (node (lf 87046200935750735069642768) (lf 8855446060660679245876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127008023109831) (lf 7674701306558673305632) (lf 127008023109831) (lf 127008023109831)) (lf 1974509) (lf 1116991672963498036))) (node (node (node (lf 1122313) (lf 6715317487938654404632) (lf 1122313) (lf 1122313)) (node (lf 94569476931722) (lf 963886875604074580) (lf 94569476931722) (lf 94569476931722)) (lf 62128917192781) (lf 210014640652350)) (node (node (lf 1543675923) (lf 9150620972045170425880) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 7674566185375712411656) (lf 12282388643) (lf 12282388643)) (lf 991329) (lf 3244351)) (node (node (lf 270361) (lf 9150539918246993887276) (lf 270361) (lf 270361)) (node (lf 105565935550638) (lf 8560081960708442816524) (lf 105565935550638) (lf 105565935550638)) (lf 131407277777123) (lf 83572212318232)) (node (node (lf 2617548835) (lf 8855301946572114755638) (lf 2617548835) (lf 2617548835)) (node (lf 663621) (lf 7674737338654227218470) (lf 663621) (lf 663621)) (lf 131957436235982) (lf 105562176487482)))) (node (node (node (node (lf 286731) (lf 105562445267008) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 9150666024534118629430) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 8560289158177139441734) (lf 1679437) (lf 1679437)) (lf 1085498367919390896)) (node (node (lf 6346382602072256233604) (lf 8855247886883911794712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 1117015860944126048) (lf 7449485359) (lf 7449485359)) (lf 1761491) (lf 3227927)) (node (node (lf 117108525670547) (lf 9150404801462079504412) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 7674737322161552801800) (lf 135802505322663) (lf 135802505322663)) (lf 14832803997) (lf 3318163)) (node (node (lf 15944730714125) (lf 1008905279020417076) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 7305793440084505690132) (lf 5033746499) (lf 5033746499)) (lf 9076870067985174806694) (lf 1008892087766876188))) (node (node (node (lf 1597579) (lf 1117009264881107028) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 9150503900445091135552) (lf 15503646887) (lf 15503646887)) (lf 8707854107422429315212) (lf 2023543)) (node (node (lf 1433739) (lf 83569997725720) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 1071971068376105040) (lf 1450033) (lf 1450033)) (lf 122609976631495) (lf 3309863)) (node (node (lf 1237015) (lf 810742494819418156) (lf 1237015) (lf 1237015)) (node (lf 8120606745) (lf 7305577262904345001996) (lf 8120606745) (lf 8120606745)) (lf 123709890896033) (lf 3408241)) (node (node (lf 4228128799) (lf 7896161325630509187124) (lf 4228128799) (lf 4228128799)) (node (lf 14295867589) (lf 7674728322658879438870) (lf 14295867589) (lf 14295867589)) (lf 61030076604459) (lf 819754097288069172))) (node (node (node (lf 13221601413) (lf 126453166194790) (lf 13221601413) (lf 13221601413)) (node (lf 127555161342088) (lf 9150666030031676768320) (lf 127555161342088) (lf 127555161342088)) (lf 16040730831) (lf 2039929)) (node (node (lf 9731940489) (lf 8265096191712208519192) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 7231799291609604079624) (lf 12953460881) (lf 12953460881)) (lf 794711) (lf 3506485)) (node (node (lf 1677910037) (lf 7822284272944942678060) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 6272613637970259607564) (lf 4094074925) (lf 4094074925)) (lf 129757943185604) (lf 3359103)) (node (node (lf 106113677893777) (lf 1080962874132480052) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035945575865442438) (lf 8781415881189735350308) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1941677) (lf 864791193341919286))) (node (node (node (lf 10268844169) (lf 9150287705672744402968) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131661) (lf 1008922871877861460) (lf 26941055131661) (lf 26941055131661)) (lf 132505178595533) (lf 3195139)) (node (node (lf 12013707411) (lf 6715389547731715719196) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 7674593206973476683784) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14967087259) (lf 3522881)) (node (node (lf 88520954929289) (lf 8855446056262632734764) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819284142) (lf 8781505939988143390732) (lf 12819284142) (lf 12819284142)) (lf 131407277777095) (lf 954846693215076376)) (node (node (lf 11476967587) (lf 9150503894947532996662) (lf 11476967587) (lf 11476967587)) (node (lf 565257) (lf 8191291208715307974694) (lf 565257) (lf 565257)) (lf 1080995317645164718) (lf 123154631229498)))) (node (node (node (node (lf 548899) (lf 1116998270033264704) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 963886874261880890) (lf 12148121765) (lf 12148121765)) (lf 12249124497688531386380) (lf 974899)) (node (node (lf 7527046286980775231620) (lf 7527091320773662916632) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 1117024657037197418) (lf 4228243495) (lf 4228243495)) (lf 1728659) (lf 3244315)) (node (node (lf 99516071190661) (lf 8486367050803601473564) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161190) (lf 8560226073697495678984) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6510338135) (lf 3359079)) (node (node (lf 10478020867438799912972) (lf 7527136372163099492404) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15235326147) (lf 7674566193072293806102) (lf 15235326147) (lf 15235326147)) (lf 8121032807) (lf 1116978478823964700))) (node (node (node (lf 7158066364012550996100) (lf 1035945568885194763) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 954868681233039424) (lf 11208532105) (lf 11208532105)) (lf 5436465223) (lf 974951)) (node (node (lf 1695919) (lf 7822284261949826400280) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678124) (lf 6124949611188743929864) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 135804653068439) (lf 3457325)) (node (node (lf 84023517438318590189256710) (lf 810742498040643628) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638710399019) (lf 8559955859918876213260) (lf 34638710399019) (lf 34638710399019)) (lf 123709957996704) (lf 3473779)) (node (node (lf 6375596059) (lf 9150539922645040398388) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 8191291199919214952470) (lf 954875284410613892) (lf 954875284410613892)) (lf 13355938164705535279146) (lf 864790093830291508))) (node (node (node (lf 73735) (lf 1117019159478976523) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 8265105227498765598796) (lf 58827831877675) (lf 58827831877675)) (lf 14966972615) (lf 2040054)) (node (node (lf 10805715081) (lf 8265105198911463276568) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 8191029983444245594120) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 712729) (lf 3227961)) (node (node (lf 1677910025) (lf 7822338316140471222316) (lf 1677910025) (lf 1677910025)) (node (lf 35738356244535) (lf 6125057699778824273932) (lf 35738356244535) (lf 35738356244535)) (lf 129757942939812) (lf 3506559)) (node (node (lf 123708011454617) (lf 100062672142390) (lf 123708011454617) (lf 123708011454617)) (node (lf 7047012421) (lf 8781505953182282924068) (lf 7047012421) (lf 7047012421)) (lf 7584211051) (lf 963870385144250422))) (node (node (node (lf 221195) (lf 7895981166252251250712) (lf 221195) (lf 221195)) (node (lf 90673421238057828838834188) (lf 8855473099850629562452) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 132505178579089) (lf 3178761)) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 99517749035156) (lf 7305676339897124077576) (lf 99517749035156) (lf 99517749035156)) (lf 122060556353690) (lf 3260743)) (node (node (lf 87971199107220) (lf 1116987273641803820) (lf 87971199107220) (lf 87971199107220)) (node (lf 35738356162593) (lf 5903633724897170210836) (lf 35738356162593) (lf 35738356162593)) (lf 131407143526599) (lf 1008889888475185176)) (node (node (lf 12013854883) (lf 954863183674900534) (lf 12013854883) (lf 12013854883)) (node (lf 7047094281) (lf 8560081977201117233194) (lf 7047094281) (lf 7047094281)) (lf 62129856716849) (lf 131950724382778)))) (node (node (node (node (lf 1204357) (lf 1117004867103031372) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 1117015860944044090) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 130305886871749) (lf 2023603)) (node (node (lf 385055) (lf 819738702179123224) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 855760902866583564) (lf 12819243183) (lf 12819243183)) (lf 120960574963860) (lf 3178785)) (node (node (lf 117110136348821) (lf 9150503880653881835548) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362526773) (lf 5682263784414951669772) (lf 4362526773) (lf 4362526773)) (lf 123710025162959) (lf 3359083)) (node (node (lf 121506840682645) (lf 8486367063997741006900) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161633475) (lf 8781397859094644441110) (lf 14161633475) (lf 14161633475)) (lf 1908967) (lf 864785690750451719))) (node (node (node (lf 4630585349) (lf 1035951068658057312) (lf 4630585349) (lf 4630585349)) (node (lf 15637733513) (lf 8486466149786613104704) (lf 15637733513) (lf 15637733513)) (lf 6375989323) (lf 7986798647)) (node (node (lf 2214731789) (lf 864774698452910104) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 6272559592575707807752) (lf 106114751783085) (lf 106114751783085)) (lf 1108007568553951382) (lf 3211569)) (node (node (lf 100615582834835) (lf 7084369473998944649260) (lf 100615582834835) (lf 100615582834835)) (node (lf 11584825526706189451290) (lf 6272568601973985820684) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1892579) (lf 3219847)) (node (node (lf 1318945) (lf 8855401024664405458996) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 7305766421785276301338) (lf 6912925767) (lf 6912925767)) (lf 7315742765) (lf 963869285632622644))) (node (node (node (lf 1122439) (lf 1117024658043895920) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 1080976068272013388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7583965263) (lf 1941725)) (node (node (lf 14027071633) (lf 9150548914451132366872) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 7674539163777948139528) (lf 3959873587) (lf 3959873587)) (lf 6510256153) (lf 3391803)) (node (node (lf 1677893641) (lf 7896161321232462676012) (lf 1677893641) (lf 1677893641)) (node (lf 4228341807) (lf 7674593209172499939340) (lf 4228341807) (lf 4228341807)) (lf 57731273252903) (lf 774702708119928856)) (node (node (lf 1008911880453062808) (lf 7896071254737473241142) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 5436399625) (lf 7674638259462424887334) (lf 5436399625) (lf 5436399625)) (lf 7449960527) (lf 1035927979182309430))) (node (node (node (lf 1269899) (lf 810731499703140376) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 9150666041026793046100) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1080978823360118928) (lf 3162383)) (node (node (lf 1220629) (lf 7527082315773431414812) (lf 1220629) (lf 1220629)) (node (lf 4228309015) (lf 8781442887394336833544) (lf 4228309015) (lf 4228309015)) (lf 1843421) (lf 3195211)) (node (node (lf 1269787) (lf 7527091336166825705524) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 7010456383720266088468) (lf 106115624206496) (lf 106115624206496)) (lf 135805726941351) (lf 1116976279532273688)) (node (node (lf 8338730055520019054755) (lf 8486466144289054965814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175202411205714526218) (lf 8781541985277836836906) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 13577312604388730732592) (lf 954868683447631936))))) (node (node (node (node (node (lf 155653) (lf 1035933476472012864) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 9150593966940080570422) (lf 12148056227) (lf 12148056227)) (node (lf 13758980291) (lf 8191291226307494019142) (lf 13758980291) (lf 13758980291)) (lf 132506789224625)) (node (node (lf 42334217805837) (lf 8264952076524132401176) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 1117010363385987158) (lf 3288719403) (lf 3288719403)) (lf 1745107) (lf 3326223)) (node (node (lf 99516071190675) (lf 8855247889082935050268) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841239) (lf 7305793433487435923464) (lf 105015642841239) (lf 105015642841239)) (lf 15101305037) (lf 3490125)) (node (node (lf 1286173) (lf 819754095341912116) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 8781388850795878055956) (lf 1597507) (lf 1597507)) (lf 8781695141208057757862) (lf 954848892238331932))) (node (node (node (lf 1597575) (lf 1035944469373550603) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 8265060184905422045248) (lf 15503515811) (lf 15503515811)) (lf 8117504253868195217548) (lf 991349)) (node (node (lf 1187975) (lf 954846689523875864) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 1071950177655177258) (lf 12819226791) (lf 12819226791)) (lf 6376054855) (lf 3211559)) (node (node (lf 7822230218758660702340) (lf 1116978477548781596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120623129) (lf 6493920523659648335884) (lf 8120623129) (lf 8120623129)) (lf 6510223393) (lf 3285391)) (node (node (lf 990879889489035404) (lf 918833287144243252) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747289283) (lf 8560145016600784257046) (lf 117111747289283) (lf 117111747289283)) (lf 1974505) (lf 94567328989228))) (node (node (node (lf 13221568645) (lf 1117015860944044043) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 9150620994035402981440) (lf 96768164659336) (lf 96768164659336)) (lf 14027448523) (lf 16577781943)) (node (node (lf 3288604689) (lf 8855355973274968883224) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 5903633718300100444168) (lf 11879686289) (lf 11879686289)) (lf 712789) (lf 3391797)) (node (node (lf 963870386017198214) (lf 864785690750566444) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575925) (lf 7010456379322219577356) (lf 4362575925) (lf 4362575925)) (lf 15638225061) (lf 3473789)) (node (node (lf 87046201075363972919787536) (lf 9150593965840568942644) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 963883583311200390) (lf 8781505950983259668512) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175177933) (lf 100064886734902))) (node (node (node (lf 9739988966106397196292) (lf 702645108646051864) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95668988559498) (lf 8855401042256591503444) (lf 95668988559498) (lf 95668988559498)) (lf 7584096337) (lf 210014640521278)) (node (node (lf 1812127763) (lf 1116976278525526040) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 6272640657369000624136) (lf 12282388627) (lf 12282388627)) (lf 794649) (lf 3277119)) (node (node (lf 204809) (lf 8265105209906579554348) (lf 204809) (lf 204809)) (node (lf 12886466742) (lf 8781442889593360089100) (lf 12886466742) (lf 12886466742)) (lf 128108608643271) (lf 864774700399067160)) (node (node (lf 2885984291) (lf 9150449851752004452406) (lf 2885984291) (lf 2885984291)) (node (lf 7047094341) (lf 8191246172719034187814) (lf 7047094341) (lf 7047094341)) (lf 131957436235950) (lf 105562444922938)))) (node (node (node (node (lf 548875) (lf 1116998268757737479) (lf 548875) (lf 548875)) (node (lf 1482917) (lf 954868679756480570) (lf 1482917) (lf 1482917)) (node (lf 44535388921925) (lf 8781695123058330501190) (lf 44535388921925) (lf 44535388921925)) (lf 1085498367650955440)) (node (node (lf 7526974222789667537028) (lf 9150395792063801491480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 9150666047623862812768) (lf 3154468903) (lf 3154468903)) (lf 14430134467) (lf 3277079)) (node (node (lf 117110136283283) (lf 864776894657544220) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 8191246156226359771144) (lf 135802505322647) (lf 135802505322647)) (lf 14832738461) (lf 3408225)) (node (node (lf 18143888187405) (lf 98963160514612) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 7674728321559367811092) (lf 13356277955) (lf 13356277955)) (lf 1908841) (lf 1035913683047514123))) (node (node (node (lf 1335443) (lf 1117009265149542484) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 7896161332227578953792) (lf 127005875364007) (lf 127005875364007)) (lf 8707854109071898083468) (lf 991351)) (node (node (lf 1695883) (lf 1080947480969297944) (lf 1695883) (lf 1695883)) (node (lf 62125695688749) (lf 5460866824533992112136) (lf 62125695688749) (lf 62125695688749)) (lf 118211661586583) (lf 3326247)) (node (node (lf 30238650343447) (lf 7084360466799689891884) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120705049) (lf 7453151215494289850380) (lf 8120705049) (lf 8120705049)) (lf 123709958095056) (lf 3441009)) (node (node (lf 6375612447) (lf 8265096207105371308084) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 7674737329858134196246) (lf 117111747289221) (lf 117111747289221)) (lf 58830516477995) (lf 819754097556504628))) (node (node (node (lf 11074183301) (lf 1080990361923141643) (lf 11074183301) (lf 11074183301)) (node (lf 127555161325704) (lf 954875278302806092) (lf 127555161325704) (lf 127555161325704)) (lf 13893198023) (lf 991351)) (node (node (lf 10805715085) (lf 954846691000483864) (lf 10805715085) (lf 10805715085)) (node (lf 16174817457) (lf 7305586267904576503816) (lf 16174817457) (lf 16174817457)) (lf 8120967255) (lf 3522869)) (node (node (lf 18143619768329) (lf 8265006130714777223212) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074909) (lf 7010483400919983849484) (lf 4094074909) (lf 4094074909)) (lf 129757943185572) (lf 3383707)) (node (node (lf 123708011454621) (lf 1116991671688314932) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466157489704943750) (lf 8560081973902582349860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906480301) (lf 954863185621057590))) (node (node (node (lf 684626317392527492) (lf 6641602569237720039448) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 24741897609229) (lf 8855446078252865290324) (lf 24741897609229) (lf 24741897609229)) (lf 132506252353743) (lf 3252619)) (node (node (lf 14161191059) (lf 774704901707366428) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 8191102041038283653128) (lf 99517816152213) (lf 99517816152213)) (lf 14967005339) (lf 3547567)) (node (node (lf 88520954912905) (lf 9150593961442522431532) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 8560181039900245147660) (lf 1581121) (lf 1581121)) (lf 131407277777063) (lf 963853892201398296)) (node (node (lf 12013838499) (lf 7896161326730020814902) (lf 12013838499) (lf 12013838499)) (node (lf 7046995977) (lf 8560226090190170095654) (lf 7046995977) (lf 7046995977)) (lf 131407076245678) (lf 126450682773515)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963882479772155980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 1008922871206674490) (lf 11611185285) (lf 11611185285)) (lf 12249124496039062568972) (lf 13651122103079349665842)) (node (node (lf 253969) (lf 7822239225953552613400) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 666609718516678668) (lf 7449468967) (lf 7449468967)) (lf 117112149942421) (lf 3277083)) (node (node (lf 117108257235077) (lf 864776897476165660) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161174) (lf 8781587002582412951560) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 12913153249393488019486) (lf 3408231)) (node (node (lf 88521223397525) (lf 7822284277342989189172) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 7010510428015306260502) (lf 13624729795) (lf 13624729795)) (lf 8121098345) (lf 810742500255236140))) (node (node (node (lf 1089541) (lf 117657073172566) (lf 1089541) (lf 1089541)) (node (lf 15637733541) (lf 8855392024062220468288) (lf 15637733541) (lf 15637733541)) (lf 6376005711) (lf 974935)) (node (node (lf 927837190414745734) (lf 7896071238244798824472) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11216124826914795126800) (lf 7010393326728413020168) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 135804116066455) (lf 3506477)) (node (node (lf 84023517546404981246148614) (lf 8855247897879028072492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638576050203) (lf 8781316788803793485836) (lf 34638576050203) (lf 34638576050203)) (lf 123709823778976) (lf 3252619)) (node (node (lf 4228112407) (lf 8265105214304626065460) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 6272613645666841002010) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 954862086109429812))) (node (node (node (lf 188423) (lf 1117019160754192486) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 9150548943038434689100) (lf 58827831894059) (lf 58827831894059)) (lf 16040714439) (lf 16712122600)) (node (node (lf 11879456905) (lf 8486466127796380549144) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 5903651732698609958920) (lf 1466419) (lf 1466419)) (lf 8120885273) (lf 3277113)) (node (node (lf 1677910025) (lf 918828889097732140) (lf 1677910025) (lf 1677910025)) (node (lf 4362592315) (lf 6272631652368769122316) (lf 4362592315) (lf 4362592315)) (lf 1892455) (lf 126452897726475)) (node (node (lf 123708011454609) (lf 1116992771199549494) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294601) (lf 7010528451209908797478) (lf 4765294601) (lf 4765294601)) (lf 7584211047) (lf 1008906381149601846))) (node (node (node (lf 352267) (lf 8264916047727113371672) (lf 352267) (lf 352267)) (node (lf 90673421238059478307602444) (lf 9150621005030519259220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 132506252353681) (lf 3227913)) (node (node (lf 12013756563) (lf 6715425576528734748700) (lf 12013756563) (lf 12013756563)) (node (lf 12148048020) (lf 7674611221371986198536) (lf 12148048020) (lf 12148048020)) (lf 122060556288154) (lf 3293511)) (node (node (lf 84122707067016) (lf 9150666019036560490540) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362477601) (lf 6272568606372032331796) (lf 4362477601) (lf 4362477601)) (lf 131407143526567) (lf 1008889885857349643)) (node (node (lf 15235080355) (lf 8855392018564662329398) (lf 15235080355) (lf 15235080355)) (node (lf 860169) (lf 8781442906086034505770) (lf 860169) (lf 860169)) (lf 13577312605488510992464) (lf 136348502523962)))) (node (node (node (node (lf 1335429) (lf 963886877550231636) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1117019159478976570) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 121510062301381) (lf 1859795)) (node (node (lf 647199) (lf 8855256894083166552088) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 891789699885613068) (lf 16040468655) (lf 16040468655)) (lf 117112082825364) (lf 3244321)) (node (node (lf 117110136283269) (lf 9150539909450900865052) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421721) (lf 5903624713299868942348) (lf 3691421721) (lf 3691421721)) (lf 14967038159) (lf 3391851)) (node (node (lf 720662262378037388) (lf 864790091615698996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 7010528442413815775254) (lf 15235375299) (lf 15235375299)) (lf 136905372803303) (lf 954857688331354156))) (node (node (node (lf 1409392645) (lf 1035951066443415563) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 8855401031261475225664) (lf 11879620745) (lf 11879620745)) (lf 7449731147) (lf 16712130791)) (node (node (lf 3288473613) (lf 8855301930079440338968) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 7231790284410349322248) (lf 12953460911) (lf 12953460911)) (lf 1108003719927611542) (lf 3244337)) (node (node (lf 118209782161559) (lf 7822239236948668891180) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575931) (lf 7231799293808627335180) (lf 4362575931) (lf 4362575931)) (lf 1859779) (lf 3375485)) (node (node (lf 53328528777241) (lf 9150548929844295155764) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 7453340374375221149722) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584194637) (lf 1008905281637974068))) (node (node (node (lf 1237127) (lf 1117024658312331376) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 1117004865827848268) (lf 783720904639398026) (lf 783720904639398026)) (lf 62128917192783) (lf 1933532)) (node (node (lf 14027202705) (lf 8486511163792654336024) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 6125039683181291503624) (lf 12282405043) (lf 12282405043)) (lf 991317) (lf 3440955)) (node (node (lf 204821) (lf 8265096202707324796972) (lf 204821) (lf 204821)) (node (lf 4228341791) (lf 7010528436916257636364) (lf 4228341791) (lf 4228341791)) (lf 61029808136231) (lf 810731504870522904)) (node (node (lf 1008911880453062800) (lf 8265006136212335362102) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 860231) (lf 7305766428382346068006) (lf 860231) (lf 860231)) (lf 110620845065368920025317422) (lf 100064887128118))) (node (node (node (lf 1400971) (lf 7084360455804573614104) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 8486511197877514797142) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1080987069898670224) (lf 3211535)) (node (node (lf 29139004497941) (lf 7822230220953321111580) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691307031) (lf 7305766411889671651336) (lf 3691307031) (lf 3691307031)) (lf 1810645) (lf 3244363)) (node (node (lf 10404098780955983101962) (lf 7822239241346715402292) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953567408) (lf 8781343814799604269076) (lf 12953567408) (lf 12953567408)) (lf 131407143297191) (lf 1116976279800709144)) (node (node (lf 1351717) (lf 8855401025763917086774) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 8781587021274110623786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192074449) (lf 963875882433953856))))) (node (node (node (node (node (lf 286725) (lf 1035933474257109003) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 9150620988537844842550) (lf 12148121765) (lf 12148121765)) (node (lf 13893198019) (lf 8560226107782356140102) (lf 13893198019) (lf 13893198019)) (lf 1085498367919587536)) (node (node (lf 95118293082253) (lf 8486313005409049673752) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 9150666042126304673878) (lf 3288719399) (lf 3288719399)) (lf 14295916739) (lf 3162391)) (node (node (lf 117108257235091) (lf 9150395794262824747036) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 7674728314962298044424) (lf 100617327796375) (lf 100617327796375)) (lf 15101304989) (lf 3244383)) (node (node (lf 18143888236565) (lf 8855256909476329340980) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 8781397857995132813332) (lf 4765294659) (lf 4765294659)) (lf 9076843046387410583718) (lf 963856091224653852))) (node (node (node (lf 1204363) (lf 1035944471856726100) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 918839884214009920) (lf 12282355879) (lf 12282355879)) (lf 8707800064226900869260) (lf 958549)) (node (node (lf 1433745) (lf 963853888912834584) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 1071961172771455038) (lf 16040452263) (lf 16040452263)) (lf 5839052823) (lf 3227943)) (node (node (lf 7822230220957683957892) (lf 9150666010240467468316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362510361) (lf 7010429357724455305228) (lf 4362510361) (lf 4362510361)) (lf 1585320401457250336) (lf 3342703)) (node (node (lf 2214846491) (lf 8855355988668131672116) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 8781505945485701529622) (lf 13758931139) (lf 13758931139)) (lf 2040041) (lf 1080958477897957420))) (node (node (node (lf 10000375941) (lf 1117015862219309152) (lf 10000375941) (lf 10000375941)) (node (lf 127555161342116) (lf 1080969471202246720) (lf 127555161342116) (lf 127555161342116)) (lf 14027448519) (lf 16577650871)) (node (node (lf 5436088337) (lf 9150503878454858579992) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 6124994647185017716744) (lf 16174686381) (lf 16174686381)) (lf 8120885333) (lf 3424565)) (node (node (lf 963870385950048390) (lf 1008900880973905964) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 6051252709085342334988) (lf 4362575917) (lf 4362575917)) (lf 15906709701) (lf 3506557)) (node (node (lf 106113677893785) (lf 1035926877456089140) (lf 106113677893785) (lf 106113677893785)) (node (lf 1035941177349128326) (lf 7674593222366639472676) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175177901) (lf 864791193073483830))) (node (node (node (lf 9731907717) (lf 7084252369413516525592) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 9150548947436481200212) (lf 1417261) (lf 1417261)) (lf 7583965201) (lf 210014103650366)) (node (node (lf 10134659219) (lf 9150666008041444212760) (lf 10134659219) (lf 10134659219)) (node (lf 819754100241744018) (lf 7305658325498614562824) (lf 819754100241744018) (lf 819754100241744018)) (lf 8120967193) (lf 3309887)) (node (node (lf 88520954929301) (lf 9150548925446248644652) (lf 88520954929301) (lf 88520954929301)) (node (lf 12886466734) (lf 7453340366678639755276) (lf 12886466734) (lf 12886466734)) (lf 128108608643239) (lf 864774700667502616)) (node (node (lf 2886000675) (lf 7822338321638029361206) (lf 2886000675) (lf 2886000675)) (node (lf 5436383241) (lf 8560181054193896308774) (lf 5436383241) (lf 5436383241)) (lf 1080995317645164718) (lf 116557561364538)))) (node (node (node (node (lf 286739) (lf 1116998269764829248) (lf 286739) (lf 286739)) (node (lf 1351813) (lf 1116998268757737530) (lf 1351813) (lf 1351813)) (node (lf 59928820162635) (lf 8781650092559614853200) (lf 59928820162635) (lf 59928820162635)) (lf 1085497268139327664)) (node (node (lf 7527046280383705464964) (lf 819738698957897752) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 1117019159479009382) (lf 4228243499) (lf 4228243499)) (lf 14430134419) (lf 3293463)) (node (node (lf 99516339658901) (lf 1116978477548388380) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 8560181037701221892104) (lf 135801968320663) (lf 135801968320663)) (lf 1826911) (lf 3490145)) (node (node (lf 10478020867438799962124) (lf 1080962874132086836) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13624713411) (lf 7674737328758622568468) (lf 13624713411) (lf 13624713411)) (lf 66528037642343) (lf 85771235967004))) (node (node (node (lf 1597587) (lf 1008923973335646294) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8265096213702441074752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1695823) (lf 8121147495)) (node (node (lf 1433735) (lf 1116976278525132824) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 5534653800828964536328) (lf 62126769446957) (lf 62126769446957)) (lf 135804653068487) (lf 3162411)) (node (node (lf 47832447000599) (lf 7822230229749414133804) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405189058732671000) (lf 7674512144379207122956) (lf 1405189058732671000) (lf 1405189058732671000)) (lf 123709958095008) (lf 3457393)) (node (node (lf 2080595991) (lf 954862084163272756) (lf 2080595991) (lf 2080595991)) (node (lf 13758931077) (lf 8191246163922941165590) (lf 13758931077) (lf 13758931077)) (lf 13355938164705535475786) (lf 98965375107124))) (node (node (node (lf 13221666949) (lf 1080990363735162982) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 8855392030659290234956) (lf 1400875) (lf 1400875)) (lf 14966972619) (lf 991337)) (node (node (lf 11879456909) (lf 8855392002071987912728) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 7453160220494521352200) (lf 16174686353) (lf 16174686353)) (lf 6510272537) (lf 3424567)) (node (node (lf 2214797335) (lf 8486367059599694495788) (lf 2214797335) (lf 2214797335)) (node (lf 4094009373) (lf 7305631306099873546252) (lf 4094009373) (lf 4094009373)) (lf 127558517031076) (lf 3408255)) (node (node (lf 106113677861009) (lf 9150666023434607001652) (lf 106113677861009) (lf 106113677861009)) (node (lf 5436399685) (lf 8781442902787499622436) (lf 5436399685) (lf 5436399685)) (lf 1957999) (lf 954863185889493046))) (node (node (node (lf 1138699) (lf 6715389545532692463640) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 9150593983432754987092) (lf 26941055082509) (lf 26941055082509)) (lf 132506252353741) (lf 3318163)) (node (node (lf 10403111059) (lf 7084324429206577840156) (lf 10403111059) (lf 10403111059)) (node (lf 12148162724) (lf 8781397851398063046664) (lf 12148162724) (lf 12148162724)) (lf 14966939803) (lf 3211591)) (node (node (lf 720660063086346376) (lf 9150620983040286703660) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362592305) (lf 8781541968785162420236) (lf 4362592305) (lf 4362592305)) (lf 135805324288199) (lf 963853892469833752)) (node (node (lf 15235063971) (lf 8265096208204882935862) (lf 15235063971) (lf 15235063971)) (node (lf 860241) (lf 8781587019075087368230) (lf 860241) (lf 860241)) (lf 1974385) (lf 126453166161978)))) (node (node (node (node (lf 1106053) (lf 1035940071326973963) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 1117009263874179130) (lf 12148056197) (lf 12148056197)) (lf 12249124497688531337228) (lf 2023651)) (node (node (lf 385041) (lf 7896026202248525037592) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 720652914045222924) (lf 11879702699) (lf 11879702699)) (lf 121510330671253) (lf 3490077)) (node (node (lf 117110136316053) (lf 8855301932278463594524) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107986125593821334) (lf 8560289124092278980616) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101321431) (lf 3424615)) (node (node (lf 86322065875085) (lf 7896071253637961613364) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 7305658333195195957270) (lf 14161600707) (lf 14161600707)) (lf 16175145191) (lf 819749699509993516))) (node (node (node (lf 872488965) (lf 1117010364392734806) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 9150539929242110165056) (lf 11879637129) (lf 11879637129)) (lf 7449747535) (lf 974903)) (node (node (lf 1187857) (lf 8265006119719660945432) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 5534689829625983565832) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1108007568553951430) (lf 3522861)) (node (node (lf 84023517546408279848181766) (lf 9150395803058917769260) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11584834534455804051498) (lf 5903633720499123699724) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1859683) (lf 3449251)) (node (node (lf 6375596055) (lf 8486466143189543338036) (lf 6375596055) (lf 6375596055)) (node (lf 5839118407) (lf 7010483408616565243930) (lf 5839118407) (lf 5839118407)) (lf 7584194667) (lf 954862086377865268))) (node (node (node (lf 319495) (lf 131950724382826) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 9150593979034708475980) (lf 58827831861283) (lf 58827831861283)) (lf 16040845519) (lf 2040040)) (node (node (lf 14026940553) (lf 963853890255241240) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 7010456377123196321800) (lf 3691421747) (lf 3691421747)) (lf 794709) (lf 3309881)) (node (node (lf 204823) (lf 8855355984270085161004) (lf 204823) (lf 204823)) (node (lf 4362592311) (lf 8560027917512914272268) (lf 4362592311) (lf 4362592311)) (lf 61029942616135) (lf 136348770959367)) (node (node (lf 864779649611399312) (lf 7527136373262611120182) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 663623) (lf 7674611237864660615206) (lf 663623) (lf 663623)) (lf 7449960551) (lf 1008906381418037302))) (node (node (node (lf 614411) (lf 9150359763266782461976) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 1080980466318524500) (lf 97318390243469) (lf 97318390243469)) (lf 1080987069898670284) (lf 3260681)) (node (node (lf 14161240211) (lf 810733698726395932) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 8781415865796572561416) (lf 1499191) (lf 1499191)) (lf 120960373571738) (lf 3342663)) (node (node (lf 87971199107208) (lf 819754092120686644) (lf 87971199107208) (lf 87971199107208)) (node (lf 11806208975238779502624) (lf 7674521155976508391444) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 127008828350631) (lf 1008889888743620632)) (node (node (lf 12013887651) (lf 9150539923744552026166) (lf 12013887651) (lf 12013887651)) (node (lf 12101532530699875680264) (lf 7674701312056231444522) (lf 12101532530699875680264) (lf 12101532530699875680264)) (lf 13577312605488510992432) (lf 136348770959418)))) (node (node (node (node (lf 1597573) (lf 963886877818667092) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 136347495776314) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 130306155323589) (lf 1859763)) (node (node (lf 647215) (lf 9150404799263056248856) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 936825696159399948) (lf 11745452199) (lf 11745452199)) (lf 990909030104334484) (lf 3277089)) (node (node (lf 6641530511650192507012) (lf 9150548916650155622428) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120623157) (lf 6051198665889813790732) (lf 8120623157) (lf 8120623157)) (lf 123160269340878) (lf 3441003)) (node (node (lf 990879889489084564) (lf 8855301945472603127860) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 8781415873493153955862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175145191) (lf 963864887586111532))) (node (node (node (lf 9463472261) (lf 1080987064931844192) (lf 9463472261) (lf 9463472261)) (node (lf 15637815461) (lf 9150548936441364922432) (lf 15637815461) (lf 15637815461)) (lf 6375989319) (lf 16712130775)) (node (node (lf 2214731785) (lf 9150449835259330035736) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 7305577260705321746440) (lf 16174686383) (lf 16174686383)) (lf 1108007568553853078) (lf 3260721)) (node (node (lf 118209782145171) (lf 7896026213243641315372) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124085) (lf 8559964867118130970636) (lf 4094124085) (lf 4094124085)) (lf 1859747) (lf 3391869)) (node (node (lf 53330676293661) (lf 8486511179185817124916) (lf 53330676293661) (lf 53330676293661)) (node (lf 118211393151171) (lf 8781505947684724785178) (lf 118211393151171) (lf 118211393151171)) (lf 7584194605) (lf 1080962875944468532))) (node (node (node (lf 1368199) (lf 6346382606463792283672) (lf 1368199) (lf 1368199)) (node (lf 783720904639398026) (lf 9150666036628746534988) (lf 783720904639398026) (lf 783720904639398026)) (lf 6510223437) (lf 7449862207)) (node (node (lf 7674638256168252833928) (lf 8855446045267516456984) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170915) (lf 7231844327605877866504) (lf 12148170915) (lf 12148170915)) (lf 696345) (lf 3473723)) (node (node (lf 2214797321) (lf 954857686116761644) (lf 2214797321) (lf 2214797321)) (node (lf 96111964126363120197550110) (lf 8560054939110678544396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 108203214782563847118798918) (lf 810731505138958360)) (node (node (lf 1008911880453030032) (lf 8486367065097252634678) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 581641) (lf 8560145025396877279270) (lf 581641) (lf 581641)) (lf 132507192058063) (lf 1116992772206690358))) (node (node (node (lf 1663115) (lf 7527082313574408159256) (lf 1663115) (lf 1663115)) (node (lf 1062944631225090188) (lf 8855446079352376918102) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1080987069898653840) (lf 3244303)) (node (node (lf 46731190542357) (lf 8264952078723155656732) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 7453340364479616499720) (lf 34638307581975) (lf 34638307581975)) (lf 1810637) (lf 3342667)) (node (node (lf 10404224882845061103626) (lf 7896026217641687826484) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953567392) (lf 6272613642368306118676) (lf 12953567392) (lf 12953567392)) (lf 135805189808295) (lf 774704907143184412)) (node (node (lf 12148056227) (lf 9150548930943806783542) (lf 12148056227) (lf 12148056227)) (node (lf 12175328513094859710474) (lf 8781587024572645507120) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 132507191877809) (lf 1008911876090232839))))) (node (node (node (node (node (lf 155659) (lf 1035933476740448320) (lf 155659) (lf 155659)) (node (lf 1417381) (lf 1116992771199942710) (lf 1417381) (lf 1417381)) (node (lf 927853687049044106) (lf 8781587036667273412678) (lf 927853687049044106) (lf 927853687049044106)) (lf 1085498367919587504)) (node (node (lf 112711552966797) (lf 810731502924365848) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 9150621011627589025888) (lf 4228259887) (lf 4228259887)) (lf 14295916691) (lf 3211543)) (node (node (lf 99516339626131) (lf 7084369465202851627036) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 7453376393276635529224) (lf 105015642742935) (lf 105015642742935)) (lf 14832804045) (lf 3277151)) (node (node (lf 18143888236557) (lf 9150404814656219037748) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 7453340371076686266388) (lf 5033730115) (lf 5033730115)) (lf 9076870068535266164902) (lf 963856091493089308))) (node (node (node (lf 1335435) (lf 116557561544788) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 8855355995265201438784) (lf 15503581351) (lf 15503581351)) (lf 8707854109071898132620) (lf 958517)) (node (node (lf 1695889) (lf 1035911484024504344) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 1071965570817966150) (lf 16040583343) (lf 16040583343)) (lf 52232641372183) (lf 3260711)) (node (node (lf 7822230220957885309060) (lf 6715425585324827770924) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120705077) (lf 7231790286609372577804) (lf 8120705077) (lf 8120705077)) (lf 123710025113761) (lf 3375473)) (node (node (lf 2214846487) (lf 9150503893848021368884) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 7305793441184017317910) (lf 14295802051) (lf 14295802051)) (lf 16712081641) (lf 1116987274916986924))) (node (node (node (lf 11074117765) (lf 126450951569419) (lf 11074117765) (lf 11074117765)) (node (lf 127554490237064) (lf 1116998268758081600) (lf 127554490237064) (lf 127554490237064)) (lf 14966989007) (lf 1117028512710705334)) (node (node (lf 5436219409) (lf 7896161310237346398232) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 7010438362724686807048) (lf 132504104607917) (lf 132504104607917)) (lf 5839167513) (lf 3473717)) (node (node (lf 1253401) (lf 1116987273641410604) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 6125039685380314759180) (lf 4362575901) (lf 4362575901)) (lf 15637979301) (lf 3539325)) (node (node (lf 123705863938201) (lf 9150620987438333214772) (lf 123705863938201) (lf 123705863938201)) (node (lf 1035945575395639430) (lf 8560054952304818077732) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1941709) (lf 864791188308672523))) (node (node (node (lf 10268778629) (lf 7895909108658213191704) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131685) (lf 8486511196778003169364) (lf 26941055131685) (lf 26941055131685)) (lf 123709085573325) (lf 3187075)) (node (node (lf 10403094675) (lf 6641602571436743295004) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 7453232278088559411208) (lf 1482805) (lf 1482805)) (lf 991257) (lf 3350935)) (node (node (lf 84122774184073) (lf 1008900881645305900) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935550638) (lf 7674701295563557027852) (lf 105565935550638) (lf 105565935550638)) (lf 135805726957799) (lf 954846692946640920)) (node (node (lf 11208532131) (lf 8265060179407863906358) (lf 11208532131) (lf 11208532131)) (node (lf 860229) (lf 8781559997477323096102) (lf 860229) (lf 860229)) (lf 131957436039342) (lf 117657073008698)))) (node (node (node (node (lf 548883) (lf 1116998268757737483) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 1117004865827602490) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124497688531386436) (lf 8781695128555888640080) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 974947)) (node (node (lf 7527046286980976582794) (lf 7084369463003828371480) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 9150666050922397696102) (lf 7449468971) (lf 7449468971)) (lf 1728707) (lf 3195163)) (node (node (lf 117108525703317) (lf 7527136358968959959068) (lf 117108525703317) (lf 117108525703317)) (node (lf 855784546461073558) (lf 8781541966586139164680) (lf 855784546461073558) (lf 855784546461073558)) (lf 53332690001999) (lf 3514795)) (node (node (lf 10478020865789331144716) (lf 1116991671687921716) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14161584323) (lf 7231844335302459260950) (lf 14161584323) (lf 14161584323)) (lf 7584161895) (lf 1116978478555529244))) (node (node (node (lf 1597603) (lf 1008923973604081750) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 8486457142587358347328) (lf 11879637157) (lf 11879637157)) (lf 5436465227) (lf 8121147479)) (node (node (lf 1695879) (lf 7527136356769936703512) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 5682227753418909384712) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 122609976533143) (lf 3195179)) (node (node (lf 84022336846697872777953286) (lf 8264952087519248678956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405189058732654616) (lf 8191020978444014092300) (lf 1405189058732654616) (lf 1405189058732654616)) (lf 1013431976714698912) (lf 3482023)) (node (node (lf 4228112411) (lf 8855392017465150701620) (lf 4228112411) (lf 4228112411)) (node (lf 14295801989) (lf 8560181045397803286550) (lf 14295801989) (lf 14295801989)) (lf 13355938164705535475754) (lf 864790093561856052))) (node (node (node (lf 13221798021) (lf 1117019160485757030) (lf 13221798021) (lf 13221798021)) (node (lf 58827026571307) (lf 9150539935839179931724) (lf 58827026571307) (lf 58827026571307)) (lf 16040714443) (lf 16712122600)) (node (node (lf 14026940557) (lf 9150539907251877609496) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607889) (lf 7674521149379438624776) (lf 132504104607889) (lf 132504104607889)) (lf 991319) (lf 3178809)) (node (node (lf 2214797335) (lf 9150449846254446313516) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 7674566187574735667212) (lf 1564735) (lf 1564735)) (lf 129757540286628) (lf 3473791)) (node (node (lf 123705863905425) (lf 1008906378532044854) (lf 123705863905425) (lf 123705863905425)) (node (lf 581701) (lf 7674701308757696561188) (lf 581701) (lf 581701)) (lf 62129856929895) (lf 963870384875814966))) (node (node (node (lf 106507) (lf 7084324427007554584600) (lf 106507) (lf 106507)) (node (lf 90673421238059478307651620) (lf 1035944469642133588) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 123709085556881) (lf 3482023)) (node (node (lf 12013723795) (lf 7822194192156302082076) (lf 12013723795) (lf 12013723795)) (node (lf 12148162708) (lf 7010528434717234380808) (lf 12148162708) (lf 12148162708)) (lf 122060556353738) (lf 3227975)) (node (node (lf 720660063086346376) (lf 1080958476085968940) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362592289) (lf 8781587004781436207116) (lf 4362592289) (lf 4362592289)) (lf 128108608413863) (lf 1008889885857349639)) (node (node (lf 11476983971) (lf 8486457137089800208438) (lf 11476983971) (lf 11476983971)) (node (lf 663561) (lf 7010555475006696325162) (lf 663561) (lf 663561)) (lf 62129856913457) (lf 9329000506)))) (node (node (node (node (lf 1138821) (lf 1117004866834595916) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1117010363385823290) (lf 1368103) (lf 1368103)) (lf 114912724082885) (lf 2023635)) (node (node (lf 647185) (lf 8264961083723387158552) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 792710508083281932) (lf 11879702695) (lf 11879702695)) (lf 120960574963908) (lf 3522845)) (node (node (lf 99516339626117) (lf 9150449837458353291292) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220062870) (lf 5534689831825006821388) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101321423) (lf 3457383)) (node (node (lf 88521223348365) (lf 8265006135112823734324) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 8560036930209727168534) (lf 15235342531) (lf 15235342531)) (lf 16712016103) (lf 94567328596012))) (node (node (node (lf 2483101701) (lf 1117010364661170262) (lf 2483101701) (lf 2483101701)) (node (lf 15637815463) (lf 8265105220901695832128) (lf 15637815463) (lf 15637815463)) (lf 5302214727) (lf 7986798679)) (node (node (lf 1140957193) (lf 8486367048604578218008) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 5903624711100845686792) (lf 11879702701) (lf 11879702701)) (lf 999917328870719638) (lf 3178801)) (node (node (lf 84023517546408279781031942) (lf 819749694074175532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834534455804051482) (lf 6051207673089068548108) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 7181492323) (lf 3187075)) (node (node (lf 6375858207) (lf 963869283418030132) (lf 6375858207) (lf 6375858207)) (node (lf 6912860231) (lf 7010528444612839030810) (lf 6912860231) (lf 6912860231)) (lf 7315742797) (lf 963869285364187188))) (node (node (node (lf 581639) (lf 136348770959466) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 9150621000632472748108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1712209) (lf 208914994790460)) (node (node (lf 11879587985) (lf 8855401009271242670104) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 7305604282303086018568) (lf 3959857203) (lf 3959857203)) (lf 8120967253) (lf 3359035)) (node (node (lf 2214797333) (lf 9150503889449974857772) (lf 2214797333) (lf 2214797333)) (node (lf 4228341815) (lf 7231871351402665394188) (lf 4228341815) (lf 4228341815)) (lf 61029942616103) (lf 702645114081869848)) (node (node (lf 1008894837687255184) (lf 7822284278442500816950) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7047094343) (lf 8781415882289246978086) (lf 7047094343) (lf 7047094343)) (lf 61030076833871) (lf 1035927978913873974))) (node (node (node (lf 1155211) (lf 6715425574329711493144) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1117009263874359380) (lf 792728653582860428) (lf 792728653582860428)) (lf 1008921229322190992) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 7084360458003596869660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309031) (lf 7010555456314998652936) (lf 4228309031) (lf 4228309031)) (lf 122059885199514) (lf 3408201)) (node (node (lf 87971199090824) (lf 7084369478396991160372) (lf 87971199090824) (lf 87971199090824)) (node (lf 106115691323553) (lf 6272586620770541846548) (lf 106115691323553) (lf 106115691323553)) (lf 135805726941383) (lf 1035911486507892760)) (node (node (lf 15235113123) (lf 8265105215404137693238) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 8781505956480817807402) (lf 1663051) (lf 1663051)) (lf 13577312605488510795824) (lf 954868683179196480)))) (node (node (node (node (lf 1138823) (lf 1008922873824018516) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1117024657037197370) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 114912724033677) (lf 1728691)) (node (node (lf 81605370723245044590002182) (lf 864774695634288664) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 855765300913094676) (lf 12819226795) (lf 12819226795)) (lf 120960574849172) (lf 3293473)) (node (node (lf 7822122132367603810436) (lf 9150593952646429409308) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362526745) (lf 6124985642184786214924) (lf 4362526745) (lf 4362526745)) (lf 1843297) (lf 3457387)) (node (node (lf 990879889489084556) (lf 9150449850652492824628) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 7305766419586253045782) (lf 1613893) (lf 1613893)) (lf 16712016103) (lf 1008900883859898412))) (node (node (node (lf 10000343173) (lf 1117015860944044039) (lf 10000343173) (lf 10000343173)) (node (lf 15637717129) (lf 8486511185782886891584) (lf 15637717129) (lf 15637717129)) (lf 7449731143) (lf 16712130743)) (node (node (lf 3288473609) (lf 7896125281440327368728) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 7674512142180183867400) (lf 132504104607919) (lf 132504104607919)) (lf 9076798001593970114710) (lf 3309873)) (node (node (lf 819738705199775878) (lf 8855256905078282829868) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094124077) (lf 6051225687487578062860) (lf 4094124077) (lf 4094124077)) (lf 15504007363) (lf 3416479)) (node (node (lf 87045020344130017658339344) (lf 1008905279691817012) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127008023044291) (lf 7453340377673756033056) (lf 127008023044291) (lf 127008023044291)) (lf 7315497005) (lf 1116991672695062580))) (node (node (node (lf 1630343) (lf 6641530511643681980440) (lf 1630343) (lf 1630343)) (node (lf 95669055742090) (lf 8265105231896812109908) (lf 95669055742090) (lf 95669055742090)) (lf 7583965261) (lf 210014640652382)) (node (node (lf 1204243) (lf 9150593950447406153752) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 7305631303900850290696) (lf 12148170899) (lf 12148170899)) (lf 8120868889) (lf 3522875)) (node (node (lf 2214797321) (lf 8855392013067104190508) (lf 2214797321) (lf 2214797321)) (node (lf 106115691372719) (lf 8781415867995595816972) (lf 106115691372719) (lf 106115691372719)) (lf 108203214782563847118798886) (lf 819738704125280280)) (node (node (lf 1335331) (lf 864791191127326774) (lf 1335331) (lf 1335331)) (node (lf 7047012361) (lf 7453376409769309945894) (lf 7047012361) (lf 7047012361)) (lf 132507192058031) (lf 1116992772475125814))) (node (node (node (lf 1155085) (lf 7822230218754297856024) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 9150593984532266614870) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 5839167571) (lf 3260687)) (node (node (lf 46732801155093) (lf 8486313007608072929308) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 7674701293364533772296) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1810589) (lf 3375437)) (node (node (lf 10537361555) (lf 8264961099116549947444) (lf 10537361555) (lf 10537361555)) (node (lf 106115624206496) (lf 7010483405318030360596) (lf 106115624206496) (lf 106115624206496)) (lf 9076870068535266394310) (lf 810733704162213916)) (node (node (lf 1351843) (lf 1008906379203444790) (lf 1351843) (lf 1351843)) (node (lf 12175328513094792527882) (lf 7674737355146901635140) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 132507057856721) (lf 1008911876090232843))))))
set_option maxRecDepth 524288 in
private def p24542 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9236ac7090da91c1e39187068da71c8c369469d8e461a7232bc7470cad1d0e3a286568e7b1cf432b47318e86195a309c7310c2534ee19981af051a0d7264cc055193132ce0718053196533de2228cf698d701ec6354c6580f63192618c05f1861310e06c8c42812301dc048408d80ee023260ec05d1839101e03e8406845b0174116426380f6098a12ec07b04b9097e03d825e84b701ec12d426180f609821e2c05f078904fe02d813e8287016c0a1414580b60512045c0770115022603b8088811f01dc047414180b605020c0c07903010f1e02f83c68793017c1e443c380be0f0a627c393189d304e02e8c129a7300f4064806a9a6f0a9c67446ad8d5a0962653c5c70cb5059602d8165194d1ac639786b09a6b016c0b4813e9a670a1c0618371055d330e17b8cae8d5f330c3574d07804200b41e243cb80be0f2a677c51d19bb122427a46e58e121b92657c29100aa06bc6778d068dc30bec35446a58d4a1ccc37046fd8dce1bf233cc0c300ea33742918caf0cf134c603c8d229a5f04e407b4c2780f6309a696c043186534ae15085ea9973015465c4d2981a201aa33fc58f08f9027e33f809e99bb10bc66e4d2781b6349622280b29a47036c690c4470165347e15e80b299df33bc3704d1d80a2324a67bc05d19ed33e667c81c29a1b0e246864ca99952027a64cc28b19311ce606d8d1a8ddb1bb437cc7390df1346e03d82950165346606b80b299730bdc10f4131813e32e40984d1780ba0a5c0594d1585fa1aa2689c2fd19bd344617a83688d071a0c04f4d0f80a2052c0984d0d8b520ffa67dc14b19f5342e33c809e9937326c10d4d098596179a681c0511a05341e199835c9a0b19cc35d4d03806e018a662c14b017a0a143544ca586e20ad2354c051196e1c243548219001a00146524cb780a219dc3468cc4995332dc10e46e38e461b8a33dc09f1952070a334c29906d1004e009809f0cf619a237ac6e70de9340614d860499e701ec67942578666095a67fc07304ad33f63a686d98e7e1b6267dc051017a069c0df812f19f332f434d4cf78ade0f2266cc077019a09d466c4cf583a214ca679c1ef053a098a678c34f06f91a06340809e98b7043417746ad8d5a316c1574cef8e661a9464c46638c6614443314ced85b20d5c19b473b8e76195a675c5fb0bcd323e0688c8e99d311240594ccd81923332673c1e50ab6087a672c7330d49338e34d86738e6619ca670c14b037d337e029809f197204da66ec0c7013d1b5e3a586d685671abc66182b2992b32541594cdb8e92198a614c623190a1d2632b8c290e911d063a0865699b3011c0444cc980e601540f28cc904b21a8c66bc7390d5d32de65b86a499ab072c1c04cd380aa3322668c5a30c0d333e1038278999b01dc01e80888cfb19f404f46ef8e661bba665c6a90e121bca664c1e50435331e1c484a70775315e0a88c928d1300fc62b466b81c61afa333c053017e054404f86790cfa199c33586710d1233160318003025d330e39c86b8998301f465fc44301651afe35f809e997b1ccc3444cbb81860dcc64b4cb98d1232de399867c8d7f19fc62a812e8cdb19b435f46858e6e1a1265ac053006e02f40a58c9380c6027c64986708d271c8c3494cb3835a04ba035c05900d532c61b982ae8d431cdc350468f8e721a3a33dc7390cf532be33386990381328604f8ca10d0132b602a8373043206fc35087370d3132ae0df809f1953324c34c4ca781ca04fa345c68b0e461a9a652c12f00c6328e34287370ce1328610c8c9f8cda1aa264ec2a306291c6e39f871a99371aa404f866d0d0132660f28218992f0abc64ac09f0d6e324e39b867899231694327472d8bea19be337872c991f0294069838106c9323610582ec9917141c24b41f383e207cc3104c8980d205d2643c13b062932163158662990716cc32d46c38e7e1b0a640c1b9070131fe16d82ee8e17195c292870b0e7931f631f865098f707ac0184c798c7a194263bc6350cc531d608c84988e171cfc3854c73890231c6284810f09311b163a4874b0d8107b632b81ed0d8931be27e865a8b37166c3294c6d839614ca167c7350d890afe16782bf016531ae14e825c88fb197c2f987490e961c9a23ac475014e11f2634c659092d319e00c802d0761319614f825c98c712bc25480f698c3140c0eb4c5f961a2c441ed8b0898bb0acc3508c5b8e6e1ada586c3ed07aa2c3262cc05f078a19041e14c5780b203440b5806a8de31bc462ac7230d15314e1e2856d8ac615b43104c51815602bc01841ed8e6a1d020f5c1eb03da188225bc641096e017c22583c4989f017c22583c2989b11540594c4b8a06109a624c6150c3612e2329c63b0ca5311e0b280e5023d10ae281842a988b028c0ed4c438a4e3106223847a987f0a6c2f444bd897a185c25b45298a52196a61ec20b0aa130ee25c84b70c8230e62228c3780be0e2c1e24c3580b211141e24c3380b203540354c31888a0f0a617c48b091a187c616c2ed0407085410180309857142c32d4c298e961cea613c2a104bd096e0f7825a984b195c358872f0e85308e2e58c218a06196a60fc61f0c2e08a418a4c1d8af6304a60dc74b0e91306624284870061305e2de82ad0bf1305616c835106760cd2609c1ef053a08b2207c5bb081d28de26784e1146d27de26784e113ed304622f846314a9) (q (ReplayFast.packedGroup 6 0x389e23d842699bb01f403c8cdc9c47388c7104e25838a0df2711c07700f219640cf81650341388627f865a90031f3426b87d48ff31fe426b88008f9301dc03c8505038e067a3d5ce210f920c9c3d54e2186420c743d84e1f8fbe204470ec3190f811f8e05483690fc5386e15485f68fc71f0c01281450fc631e43fa831d0f5a38661be81651ba5385e5bc818b168538560c2818716491f8e01281450fc631e43fa47e38fc60c843e14e13809202326aec13b0902125c25c84bb08a230da376c5b90baa1c3c3a68e0883ef16e41288d5c83eb07d40fb862087ff10dc1c483bb0dda0ffa708c43b0712156c1dd4e0f81c604c2706c07508721baa705c11105e5054e0a981349c1318c43304e0788a60f22701c05b1c0531d6282848118e938160a98b169c07017c25e4e0181b2032c5964b85850a0a245c24dff8096048a6fec07b053e02ca070c0e101c62c62098c053026137ee29f8df98c8618826fbc283055e1abc67f4df58506078c13382589be717c415a4df181da05126f7c45107911d4e22587529bdb03340464de784a217445fb4de39bc60e02428c1d10a0221426f1cd710a6532460e88c909ba30714648c2c10701212e280865a908f140424b483b8c7e36ca418c48909e1049e07381808243049c00c812090471744330480584220bb23d0c61b0a911e2e24184968ea70e4c1e2406f80de378c27d882280df01bc425883a80df1d4c0368831108e1e84037834d068a1e2c40281cb10a314cc29683811ae20df2423c8310fd7172432d406f8fd62144648883100de185c423865b092e374441187191bcb189439848318a02379240ac4970dff185c328406f80de0ea46f245b38b821832037c39f102a379c2d9849500de196a2d9cde7009a208c1d8838d098620c426a8d8d107501be03a806f0b66374437f84129097212c32d45f98e6219bc2fc4deb871a0ec26f4c61d0a9d379e6f08de59046378e3f58851098631e44184de189f6120c24c4dcd8b6a37326efc4830939374603a80730b663742423c5b9108d37761d4849c9bb7091415285ea9bb304ec32284be9baf19141894dab8596181a425c07500e616cc2e385c1102a212c4238dab0dfe37326eac4810935374e10582f29b8f17046e34271984a09c21c7c61b0a961524027838f0761373e2808dcb890212626e4c3a90a9d36be322813b06251fae6e48daf1b96188c03a80730fd61cec3888dce8fd717243f587a09ba317044258dcf908e37362e885b09b9716cc6e4c4e11076371e27c865a9b8b072c1be46ff8e221bfa6e1c645027612e26e0c53d006136fe16583809b7b11842dd84109b1f14f46c74dbb8e221cea6dcc48309dd1fae19f87ea9b6f170432d4db5858e0e026d9c5a10c9d0ce639d82d70dae0ce26d8c2d7067136be2e0884a9b5701d40378daa9b5b0b041bd4dab88c210426d4c44708e602ca6d3c29f06d1369602a86f30dde327c33e8da38012086a6d0c07508761baa6cfc4fd09e935d6024808a977703646ba4b8781b23482378c053094e1cf4378813696cb2eec5c3818916c9367601e808a9b3703b469a4d998a3612242774d9781da06026cac0a7014a179a6c9c2f9025d364607981809b1f14ec0184d8d891213e428a84ee9b17039c0c981809b13099c0f182b2994302c423c457780e2015414881af194115c62b885770c41361e284865a872f0e5c1ca86209b0b342c1d84d83888a0f126c0c481092d35fe22983c49afb0b6c176450b8a16329a6bdc2f7193135e602d80b28c03180432d4d77816e00d40314d758a4e076a6b9c5070cb535c614c8d229adf170c6154d6d823e049c07482ec9ad7034c0354d698b86196a6b3c0e50289359602d8d369ac7154c1e24d61828200b41e14d5f803201aa6aecd4d0669356e22a8d469ab30a142ab85ef0bb531361538c4c99c711446714d578d160872671c4af0791070667181c09aab0bec6594d5385ae0cd2625c5c71895354625783c29a9f111423b4d4d8dae1cea6a5c38b0761317614285570bde317410d4d49894e04da6a3c2a70bd135161c583ca9a87039409f4d41854e34fe22980b285670a0c15982589a7b0bec64c868b1965349e1b583609a1f033c20f808c8d5b01cc13381e30d5934360208d289a170e441c7862099cf018c6518cb299931d2432f4cc781b211da662c7030e8532d6020806a995b052c659431784ca34ca187c30f0c320c5a654c64d065932961ec8be89937030c65646ad85061ab2630c0551935317e02a8ca898a7017c6294b0d807e01aa3a5c1a7196912de25b84b884af01cc12b4747850e32923a2c0751a191cfe02b8ce68e7b10e466347378b16317a39ac50b18c11cce02f8d268e5f069c6874725834e3312391c28b19911c7e1f78b0c80c70144031421980aa086212cc07304b105ee038817a82fb01c40be43fb80ea0fea1ddc0570775087e02a821e8437015410d421d80aa087209bc053026d04ce0298132826b014c09a412f80a604ba1fcc07507f10ff603a83fc881f118420742e98c4e0ba21ffc07507fd1c5639a87148d9b1cd4366470f8e7e1cf2368c7330da11bae39b8d0a8dd31bac37446df8dd61b7a365c6eb0d951ad637586b48d2f1bac34b470d8e1e1c32381c70f0e051a5638786948e331cbc38f47178e5e1c5a380c72f0e011c463a587188e131d2c38846e78dce) (ReplayFast.packedGroup 6 0x2e262e08548957b0f641f28b8895772af41e68aba962b016c02c8bd89617017c02c8b1518120fc45854b1587b20f5c58a4cdd80be016c02c8b0b02a22eb2662c63d0c9d32ae0ba8173021a3112642c05f00ba01641ea83ef15c91dc63b884d109c620b23b8c77109921daa606c05f00b62f1624084ba976702bc31e851c8faf194460680af014618ec31f86550b4e11ec5e28bb30fad312e24484ba981b02bc63c851c980705545614bd996e22f640ab8be9829a2ad25ecc05b16e2016455bcac302922ada5b8c15d02b205445b84bd5843e1a2c09b4bd3815e028c23d85c308ed2f162a980af015a028c02f805d08f617a45f48c030ab630325d9c05d00b62eca5dfc05f00ba016c5d682fb17c52ee631f864e976f17241088b919bd20bb2570c05b00b22e44567814d15c12e460ae815117212ed629c858497672fa417d8bb097370a1463046e182a21b825ccc4ff03452dfe0f08b798526086a5b2c01d004600a40178c1909352d6e62883c496b321a4432832710bd2d5e05380a50bd52d260d4836f19552d0e0d680e3026d2cee02981b50d012ce61cd862095430a2c10f4a9f836604da42ac4fd08023662237c1d308de14ba413c17907ee13ca40cc05b02820094059481390da020c43047f989021fc63228620897f04ec32284be8fdf141429744bf891213bc3a984be8fcf0d343f347e98a9615240278dea8fcf16fc04187e58e621c0420a47e38c8a12d23eac2df02160bc2207ccc5081d1f3602480908f870dec15485f48ec304b403b807b0ec20b0413b4761840e04b22d0c12d034301dc03d85c90ff104b60d087c3025a1fd418e83230f5a1d846e9811509b61f92096c1a10f86209c09687cd0fa2193c2d087970fe21fa405580a100ee01ec23d846305f62f545ac826904d62f6411e8bc48fa318f43e847cd904e06843e1803b015602a4328863b0fda0da43f785eb0baa1bfa096cc790fce209c3e1803b015602a4328863b0fda17ac1b487ef0baa1bfc09687610e1b07441be46ff974a0bdc5cc41a183421bfc38647b980fa01dc625479b97a60bec5cd470d83420bfc3e6870d015602a403d87a70f221ee40c5885b06d2179c3cd88568f7320640418b7f007602a403b807b16720be41b48b5a834302dc0d0476d8a0e329a0d0c70d03421f3441587a710ae1da631284d985b21da20d0cc790f9a1f8c3ea81a1105e207405484d910aa1db20d0c07700f2142463c819f0342071408c876d06361ee23eac0b70fc61f5463c87868fab1f8c3e68827007601dc014801718f21f443ce881d0c9e1f54409808307420ec454f47d589fa1f5254fcb3b05f62d5a54cc45f0be521560e28cdc904f02a4013822d0ca602a4013859f04591f8e25087d10ca11f5605580a100fa01dc2e385a11c4d1f46055807d00f2185c28e84f68f9b1c343ef87e30faa02dc3e68c7909821f423f1c70d0fbe1bfe03e807909f21bfc27a470d80fa138438687d5016e1f346c684c50fa1062e281818a8e1b02dc38647b585961e060e883808e1b1c343c084db104d1e7e60d86608f370d5c6f3478185b2188c3b4c35703ed1d6608a8dd28ea31874176470d816e1e6c38684d70f3d1c363ca83230eb202a436dc1d119b9062e2e1818a8d9b081c13b452580ee01ec163827a85ff01dc03c82fe881b195c34b818e831701f403b846d084d0626128818580f6062c0c2818703122df20c2c18b00ee01ec590818516910bfe28281cb033d02de03e807909f602da0dec1bd05fe1d74080876885ff03f407d87b4837b1d5c3bf80ff0f0502de24184f4807706f405487e31c461e0442a8369004a051463c87910fbe0d0416c840d066e1b6c3668e1700f21f7c012813f028e04a45da8b791a6a2b5401d863505fd00ee03b8079168602dc01d807b176e02ac014828b03ca018c33886a10436154c1ee83c517711036012813f15320d043ef814500fa01dc03c84891b1a367c27b88451c2e20642868b651c2a18d466d8c77081a1d443868524837b21543c08e230fc6009409f814501520d840de8bb28ac3158431041bd98f21e4454c88110f220d04050807d00f212246c68d9f153e13dc0ed884510321d343a8850d037a1c3c3868525081a2efa54fc07d00f2122427b850d18ed2a6603b80790c4a189c54c8aa110561f040c48115153d2ece012814518f21f7a42ac7e3004a05143c0885496ff094442b4b778e6219bc2f9427b8b8a09ea36ec7190db92d06396873090ab31e41ab87de831701dc03d807916822ecc0c58b7690031c642d74781804a05143f18b7f0f0201f46c684fb06ae20023d5c5390c411e366dd85ae8f032dfc71187e30f56215432c862300ee01ec3c0877d058209ea3c0c78105b207dc3c647498e9219820fbc33f03ed21563d587e301520da464247a58e6219bc2fb47a38f4a21542de87a28f4b16d42dc87a4990b3864642837b05820b2c716831d1c521e52716c7bd0b7a1e4a70bc16506f932161a08623004a051403e80790e1e1d3424484f70a1a32123fcc20504f91eae05483610ff2388c3c08025028a028403e87ab176a36340ed47ab8ff21eac012813f028a01f408a8d8d10011fe65bf8025028a01f46c684fb06421fe25dac07700f22d2e5a58bb499bb0da41be4b7f804a33740a24b4b9c2a2dfc0c48b4a976b385c5da4e2b8416091a714c5b90fb5))) (q (ReplayFast.packedGroup 6 0x153279ec48b0c413cee1568b409e730ab42fa4f37869e39aa384c7090e4d3cd62e88cc89e6711342034f31863228f2797c5390a993cb60e28dbe9e5717047544a4b8b8215424aeca4b0b7e16dc4ae4a4b949616e44a84f298ba217ca00dc01b005e0ec26fcc5391bf13c9e286865e9e4b168c10685509e470e942a74ed79dae267c1a289349e4313747894f1f8a7a07fc2a746618c6a198278ec4d5140530ee0b28c3a9e3713845164f199e2e270c26a89b09e2f138426d89aa9e2b136c4f64f1391be1354467487b9dee21ea788c44d0a393c1602c805b02e9297e52f84d509c23c12784c31d0ebd297e52f84db1e113c3e0ce8df102e1297e52f84cf14d93c361e185829e17016c02c81729e13130c53f4f07863a1f4a782c4c914c93c0e02c805d04913c0629b85cf0b5d3bfe4458987063e267a2c9c5930b1e271a77ec5850afe089c2f34efb89c6132444048d189ce133c4684e13814e384a77bcef71df30dac7668319064a227277bcecd13c60c6c45e4edb86863b6a77ac7dd1de70c6c3bc4e958b823a52778c3a91ddf0e342034a59863a29624aac58b0ca5254e4a985b70b7216d44aa466b80a619aa4b7c96f0b7216d44b94eed9dda16dc2dc89569ddb25c42df8a5a9dd714443198cc8927f16e42da893e9dd318ac2e9858d08f93afe0878ebe9dcf190c1148ee58a7216642c04ee3889211ea4b4c5b50b7225a2770c5d30b1a17ca4edcead063a0c9c4ed4edf8b0a160422983c294b30ca444b460f8ba216b4307866088231184041841092df2a442de897092a7254c52c85bf12dd254e2dd85bd12a53b7602280889db70d244a54ed9869223c276bc3430692253a76ac6430a821882756cead14813b4e02280cd01113b4619588849d9f24bc1a289969d9b0c9c18e8329111d3b2e18d89e89d9314f40ff854a9d8f170429c85950a913b1618c89409d8719043104977864625da38ec2f70e3a1c542af4e9f8b823a7a495c92b11ce0d1447b4ec186860d2c1a488ec9d7f07140d14ea181f20ba232fc5d50c62197a680cd011d413ad62818eb49d7b0c9c4844ebb8a6e17542ae4dc18aa2152c1d68dc09a0334043064eb98b46183275bc64306291f8e24487e29d5714e43218eaa857f0afc1c04eb588da14aa759c46d0c09347e1668d1e808f011c0484eb183a214b259cc6190c9d0e661cc8b389d5f05e4278492b869a0d1c4954271810609c2209c0830e861c0c2094e9f87360e3474ac5a30a9125ee4bd89b11d3e28d24bdce9512f53ab618c8a029d5708a42c24b81858a333a5bdc31913d1061e5bd8b81030e2cca754c5390b2a152a753c443080d3a961a7837a9d470e4c22584069d43113c2f54e9f863227d2729ce5309793a46221852a9ceb0ca445a49139d22291a480c91312013996732899a9cbb397473a8e9d901a0c743e24e9b8c46189c3df4e9986860cf45064e97864e0ca44584e95864e0c744eb4e93858209fa748c32511c53a3e24580309d1b081c2a74e8b86422662744c7110e4d3a1e31a83550cc125ee4c9832112f539fe73f899691ff23fc1a389989d0b0c744f946c58d8a1982741c5390b3215fa740c1fb0a9d39fe190897e9cfb0d2c1a189169cf724141a3899e9cef165c29c8e769cf3169410385508e371c6c39485f294eb18c42e9865e94df29bc53a4e778c7615fa48ac34b06862452537c5d314dd29c62e885d514e11cde24686208e3f1cdc38f4d679ace05d26d8c33d1b6139d61938e7386321f722aec3b90ab9240e4818347133939c61d682138426153a737ccfd1cd539b63118625136139ae2e98e0892270d2c1a18912920324041a3899a9cd30b1c1bd4e67814a098c01581809ccb0c844c14e63933a261419089cc9cc333f4330487b911621ec190887686730cf419c4e5f8c4a0d2c080840c9cbb1ebc3df83210f51396e1bd81da9be7031c6f94cb1818632c2378c1b50de1364e0d98d9284af0a3412b474781861d1a3a2c4370e891cfe147873e8e7b015c39e4387885e0e1a72cc33d00e201cc6d84e578c4e0cf439847ef83961fba72ac2a90701205632c88149ca71f8c0b2459f8b3e194a728c2fb1c95393e30f83149acf050c6b381769c9b033c0474d3384ce34ca725c1e104312a860f28aa09c930cf419d887a9c8f012c0924deb86960d3449a4ab58a0212620adc15b15692c463228643078d1cde6f587368e3f37ac38f8b109bd70f746f54e458d1604d2721c1e1052208626cec0c91b39390624184f09c7f18846858e3d8a8200c2205c38b18610e1e1c3840b07f138ee2b48d7e98d707bc6354e3985220bdc62f4e3782ba02f403145e383ce08b22f0c5e10162178a71ac0490111207e021806a903738d440f84cb103538d626b84c510592de62ad8b789c53016c71483d307b22ea2719c1e11735106605780230832101a718c183030138be0d380c3026138b630d849c9c53016c02c8ac9079a2b3a713c2fd0e49388e2e983551c11386605f82850dd604c4338800300c5385e0f28c6099a70a2c6694d5d8c8a3572007c00f07753856672821a9c1f008c00a85c7076107060e08d0297630f645d84deb87de0fcc6024de98a72152a6eec61b0c2a12ea2c3c021002a30ac08f45838b0e18542c14dbb8a0e372a604cb1b034e2c5a5ecc685025d2ece2838ddc961706b470747d78fae16943278bb31615) (q (ReplayFast.packedGroup 6 0x210437f882d158a1eec5cb86451e0d2e5e2fe8841172e2b143dd861f00ba016c18a8f0697cb05d45d7c173038a04925cbc6ff105a017c02d84ba958b1bfc416805f00b62b14646861f09752b1630c8c8c907b017402d88398c3a185418a47d385b6323237fc5fd099e21022fec7d70a1a17f437f8e03105917f62fe805f00ba016c02c8ac5172a0f7c2d28b968dff17f43eb80ad00be017402c84a718fa1f4c17c8bdb1eda169441c824917ca0d9c2c782cb107917f62fe8c7d0fa517f617d8baf0b4a2ee43e9805d00b2092405780ad0146017c02d82f71fba11ec16585fd06ce160c37f8ba30aaa20e27eec5a500be016438f4baf8b4a2ee43e9805d00b20924056805f00b62ebc17b8b9f06ce167c16588390b1e20f27edc5c5058e181a7b6c53900be01747b64fc385520dea760c4a1103620a426088409cfb07d41314e7b9cfa39ea6f9c2891be524ae760892a9ce3172c7384e798b9239e26e4c5c71b91326e27c8fc28f1713ec3c546bf80a61afa212c2851935070605e81c08847109432c84229c870bdc7214fd98d4e19d4031800504352c2e0388b0a98f7010463d4fd7842209fa7eac5c10c0d3f4e02683b09f930b7c1774fc181b233a24efc5c10c1122664ef832b11313ef62e085a30a950dd61a282ad06e9346614d8d189f770aec1bc4fb594c214547c8c4db09c229a27c2cf85152216ec52d4f858b6a16dc52e42b984fe09f415c8262809317042d1804904161d427b7c07700fa10a27b4c07900fa13d27b3c06b04953d6e09e84bb1f4e12e27a2c643045204f418a4d6f9f163e42024cd6f00913c9609d8dc30c3e375a754c6170c3203da74fc5c1075a3c92024c5c11b0e012273fc77b10220c943e04e5d86560c9c3ae40c98c8608a476f408d819202323f4cf631cb9177629d83a70a9101262e085a31d920e3c0248ec71d5214e46a5820d0fd23d6c1d8838b0052008c63382e51e8a3d9c7c2851d045e17742c14dbf9f7628d2024cfc10b82168c0248fb493b7276c73f40498b82168c74f82bd1b7e13fc1c78f631ed2319c76480491f620ec41c58edb047613d47b38d310e3d3bde2d1871e9d3f17042d18049057a0b346df838f1d92397427f8ef70a9214ec74f817f1f793bde63383b11f620b940148d0b0c8e366627f8d989db715442a5853b076121ee76d8ef710f53a7e74f817f18a101267e085c10b463b241068f250086092c1238297045a0b34165854b0c3a0134024801d002a005c27f8f6f1f9218041e3871e9fa317041d78f248eeb138427387749ed315442a4822f1ed13f3e187822f0a96187430a83129f9b14f40ff822103f13d663158f588af315e43104023802a008c1d84fcb86a622326a5c5a30b823aa429c82291f8e08346a54fc982760d946eb4f6f81663dbc0d14d999b3202ca7e3c6430b093f160e483809e3b3c5478e4dbf859611dc0e48dbe9ed3187430a8f689f2729cc2ea8a76873b122c1ce4f3d8c8a3cf210ac2151f253eee2618a3c8673094419c41078346067c0838fba84df09441374a2b89b628aa7e1c51510613f062e08f5a9f7f0e9c242849c8e6f190439b4fbd89ea3eee03c80309f6301f47d84f5f86a60cda786cf5f1e193ee667784f29d3f3a7c2034fb784a20cd27dac47716ae181a7d9cb5708ed3ec61c680309f5f138426d8a12928b0d2419e89449aa70cf46a94f959f2a24d27d6c61f05dd3eae30d854e9e2b138478a4e6d8c4e39b27acc6331eb13c4678884f49f530a9c2f54fa788a20f123f8c2db0fe13e9619f8cec9f43360c6bf860a82ff13fc248817f1f423e8e79984f49f4313fc7b384f1080e05fc62844778c1a11dc3034f9384063e3c7c94f718c863e2c3104f219ee23c827cfc5bf04e53e761c58b5a9f370e2c7c748d189c22342376c6ed15113e6618a80f10c413e5e05283649f2b263c12889ca9f27041c1774f918c8a1cda3a8c7510a953e3e16e82df00613e2e1708f8a9ec701740568f629a1f01246874f8d92d613544b04477889211da7c5c2e300613e2622384769f0f17ac3054f858a3a1154223860a9c33015470c4f21941a0d5c4f14f139e423c4c2718a6c9f07191424682e30c413e062848c190062042424c4f7f9e320c9c7b94f7d8276370c25e848b07893dee26788949ef304ec1874f77821a0bca7bac62706713c7678e89f49ee73c6c51a84d514813c6e26d8f1a9ee30d541a989d281d303a407586209edf029c0ee4f6d8b2e18ec2c24f6b85c60c427b4c36506213d9e27f84ee9ecb0d4c7354f6380b60d941874f5d8ba211f24dcc4cf13712ea67ae84dd17513d86273887e9197136c27388ca918f136c27388c690e3133c273887092b3136c267895894c3136c2678a609457133c5154f5f8c8216027aeca6509a2233a5d4c4c311b12e9e5d48ac907b22e9a766c13f097525de766887b8c9221ec19589769eb7141432d4f598c622a027abc0a506cd3d560e385329ea70e2c1e34f51849232d4122455d8b9e157272ace550be93d3e28484989e9b0c9446f4e3d8c82188429f8e3c9e97133c4d94f498656220a7a3c3a309393d163208e3e9dff0c8c4444edb9dee3bfa762cec5129d1e7e3cf8a289d5b19146434b7b9d5a270a3cfcb7b134d1c9e3cf87268e0f027c38385129d9f3b6c7674f43872e0f2a7a0c19d033e011409147a5855a0d143d24f3f8416) (ReplayFast.packedGroup 6 0x387673b87df0b160914408820b1c39404603b807b0d992f7e054812d06c11f4603e80790c2e2b9c3e84aed8a3a2b9e27c84f4959b02a405585eb0152009c116807d15ce01ec8088aed0aaa21223f6c03b0152009c11680ab00f617ac5668bdf202215643ec83570fd9404657185a915d92f7e57785a916012b360548027045a01f457e8acd15ce2f7c17e87d89cef36b40964afb86662bea587cb0f0aae2b9256fc14d15bd2c1e03d8af100fa2c1c58785a910ae39dc4244dc18b8e3702807c02f005a0b92806c5c70a9138b628383a91c5a37226cfc02d091e06046cf500b8b9630aa200c4010a2e13ba109c5c9075e084a804c27d200f033404542018a7a08046e450058c4616345a0500391be1184462500188a635e27ffc1cb0a5935d61208380883f107c6ba4ffd807a05da40dc81b106903fe48d80ff120934660e28176857b0af411282488c0b34643024ffb878212f27fcc63506ae0d043a44ff788be17e27fac0e900613fce18a8f990ff20502137c33f04dd3fc602280909fdf0c9c45a4fed840e172413f4feb840e17242a54fe98a0e0ea424b4d6f9ade00c268cc4551a3115762c7855c9fcf06b40d28ac28c0318046814fe589022f6e322813b097502362848bda807b00f40464fe38902370a7f0cdcf0a023f7e02684969fbb0d5c16c83349f8f04ec0b940e781ce03ac2784fc380f60a847e04fbb852208727b6c2a104c53c2e22283c89e1308a41224c018a5603642964be78c4a1c3a5efcc0117be15545f34c018ab2155c600495992b21e9a783c0d5186200a4059835f1f753c1615385e69dc31a7435e43b780ae0edc37541f583ea0972682c4171dc1180668282ae883b196c20e86009de71a740e146018c02036c23c4eef81e20512770c4431ddd2fa60418874866f0b6419b415782ae06e45b88be89d370c1c1bc4df783c6099c6fb4cf9834e053467c812e992f01cc1418267192d3a4614182b490830bec4204e738b92152272ac0ed0281390622583930795376e16d804b05dd35ce005801118c135261c68f32975f17045d74bad8a722eb2690cd390485275628b8e9109dd25e669089d5064e25e2690c321063a264266ec13b02e9334608a82f2997f30f47c58eac9673082c59c82ec994b17043a84c85844e02ca641cf8f0062040c1774c3d8a7e0efc2c243918b82082c7648c3d0a960bc41c8804d020600c21cdc61b09e213d41cd8f32988b187c30c84b88f870d3c39487c2986f18641764be5977e208a5f1c2290c863f1c2c084530bce0a6c1af837a97b7306424b4bd38e2e1d3a5dfc34f1f852ec622f8ee0975f0b2c6684bad8b32152a5cbc2cb1e56168c30686070892376a5c9c59f0b4a2ee4575cc1304892b462e8862b06fa0d3c411874f0cde395238dc71b0b592b160278fb0902b28145218319138d1fce03c80d9197d0fe61c4843700ae01d40d686830dfa0fe23ebc56f186d1f2e06a80591a411ede03d829d01651ece0da8d488f1f13ec72047858b8635ca37fc31b0fb9139620c85fd00b6016437f817309ca1e142668779102a1f5a3c2c6511069139602d805902e6132c272876a881f16ec20746ff8bfa1e1437f85110fae3b0237fc021002a1e1409181250bfa10643db878f0f66016c02c86fe8f1f016c02c87d7106a1bfe19386ff0ff51e16057851d0f961e143eb848309f613c42fe84cb0fe62ebc3c747f3804200540c1811d0146016c02c8175158a076a3c2c7d709061edc41a87f30f0a31c456847f389061edc27d84f1004200540c187f302391f2e24180af0a3a13ec27885fd0832008400a85110f6e1f2c0c1811d0ca220d43f9c327158a1fea3e5c4830a221e14638881506521ece32887f288331f2c31e87d70bfa18fc3d984190c922bac2888bac8f9710643e58c450bfa2e4c27284d700420054782811d1bc21d9a3e5c5fd1726139426b84190c2e2e5c3e587f718e61d8a5cbc5fd09ca132c40d8c710ed51f2e2fe8b9309ca135c32283210f9631cc3af4b938f7e106457585fd00b601645cb8c45172620d426681750ef12e5e30b8b97175f17f476084cd18e21de25d6c3190f6d2e5e20c8aeb0f7e20d45c9c6451ce52bae2fe880d0fae18f428887fa8cd710bc3354ad186521daa20cc5fd09c21062562c05b00b200840c081c5021e05b2427c31d06521d7a314c2d7067a0cda20cc6290bfa10643df87b70a221f5a420c2f917b5106620c88410c523b0441a48418c5217f43eb863f0f66016c02c8021002a0c6c40a8baf1acd2056288876a8cc7017c02e805b174a2e4c2ad8b9e883318a430b85fd015e14743dd865917a6198c3f984ef083220523f9c5111069198e057851d0bfa017402c87d7106a198c1dc884f0c861f743f982fb194a2baa3f9c05b00b22ec456846638a223374288836b00be017402d8bbf175a2f8c3ee830f065a0d3c36786630fe61a14350874d1966326436c8db08f7713ec32d47b38a221f3a314c6290bfa016c02c863d0c8a3a6c3d987bb0f7e1f7418d877918e605d4701878f037214341a584fb19061c2c66d82f719091eee27085fc8f6718f42fe87bb0f7e135c3d9482d804200545f247bb8f7620b4322805b00b221040ba8f089083191402d8059004200545d78f08905b0ca43ddc6450c7a1f743dd8f0b1de51eee02d80590042005409281230dff07140ba45fd8bfa)))) (q (q (ReplayFast.packedGroup 6 0x129458b80d102d2050472a81431032006458c82f505360a9c15082a518662c8c5928b21163e2cb406381e50aed2b8e22a84a389462cba56bc37706cd0f461e88b2695ab15542d484a307fd2b366278b28957301cc70b4ab780e601d45908b2b088637f2559c23f12ab0f6c598472384ce1c8a464c44700b203541538c4d002633ac598484d886e10c45958b2d00fa1f2a425c5cd0b160aa4228884d0a26031c0618b2d1636149c4258cc70b86181a426c4510bde155c142884d163206940d68b1b162e12bc0b48d60909b21345908cd30d561b9c2ed85a9115f13b4595484d88a2016414f8dfd01a213ac58d81a7162e12bc6cb8df109d20c2c04281f48a2717bc2ab81df00e600245908c5d053e099412f41df850a01546308c9503be07941328c651641105e1c9844b00be17bc2ab85cd002637f459081e519a63174353826718aa2c747518417164e0fac5558c31196a144c62c84a10912051c58b8c7b05f6037c099484b818e310c5964849962e381468a482f87b22aaa382c26504ce31ac59043b7856a0dcc58d42b3856604fc00c83d507ba2cb46198aaa856701c402d83dd155605a458d83d507b606945968b3101aa08fc22382411bfa2c7411c8b231642099c58f8285018632c466983b70d6d09660f2825916f22ca212cc1e5052608fc58e8267043632642a982f50ea62cac2d4825919ae1ae41598b2d186a00b469a8cb116350ace2f882b28a272ccc61884af165e144c32e8b248a272ccc61884af165e110461a85530956128422280d500b637f4590828f105e15bc6298b1f060603bc0f28d35163606ac29085131c2a1c12417cb3301aa111402d8dfd16420a3c61884af165e110461a85531662004c05982a3163e079410d86ab0dce176c2d48b2b1d46105c1f3c3e7164d0e162ad8385087e0eea412c4af0acf197459745618ace1582042c0850345208624c8c71024d2076166860d01aa092a408cf13100f136c27384e111911e5e3cb880706520c94514480793220cac4d344ad895212b40f942b3818e0aca3f6c16318051f7e05e8ce08fb33e2c6eb47d18af6381a3d8ce49113e0d0c43c479b82ba05445c74797918a21f419388ae8f13052c09a4787809a04923c1cfcb111d1dfe1a880b28efb189c3f3415796e2055c55b475589023b0a390c1d106f1048e09187ad067e1e4a1fcc72106960fe2390c77f069a1e4a265c4cb098a135c41744cb903a132c41040138c9a004a366c0ab015217aa35ac0b70f0601e426284d70f0e326c3c441878202061a1c4c5c70711137e2e0884a89831ddc26f882487f30d243be43898a0e0ea47b74123867a0d243cb41079cba1d9419487b0803f02dc00f80770052009400b8027023e048c27f810684f70c6c3ef4013816e004a137c0ab00520f0a009c01304de09ea1a8c0ab00fa01e47dc427b90561354422419b898220da009c0130052009400b802712aa2d6a036c07700f2066c03d806d157109be00980ab005201e464d83c284ab0b1430341858c3218742bf417b85823fb2071c2290491004e1f980128177020c20a408180ee01ec13d406d80f606145be8b7302961d5a009c0130b162ee4040901100da162c42b88530f4e14dc2dc80e3102205ec3fa82510176170430385cd0b5e1c8435a86df04aa1f046a9824506da07ec1374255841609120bdc0e31022020480887a700da214c42b80ab015201dc03d817b0bca216c2e782ad17e62d8c57c826b04622f320bdc08100da02ac054858b0b8217ac30340e3810240443d3806d10a6215c05580a900f61fd4128817b010240443d388570fea09440368853015602a403b807b01c608c412985e510b6173c5f98b5f04da2f22129c5c1172d038e04090110f4e215c3fa825100da02ac05480bb0bd62eba05dc06d10a6215c05580a900f6179442d85cf01762fe2040c06d002602ac054807b0b1602045dc82cb0582215c42987f50bca216c3d382510b9e2bd45fc8235017715645eb408180da004c03b80790b162ee442b885301c6170416287a70102152c30e86151afa1fd41288253046a0c5473f816902ce02ea129c0ab015201ec0bdcaf10aaa17ac57a40818b16004c5dc806d01c60b143d3885310ae01ec117823b010209443fa40e38b162ee4429858f10b502ee0c2819b0f2101b6009858b1d55004e2c5801300da14e405d8feb025902ee29c8feb015202841688f2b0416194c70f408195e21564571406d81022f7c009806d015602a42f588490fda2c1a040c5c900ee01ec040406d80ee01ec03685c90103081c13e406d8152009c116807b0b1608ec0368b390fbe215c3d387f500762f7c096825110220d443cd406d815202842c5812d05a217042a586150c9e387a009c01320222f7a009c07d00ee01b403d80790d9a1f443ec87550fbe215c408803b0fea2b5c1a88ad515de2acc57e8af7158e094c12a80bb086e0e240d680e307f2027c0098693010205ea3ecc7d10d9a162c3ec86531092201a3ecc7d1015602a42c586530bd621247ea87d8909302a405585eb004e08b45668b0e8fb302a405585eb109a1f6442485d106aa2c023f6c7ed159a212256bc07b00f22bc457d8ad6959b156456647d197de162c3e8864e8d9b01dc03d86cd02592fbe42b87df015201ec0138e77102240443d38e1d045a08c4795885b055a1fd41a8825117dd) (q (ReplayFast.packedGroup 6 0xcc4598801301a2016405987b7044a2c846cd826703c62c6415886af04ad0e161529000843b054c4258b2506622cc400980d1162e087459784511a2e2c8c1ed82f906da0e121edc15300b203441988b31002602cc1528b331a2e2c8c4258b250da21aec367868503660be41b681551be604d459684a1070f149c28e421d82a6212c592821d0cba2cca1c2c155195108760a983311662004c0688059054a34fa0a9c33116620f9c1988b31103e0cc45988b43043a11242bb8169162e051c0218b1f06622cc400985891872102c590855309420e146698b971646054c399421d963e0cc4598801300b22ccc2ab8387008615dc0a38169162e0bec10e83ed07b61a9c5968b2918aa30e420584450716190478684a10c36187409980df1c7d15de0218d28870f0cc41f38b30870b079414283311662004c0688059028e05a458b82fb043202cc35382a70da62c941b68ca886630e1c594838506622c921c3c81901a208fc58e8387164a090459182f71c860db43538c550da62f7c5998e3b003a01ac0b4857697bf08fc58e8387164a390c35386d318aa0904591836d05ee2f7c2bbc577162d2f7e11f8b1d070e2c947218ce50d760904591836d1be62cb42228169104a35822bbcb2502aa06cc19684cf02690cc611c8331163d0e161c28b3310962c7c2bb8bd588922bba425c2391662212c5a1c3db1651212e02c80d100260a8c0598445103f0fb4596479d9aae04d21c3c3870aed1c8e3a98b2a8b13114c068805900f60a840594331847e2c747218ce50d761a8c66b824116460db414881e1070a2ccc1988b2100b23f0c5774331870a08fc58e858b1526099c6fa8cff05620abc19885b5018e2dda2bbc0d1047e2c740f0821700b237f4590828b04822c8c13b858904ce08643538c550e462ca41c28b33054e2134059857700f2005c5ef879d163201ac09d8b428e4701640688dfd164208fc58e824116460a2c0f082170b1208643518cd71bea1c8c59985a9165616643a943879032112c2228451085a0164068872316662b8c149823f163a078410b8b2b00ea2cbc59680c7103e2c9c2c482190d461be41c3481f963a078410b80d1103e05a42c48b170432327c59d4723854e38ec22980290165166e00985590aae2ca46a08b328b130bd40688b1f05f62c5c69a81691abd087e0d9805305fa002433e8cdf19ca003410f4009800e00245ea44a99666029421a843f088210ec5968b29165e2cac7518dbb0a2a31042cd85d91f6a2a2426a8a7682a7154c2508b1f03ca2c5c0a98b25054e19040da8b2f0e46186c25485888e472c5c0da8b2f035a2c6404d8553094207940a98b2505322c8c1538b330c8202c405680a909760efc2768b2b0b521c8c58e81eb006203cc6298b31109633ae1f98aaa82a70a0405281b305fa087c3538c55026a054c0a3806b1555332e1f78aaa98f717b42f8847b165931ae0d381a9162e0c1c5924bd78af62ca43a58aab01aa2bba3a5c57b17ad0a360698aab006e035c58d80db165a02d405281a7029631ac58f828d085e10c463d8b2b165208b472082f50942018c6518788851b02d40698aab01ae2c6c6358b1f0296069c01b8073014e02946758b29199608b417a80630e9619c41468685164a04d4180830909423d0a675c0d31556036c670c3d91659332e01780a7078931ee217843108662cac5948b2f095a3902635c1a705161b82621c147029630d609f8b1698070a0c1338d270c012dce1518b7297df1a145f782f5060e054c58b4bef983a304c5ebcb290ad62f361ef8b3096872d0c58b467989d60a7c1b4830106120e5c31085751f4d0b0e02f84511bfa02d433c8b2301a62aac1618bc98dc22c7a161c2c318d519e645784511bfa014c0a786790306399a5dcc4a105262e5c10e8557166208fc7288b1c972f1a9c62a82fb0269087614982fb04392e3e006821a970b016406980b295fb2bf45984b4983520a1c37546e386de06a4039828d013e2d2437181831a762df60c08b1896e707bc1314b7180e60a3433e4acd8ad61792185c30b15562b345b2c3dd16512b3609d842d07920c2c5558b65166610ec5668b2a96cb15a45b1c3f316612d7e1f28b26959b04ec1ee8acc8e730a141458b230e722c82185c13b02d22d8c5968b5f164a0c0c1858b65165210fc42682a716652d961cb8c3096c704ec218842f1652313c5954b5f96be03540bb4b5f82ee2c6c09d805b05ea10b41b78b0f165210dc21e843f16562cbc599807d01660a941508b1f164232bc2768b18961f3c1c618840b1e162d94515859f1b7d2c1e02e8d0300c62c7401981e7007200c46858b2695fb151c58e4afb860e2c7a57cc28510312bde1b981c295eb0f54700484d887a2134597400f801e2c7c3798af187ba2aaa379c23912a9003e0aa828505f6003c7258b330d4e1a8462a8671168604cc09a8b190006024c0d981b500f2018c5928b2f07aa2aac15387cb16590e162e68af515ee2c5c1208b23070a051c40c800f851210fc2ad82fb043a1a9c3558c550dea003c099438595e2034440f8b2715ea010458e8819070a156c3798c9f16fd2bde5998af501a205a440f8b2707aa2cb411f8c33163a006412082391a6a2c8c58f8b8505ea0e146658e4a95eb12842528b1702d2050400c8af198662bbe1ea8b2c95c70904591481984722c7a2bbc4a115c6) (ReplayFast.packedGroup 6 0x1c166888c5e8d2703b407886931652114422584f68d272bbc3498c7b164210b4053830d164a02fc58f80ed16320a2c01284451aca111c5948b33165e156c0d88ab88d2703b407880c1165a111c22184f6861b0c3434980ed163200ac66b81af01be0ccc0be46bd880e13f4278430d861a17640768b19035e02fc58f805500e203c4077828b005a027c3828b2f0d7a10c42178b29165612bc2b88e408d7b00b407780f1061a03b458c81af00e20a2c05f8b1f00aa176404f8025004210b40598705165e1af4353802b165a38046918b1b16460dc415a85ed0bd2154c6698cd68e0b10f459485711afd17660108025016a0304059844916590c36010802516660c3405a80c1105e02ca186cb3301da2c640d780bf163e0154038828b0bb21c14340867d193e1bbc18684a1104a2ca42ad83bb002232e2186c0ed163201c414581af017e2c7c02a87050d02327c016830d0ab60f1c594430d817e2c7c015826316422a8417a830c8f572ca42ad8e388e0b03bc0768441087e10ec5978b291656318c72045d99666154c2ec8643061b03b458c80bf163e0a2c015826316420bdc18645d981e203bc3d5456781de03b40168441086a10fc5978b2d1652318c618430d835e015403883331542274467285d90cf902fe05f8229017e0c1c5928021004a0c3405a80c101662cb422484470ace2cca186c30d16521c145774ad59eda2c82382c0ed163202fc17a8307164a0c345948705166604e409e8021004a3f042248b1b01660dbc06d80d51d362aac0ae88b7077222ca382c057035e01c41458021004a00ac21f86810dca19b41ed8b2d105e02cc70080db16362c8c658836f04ca34ec382482f965a111c2b343db843a20ba186c0bf060e2c9407780f1061a188409e802d0aea0f6c1e58b3308a2159a05fc0f101de00ac11680bf165215962ba857d0c4102fe07880ef005608b42b98b3301da2c641458c8511922aac05f856503622cbc2238ce0817f00ac06080bf165a2c8c2218447046e2cac5978b3115aa335e1318b208acb15cc4648aab166610fc02b80710aca335a464cb33087e015c1d9807101a2232411c8b1b16462cc40d2837301861a043368416990b008401280b3190a2aac10e80d5165932160128021016602d407880ef005608b42b98b33087e015c0768b1900e20a2c2b28c8519af324c1ef803719532cc41198b1c990b009401080b3034a2c6c1ec8e008acb051c0a186410c4215945e64bd7894a04da2f2cb2d01aa0f7c5554579979a2aaa147c021004a0354692428b851615e4599828f19e62c822bcc5790892114c5ef457985160a040108025005602cc1318b2105062c8c5eb82cd0bc915ce2b9857885172c7c1458b21050231ee01582628e730a4c59984490e712bee029805515f62c5a620cb1b034e364c0978b2505ea3d5a148c1b300a6030433880070dd60a441438b1f164608d45558237058530ce01b8955845e2c72251c45305362e14009895480172c7c0f08b2916f21aac67286f50016128c0a3825717bf2cb45dcc3d5165125561208b30801710fc149855b028e01541dd800b12aa2cbc12b8aee92ab034458d81ab0cfa030c591824112a92c2e14d8ce89193090411a858285870fc45984257818a2ca44aa8ae3047e2c7406a8447018a2ca40688b1b01862be411c8b1f06e6095c59988c90bf62c9423d81a91c86147c77986a684af034458d837303c2030c02c8b790d4e339434e86bb103e0ad45908c7b1bfa147c59281a9038503160688b1b00b21144062802d003a095c598824116460b0c619817106e612bc587814485870e2c59383e11659095e062838b164e095c0628395005a11440688b1b00b20b0c58b8ce3095e05145878dfb06de0c0c59242c3818a035400e806b01a204a40b840c588a201647d380c5163e15bc598801307da2cb406a8c84818b3e9c0688b1b018a2cb45dc8b0b166215a4599829305852c2e5dc80c5165a11440688b1b00260b0c1408285170a2c8a161cfa70aa611441e184a1095e2c5c0d38b97164a030455c8b0b16420b0c58c4bb981a22c6c22883c3095e2c5c0d384a11f4e154c04e82fb0f392e5e17e8e451f7503160688b1b08a20f0c2578b17034e12847d3855300b203540628b331c7623245988b2500260bf4059813505421a345908c9f154103160688b1b162e069c5dc40c1818203144254b438aa617a259dc0c3017e212e58d80d11555207e141826719611c1612e8b20882f0a2420b46af964e30e4594459b817e0db414387050c010f261e48b288b13054455545778a0212721f3c441047208d45988b23051217bc0618373167619b415a425b85f22c9205ecaab164a0dc414380bd07ce2c74300826504ce096c59044178bde0ad21f3c1b902522c941178b2306f205b41b882f9111d0f8e02f8013016637f414082a305322c8458f8b2303ca166c10d80bf0d561b9c1f88d59165a16a420b8b2a87b7114c1e5428d851e2ccc1418b2317ae0a321c2c0d71af10cc61ec8b28856308dc591421d84720f5c59841e385f2078414882190d4e339462a867d000e04ba0a9c2f9162d003e252800e81a30344594833112a903460a980d1046a2c8a068c0d106622cc40098153043a0e1459981690aee212c59285ef05620db40f142b196622c9c222825787c62cb20f1c15304622c744258b25050e))) (q (q (ReplayFast.packedGroup 6 0x4458b82fd02f903c60788b33013e2c7c0088b17035a0a2c012829b0bb206145c286e1155506160788b3301ea2f54594417d81da2cec04f8b1f043203d45948011162e0084012842d086202cc59680d51c022aac7138b1a81db03c4599809f163e004458b81ad0516037c15382a1164a2c8419980ed02f903c604f8b1f00222c5c0d680f516520a2c2ad843f030a03c45918b3b05660bf412c8b2481e3061407a8b29013e2c7c0088b17035a037c14a829916422c9419982fd01e21cfa0c2c0f51652027c58f855b00222c5c0c282fb01ed06160088b17013e2c7c17d82b281ef03d45948011162e037c0108025016a03040598b2d088e110c59786f11655027e07a8b2900222c5c06f8021004a00ac04f80f7016a030459d8b2d16460a5c68b8b0b1a4608b42218b33165e0bd411b8b2b1662155437840f782f2027c0c28011162e03dc1518b2505f2086207bc01102f2027c01580f6830b03d45948011005610fc59982a501ef08b4171849101ed04ce0088b17035a01c414580df0d7e199c0a6884a813f05e404f82a30562004458b81ad00e203d45948053051606145998133119210fc1198aab0dd62c7433881511a0506161868b2d013e0a8c07a8b29004200942b58449030a2cc2186c0f507b62ca2158c0f500222cec2ec8b23046e04ca04fc09f16620c3459d82b0861b2c9404f8b310ad62ccc0a982b381ea2ca421f821981ea2ca40088b1700e206b406f828b094a337a04fcb2502f203d45948011004200942c58133054a027c2168431030b1794059409f802203d40bc858b02660a942ec8b17035a01c459480530516037c04f8c5502a62f5a099cea9030a15fc30d80f681eb03d40998153164904ce0998219163e089c68880f4851f004417d8b1684b30a6414f8b2316422cec55c421980222c5c17d80f483bf2c946fe8b20829f004458b8021004a053a099c02d02660f120a7cd7101b62c9468b82fd163d04ce07a82f500222c5c01580b1045a0bec58f40f581ea11445978011162e10b40da8445165a030406f828b08962cac03a86bf028e029c00c806b0b1103d60088b17051600b400c83c3078a12842a9814f165a03d455580d1051e035458d806b034e089c0a3879d163d03d607a8b23167600b41e28553078600441458e05026631547ec8b1f0ade2d8a07ac14f165a00b41e283c30042009407a80db0e662c2c254414f80222c5c0ef8b2f19960344062814f1635077e060802d078a154c1e1848d0942004458b828b01be06d42198cdf00e2002458c8b1f01e615920d8c7d7166104ce0088b1701be1284702813281eb004458b80df005a03d414b8299052a2c7c5928b2107860f142508553153e06be3458aa081eb004458b828b01be00b4010802501661ccc5c280b501ae2cb45558b1b0296069c35f8071163203cc07a83f118a62cc20a9c01102a5050e2b283c481db1a4467281e5017f0bf410c4011817e004459982a5163e0a9c59282a1164235ec05f8011166603b458c82a7164a0a845908333035e037c078c0f10d45004605f801116460a6414a8297164a2c8458f81430d4606c42a982f7154106c60a186a3017e00445918297163e0a645928295164206c459482f70e7d06c605f80b11a0d050e0768b19017e00445918299164a0a545908333035e037c078c68f02f900460788b2900222c7c05f80b1005a089c1e240f180222c7c0788aab00a203b458c80bf05462c9414e8b2106662cec0d78071051610fc340866d06da2cec6fb8417195103c60768b19017e004458f82a3164a0a745908333164a034458d8371167637dc1188b1c80232cec0d780bf016203b458c8071051600b40d88b2f0882004455580f11652358c59d8ab916420a7c71c8b2481e32cec2ad8e3315662c72008c1af00aa03b458c8071051619f43778681193e03c4594855b16f2317c008800505ea0eec64984a1028e050a078c0bf016203c4077802d18a62d8a0d8c02d036210d421f8b2d0e0a2ca20d8c055167606bc05f80ed163201c407880ef051600b43408c9f03622c940d780ed163201c405f80b1005a35443d541b1967602c4052829f0a262c8459881e504b22de455581df165106be05f80b1014a03b458c80f101de00b40108025013606c40d281af165e2c6c5928c4d01a22ccc5558b6503bf0f8c2578b310ada0f2a05fc0ed163200b434982b3165202fc0d88d51165d02fe01280210d2602cc2b38b1b1c0215845998385164617c421a80b5061a2c9405f8b1f01da2c6403886bd03bd159e2b08b330ace15c2382c4af18611af61598b290d2600b46b1457181da2c640d2869305662ca40168d63017e2c7c0768b1900e20a2c01280210d2602cc05a830d0e0a2c92159c57116561584599802500421a4c05980b5061a2c9405f8b1f01da2c64078828b005a156c21f8af51636069415986bc8ae30c345928571027a0da22b8c57116521584599843b07ee00940108693016602d41868b25017e2c7c0768b1901e20a2c01683cb0aa620945768b2e8ae3158459980bf163e156c4174561804a008434980b3061a2c9407880ef005a3ea42f385530ae215845948b31105e2cac203847107ae2cb2417c02500421a4c05980b5061a2c9405f8b1f01da2c641458437104a2cbc15981a515ea2c6a159c05500e2317c34082f5193e0aca412c0710362) (ReplayFast.packedGroup 6 0x6fe597817d82c2095a0b7c17d01a22c6c0b781ab165e12bc5dc417d801205040df8b2d02fa2ee20dfc17d1652162c11f80bd163a2ccc379800a82fb00240a2814701a22c6c02c80c5165e06ac0b78b2d088a2c3c1b98ae282df2b8c0b78af90552034458d80c108ae00241ea8b2906e605f40a380c503862cbc2988699086606fc62781451656383457d83790ff906fe0688b1b06e6051c0e1869915f20aa409d81bf0dd6015440c41bf80e61ffc59081b59b4e0de20becb1b0182115c0048141095e2cbc298816108661dcc3b7867a82df03442918b1a80db2c84591806d164a0dc40ae8c6b03720bd459d805100c200241bc86e3045205bc44f88b706662c640c08183037e1a6c34f86d10cda05f4196406d850601cc0ae8c6b03720bd459d806100120c1c184830100da2c5c0b6866706e606d458382290eed06d621682f50ce219d4342869d026a070c250851f0a1e147459741af96460dcc0ae8c6b05ea2cec004807b036a2c941838309060206bc58b41b584522c8c0da806f044208941b9815d18d606e40288061069e0a1c1bc825d116e09940b6830b197506d6110822506e6057417a8b3b00da2c94143825d04ca32c430086bb163a1b44119832d0b222cc2036c37302ba31ac0dc82f516760184004830706120c0458b816d196e19b436a832d02fa01b40d7cb070ce219d4342869d196606b63ef81859c622c620bec37316763a4440f858d195105be185816c829f2c5c0d98848826f0f741f486ae81ef30e459340bd817a03dc59841318a8e090a07bc0f70bf6365207bcb230bf6112409b8131016601ec59080f7159a2c7a098c05900be2d9455540f7826e17ec224814f02620dcc58d80d101ed053e5a18cd282630a1459d8130826f2cec14082a705420a945928b21163e0bdc1b68c990263339435d82af04ce2c7411f80f795560fa41ee8b27165203d61c58e3a817b2cc42fd844901b602f4120856915562ca407683d301e3107459340ed88f2140c23d40bd88922cc42fd8c3e812f0f7c594409381b62c2a008caab012e026c04e8093013e004414d8d22813f00240138017005201f40098b2b166210dc594856916b5024e02e8bc880232c6c5558b23002210b40498b1f013e2c9405e80ed1b521d2c2f440ed85ea2c6c1b88aab002204a404d842d0a3a03b4250864509122c643c4868d0dca19b469d8b21062e07d205ecaab0022052c05e40ed885a14742768b2b086e2ca42bd84ad045a03c42f4409f96362aac0498b1f085a0044094809f0a3a03b42768b2b086e2ca42bd84ad045a351c078c16f1bc220ec40840ed885a147425080110296025c00480e10e5e0da462a8301061219d4583409f955636a43a58d5a8127025c04d809d0dc1004615282a7163e389c592400981ea2ca404f8b19001210f421b88af165d002604f8b1900222c5c14580df004200940048b2f035a024c0768b3302fa115405980f1165a380469880d516362c8c555814b1c5d03c607a8bb881db03d459480f7163e156c0048b2f012603c40d68011162e0a2c010802501da069c0c28b1a812706b407b8b1f00122cbc04f8b1900222c5c14580df09da2cac03a809302622ccc1538b250366344a098c093013e2c640048b2f09da2cac0d680f7163e03d45948011162e0a2c2ad821f07fe2c942d4829f1641024e05881ad00122cbc0088b1701be024c0608b3b165a2c8c0a7829b052a04dc5998b210d0e1be409841ad81ea2ca400884a5162d06165c38aee81ef002459780f7053a2c841528b3300e60a2c14b8b231676004458b805305462c940d986830dfa04c604f8b1901ea2ca42768745165503de07b8131155603d410e8b28826303d459483d901ef002459780f1013e2c6407a8b2900222c5c1458021004a2cb45c38447163602cc0d380d51556052c2768b2b00ea347401c80370bca2bf459340f18042009405a80c10166111c596400981ea2ca40048b1f01e22cec5918237046a15e2078c09f163203c407b82f50056002458f82a3045a369c59080730aa6004458b81b501ea2ca425380530516037c01081310d060f6c37a8b2d0e7a2cac0a687f3163503de0048b1f01e20a8c0088b17036a03d459484a70516037c07b8cdf02a701cc5b98b2081ef03d45948b3b0bb203dc5918185166503c60048b1f01ea2ca40108025164a054c07880b501822cec5968b2316160a5c59980f7030b1554099c237166103c659280f51652037c0088b1702a61ecc65e8009163e06d425380530516337c5b88b21053a05f2004c28f01e22c8c07a8b2902662ccc2ad818500222c5c0da84a70516037c07b800919bd061607a8b2900222c5c06f829505322c8459282fd035e1eca099c0f11646004458b81b501ea2ca4253828b01be0a6c2ec817d19be04cc17a82fd16362b5c592417d805601cc66b413381e22c8c14d85d900222c5c0da80f51652129c14580df030903c60088b17036a03d459484a70516037c59d80f11556034458d8133166605f40c2c14d026105f6015807315a904ce59d8011162e06d407a8b29094e0a2c2ad80ec81e32cec0088b17051606d437040ed9b4a35cc1dd409f82fa2c9401280f1164603b401081850166027c58f801101ea2ca458b8133086221347008aab16363444392413382fa2c940768d1101e22c8c59d813282fb03c4591809f163e)) (q (ReplayFast.packedGroup 6 0x2cac599805f001e04cc6fe8b210b52053c598809f07f6102423c8d4f0bfe05f459781ab0a522c6a0bec4af0a4e30220b7c12916562ccc0688b29088a017c00781331bfa2c842d48097163e027c029828519a61a8c35586f90dce176c2f6847908120ff2007c129165601d40688b29088a027c02f8053012e2c7c1428b3b02de2ae400781de82df002c5558553026d003e04f8053012e2c7c142800b15562cec028800918c2317c00282f505fa324c0078b16829f04a45958075166603445948445013e014c04b8b1f050a002c5558b3b00a2155c1f18b250266368462f83550d6e105a099cb25088a06cc0db81a9162e2cbc58d84af070d04a60058aab1a0a0fa4593409f81a22ca40948b2d013e05bc599843b0e4504a60998b2f00a6025c58f82851676002c5558129029e2c940688b2900be10d42178b33165601f4626416f81a22ca402f809f166610ec5958cc10952313a04fc133165e014c04b8b1f050a2cec0058aab0252053c59280d11652017c04f8c4c8267014c04b8b1f050a2cec0058aab0252053c59280d11652017c219844108722cb45998b2b054e3302095c00b07ca2aaa094c0d11652002c5558009025604a40a0412b81a22ca40058aab00120c2c0a28129895e2cbc2198441165a2ccc1f980bc81e30bd40048147025630d204bc00b1556025c5968331012e2cb407880b100162aac09487d716bd04a604b816f1659025e078829d16420a9459980531676002c5558129166217bc04b8b1d1b1216a45958d0507d62c9a04bc1291662079c0058aab01e202a402e800907d62c9c02780310716025a094c0f1053a2c841518b25054a2ccc02980d1165215bc3a98b2b0b5208cc5908b3b163a0db435640f182520304596805d088a02cc0148013166215bc6c14053818a2c8c09480531662002c5558603088a03b41f480f082532ca4068c00b15e1031659680c18016332a049cc43163501be02f80b300520f1202ac13300a7002c675400f828e04fa005c0531662004c0688b1b00b2003c591805501822cb40498b3300161ccc14c8b250cba06fa005c00f164608d458f80531662004c02c80d301a22c6c004800b1a362e145908299164a0bdc1b78caf00af2c645cc818080172ca40078b2304762c7411a8b1f00a62cc4009805900aa030459680931666155c5bf86ab0dea0024221844716562cbc708873d09422c5c005814080ab003c5918235163e014c598805900aa1ce41498b2d1666128c0f1405580a62cc4009800f1646016402a8b330126128c0f18b2c80ab014c5988013001e2c8c02b8b85085a08d458f805504762c740688b1b0aae2dfc672806f0cfa06ac597844708a22f7a037cb31163e155c2e6807500de2cac225858280af003c5918235163e014c59880d116360a0414d8299052a2ccc5928b210aae06a455c8435088206fc596400f80a62cc400980d11636016459d817d165a0354007844501660a0402b8b33025208c465a8b1f028e01542ab83730432031420b8b2f0d7619b42208ce51b461a02094c0531662015c59985ef002601640be8b2d01aa003c22280b305022cec15480d116362c740948b1f0f6e0a8c1138379164209dc1b9821900e6099c6c48799192a175c4a6412980a62cc42f782811676034458d855703c2086c62e8ce504ce1aec5908747053e2c9202bc0531662004c02c817d165a0354007844501660aa4152824501a22c6c0298b31002601640be8b2d01aa003c22280b3054e2c940d48371054a2c7c1508b2103ca002465a814705ee330c0c28424801f05f459680d51676014c598801301a22c6c02c8b2900ae003c599844901660a9415082a7163e2c84592807303ca0dc40d48b9b086e10f45958b2f09da330c58c400f801e2ca40be8b2d00a62cc40688b1b0bde0a241e88d2d028e095c59781ab043a3b8410f400f82fa2cb4594805700a62cc428f800f028e34b41e8405781aa014c598801300b215642aa8b1f16660a94674400f9652003c58b817d165a03540298b3100260164094805700e601d40378b211656110c05987b70542160a094c43d04ae2cba02bc0d1163604a45928371050e015c06a8b3b00a62cc45a486b7043a105c2f68ee3166504a602b80d51676014c598801301a22c6c02c8ab71aca2ccc2f78289087e087435c86b70df21bac0d581a5165e2c6422384ed1bfa2cac3a28b20801f2cec15480d116360dcc12c8379025208c40078b1c82532c9417c80d11636069c094805316622c7c18785590f8e38e41da8b9684b305f459682a900a60964559824484b3016406a8ab700a62cc400980d116360a8c3e580b3165e11241f38b32843b2cec06883b683c70f5c594417d80a605be1f68b3080a7034458d816f162e014c0d3817d165a03041208239047e2c8c58f8b1d029a2be41b982fb1c961a9c6728c9f18aa1a7435d812f043e0ad4003845b0d0105f6571858b017a2ccc0b78b1701a22c6c06a814d04ae2cbc220823f163a069c029805916762be411c8b1f05f6392c0f18ce5164a2adc33e416f8b1605bc59680bd166603540be8b2f043208fc58e80d1163601640b08521043a11141208b23043e1a7c336881f164219746fe8b24843b05bc5968b29043a010c1e78b26843f2cec57b421d8b1602f4599823f163a03540358239001505f6068817d163508660688b1b0356) (ReplayFast.packedGroup 6 0x34616d8eac818b188c5a040c18b9609fa05fc5010a6502f622f8b76816b00b400e811c813f25cc4b5846112ad000e0018b6116aa099c5ae409d924a03ec4e6409b81362dd40ac8ace813705240a88abe8133185c30f8312812f189c19c409382c21fb2042c5a3072101d62408fe880e70d342df841280e30d342df827080db16d478040578b9e163c2f9405583f63a82029c5c90a9d014612882d906ae0cfc19a40398a12125a019c33f13110046107811b05e1003e0678088801b187430a8310801717241038bac801305540b1815a800f10cc0db86ea800b1e0c1aa8357113d000e0018bf104d62f2a001c26d04d22f1a000c053162e004412d8007163e014c58b800b1556001458d814b0002003c05a8009000608bc58e8037051a018c590867103de1a1400682c901c23102001c00b155600140008003001d00460058aab000a0004007801100072c8c06e828900062ccc59483df017900460038b1f0002014c58b800f00222c841468954802300445928007163e014c58b800b1556001458d814b001e02d400481ef001a2c646198ce68023003c06d8b2d000e2c7c0298b1700162aac0028b1b0296000404e8099016a30cc031867105222f62006c18118ca13fc0424007800a002402b8053162e0bec000800f01461ce4596800b1556001458d814b016a339c01c8037164e2c742a382c2800b0154007400380020a1c592828316420a245998285163e02640298b17001e02d405380a100162aac004857b183a0c041848f4302a212845838bef0ce1000600780550002002c008800f01ba00145958b1b000e2ca40298b17155600cc58f80030ce21a143508c4f0ea612842a98b8f0e5d00160298b17001610ec21c800480072c6c0198b1f00a62c5c0058aab0296004400780dd001a00040038b29016a018c0398003164e30e4205855309423f6462a872e8067002c5558033163a08cc5b1403380a62c5c0058aab02960044591800d001e02d40528d030cee19b40198b211a66300c59240338cee19b40088b23001a00040038b29001e02d46098c1d0ade2ccc59885ef082e1d1c1b58f571649004604b800e801b000417a800d163e026c0298b17001e02d40058aab1c0a1aa2006c2f5000e2ca404d8053162e003c05a800b1556003458e80c1165a380406d8b1b0296340c0948cb700da19c4070866d0d0a04d42508cf7166200443e88b328023003c0608b2d01b62c8c7008b1b000e2ca42f784410e8e2cbc33c8b24801b003c0058aab045e003458d83ef1c0100360058aab035e01b2003c053162e003c0058431087e10f45968e01000b2ccc0088b2e8003014c58b800b1556054403a800700022c7c0a9800f016a002c5558051192600cc01c803701262c9a000c00b1556014c58b815100a62c5c00780b500162aac0288a93001a2c8c04f836b000219c433a8677017e1a743368b1b055e0ad40d387df0b7a1bac1a680710819000600780b500162aac03180750002001205fc68500a62c5c0078009039235545be409f800e3e5c0074075801e014c58b81a7163601560608e00800b00345918053162e003c05a80a700162aac028867d1926386467280050942086c1dc8553079100360298b17001e02d40058aab01ae2c6c0d386e0800f003c05a800b155601440298b17164a06cc003867d19ca32f437586990ce201540538073164e01d458f82fd18be02fc0788553001a0f6454f8b290942351203ac05500a62c5c59281b300162aac028800f016a001c375867100e62c9c03a8033006e024e58e81e7001e028c050800b15560024018838b04662f34594407580a62c5c59281b300162aac028800f016a001c62b407380162aac01c8092800f01545928053162e003c051800b1556002403980750002001c5908b2b013e2c740f48ac5164e024c338868502a2364a049c00f016a002c555800907ca018c7008092813f2c940058aab00a62c5c0a8800b1556001c0298b170366003c05a82f9025101560298b17164a06cc00780b50146002c555800905ea027c58f80d100e601d40038b21165607bc07b8b27158a2c7402a8e011636052c0944055801e002c22b805501ba002c555800f014e2bd40624129825e328c68140f7801e002c55580f71646036c1f28b2c81ef03440388b19000e0bd40298b17001e002c55580090256380458d83711c6233ea078c053162e06cc007800b155600245968e0101b62c6c5918cad06e206b2068c053162e06cc0058aab05ea01543338b22818b2ca41f881b0813f014c10b830e80a7003c029809781b60312029cb2300a62c7c142800b1556003c05a83ef165a380404b8b1b026e1a740af85531fb1025e04b80d1165212bc5978b2300162aac00780d91636057c0d58521043d014e04f8b2900162aac5918053179a002409f8307164a08cc58e800b1556058c2cd409f8012014c09f8305012e191400780a709560e5c0a1409780120504029c00f001603047008176801f031404f80d11652017c0298097163e0a140058aab1676111400780bd002602cc1508b2101e22ae42a983eb01ed03c600780d11652017c22280bd002602cc1538132801f0344594844500be002c5558053012e2c7c59d800f026637f4590816f0aa630e4593803902521bec3398ce500c603c464c412981a22ca4222816f0aa60f141c18f0b0252))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c3d7876318b605d47018bbb1ded0d9e267829f815a017c02e805b101a31e43fd829f0c7618fc1b388030f8a0ee44208b9f05ee2e5214fcdb3101908c62da85cf0be507ce19f834111e105b614f83b682b337c40b641458a12127a077c5bb1531029e54584db14d5000e0ac80a7045205640538003028a03bc7778564800708d40ac80a70716010c11c823100b20f040018d43094d029e021838b1ea60f1425984ab0162029c035813b03e608b20acc38b047208c402c849b07863e9c1e28753015602c4116830b02b10f0e21b849b046a010c1c58239046201642528003015602c4053822318320e147c08ab502e20da472d4003871612942be83c30902194c2538115020a07cc018807b00ee004c13b80030f261e9c18e8794886f010c1c58239046201ac05080a718b20f141e18575044610dc253c4a51b9619646f444a58762128e2e38de88937010c24d806b008608841c5822916b60b8c7a983c51f4e2c447f188551b09126e1c58b11008601640508f8b191e0c4a1b9ca2b1b7d030e061837319f111ee32284bb1bba187c23d44919832127223dcf3d1add11be1c2849a88cf188422dc491091e00c2225ce470f0e153a221c44306860d2c487444393220d1c47c444186820cf4482443f89ce133c46b43cb88760f2c45d832913390f2e19383ca887b11cc304443b91ca292419289cc8873304c12141a79fce2b4c0d38ac087fb0ff4624443780b200fc7fa4435867a23aa219c489097110c64a08935063621d2217c0db08f5109e32c8f54884b140c236860d084e0334212442d89d6049c2748498884b109c71a8420883f16ec39d44199fd2186c6e4441785c634ba209c41309c613744d544139106135443f440d8902372c7f283850716125a067c207058a292c1b880cf04fd102e2da85b7134910062da822e87ff17442da8b7687fb3e9c6ee43f181523e2c1f843fb9d7a23ca1f9cc670f0d0fc63228c9d0fb103fe054836481fb120442340fb87e203fc07e80fb13610fc646788690202222a1f5cf4d1385027604e88e487bf18f42448c9b0a2a0f7a1f4cb5907d2241419588f687d32d641948325122d0f9e236860c87c716947f541b39b1a14540d943e18a2a3ad21efcd9709710f6e4bc879e87af106460641b3891206cc41843d18c3212ea1e7c4db135d0eee36b83ba87970cac44443c9897a12e41c9844b18b10eee1a98628876f186430f8e7c876b13844bf439181de05120c0c18109e90e1e1ab8c76870b04140898030870716f479c437581b234da0f7c63103dd09562d3825486e3170475c43398806367a19ac4f913a905fe015817e8667172c63743318a0e3d1a18bc4f908010c463208c3c861b140c237430b89f636e2184c4811fc10c162d28b38819f033c20f43018a02127a17ec2e31f310be62da860e858f16f43d2417f803205fa161c33b1ebd041e0838e7e856b07845d442b38b922e02158c2e11da90abe1c58395093902360258031023a37fc1d3808c854b185c72742a185420f741ea83cf16090a8615083e907c22c22150cbff07de2c0a07bc6150c3a03da14ec1151b950a562e48d8685270ea473c429185923f12147c4fd1b6d0a36288835719b5078e2e981e2845f08bc4df84c9136e31e414689ca851314e45da82890afd0a3611784e1137d0a261528280845f0a244e5822f18f226da117c2891396167c2508289139608bc6e389c90bc227146f785d30b1e0ee42d28c0a851714146f18dc485130a2426789b6851314541174285824e13d20bbc10f02ed0a0e2828c6c850311542f342738a723722138c36d0e59099e2e38c20845f08bc44382670a0213744d6426784e2272c1178267135a31e444384c7136d09c611784e7110d09b62828ffe845f13e411789a304da26dc295852d08ce07444cd82731efa260c190827084e7266c2cf89cb0642260c6e1813b183d09b6138827304da3992139cc7d099e272a117c4f9045e26b4133c2670a5509c612c89ca84cf1e2c6828db8845f09b44cd8dc7139216ec27c86250a5a06e40e389010cae1cec3748c1b04ce0dd4735822f126109b627c8eb084cf0d4c4c541b18362211a132cd4b1d8d096e324804884b3169432a42578a023ac2117c00b1389087e2e087ba843b0ea4763421b8b920b046674219980211e429542179cc6085c4f083271411085e18c831d1491083e1078a8f0baa2a42107c5d10ba62a320f7c5370baa157a0f4c34d0106309413941e58b8a081c7958d2b1701078e39385f283c3133c46341df8c0a18320dfc4830a2a326c6c6838d0367365c25b41b18a5630ec29641af8a723b0a0d6c4bb01ca3b320d5c24303530a8c11641858a1a1e3a0b6c03d02d90036006858082fb09446d8416f9b5e0b8c24484bf1bb213fc3a9818109ed05860b088ed067623aa0b0c345067e242a0afc34d0682251a0adc05f1f350566015802f1b82006a0a9c0cb011d053e0b4830e82970944036414981d63a3a0a1c1cd191104de112835f1ef104d628c8531088a12f2099c501022a126430f8485090e080c178412f8b5e1b7419a412b8b8a1eea094cd8f0422014a07bc397078d01063208229190e3de409d861f0c3a12e425d8f9708a20efc0598f710532019c020824281e3276c5bd40c98902121406440e18b8a0b1c30640dd9f1e0bc206bcddb1af90106025804102e5) (q (ReplayFast.packedGroup 6 0xa64177457d8e1a15f43c044a38416128a24dc64909363c722bfc12100010f5e1eb83808afb0aec1b4457b81623c322bcc9d9064e25f204bc5b9012d060627c81808ae30d341a488f4807b00f40d1456d874a4032205c40b045d15ae29c8bb507163b7a246c48d03b50dd62e3837487070e9c1c1456987524032294c0130b1614a424b8485090f121c2a5456785a23d9a2b0c25102fa209c2d8455f858233522aec38b0839152e10681ff0061149e04985268a5b17247eb45298a9a154430d8c68870714e41d78382814f1384053432b9d2e0caa293c3851569148e15e809a865721fc19589928457190c2ef822b0b01076e3228f5a827317747e88385006204e40ed43e58b16177400985490c3614f41f245218026162c2a8854b075e0dda28bcb570c15144e1d487a11fd10dd6009858b0aa20e9409841db82e605c403481da81c33f6c07083751cd111a623485b287fb14ec1fe446988e211a404d450f9b06108a276c8b706522662275c4b30b8611b4680842489d30c9c76844b7864e26d20b0c161096e0d041a6894289cb18ac3a4444d8f1e113425f44c783a202fa25fc48309f60a121c1c09307050a6608d82988757141c2428093070a0eac24f44b7868e0582259c5c31d6512667ef8498895f0fdc1854177838e05da256c5150fc507a62df81e88533042c018400d8c860a6414d800c862f145c27783170fde1014753448b868e2f9a1dbc48b076d12ae0e984a985920e021f3c5c307cd06c624085010362373a253c515086500860108cd4894b05e427f8830866f0d5c60d86d718ee143419b81790f1d12761608d211d25126e1908f728517072c17f828b04d9077606c81dc89230b2415d809a891f0294650447b821e14240e381a30a66343c0a2446f84520c441c14467848e09140218d6a88b704647d640c98c360322066c0cd011d00260048490883b002423d440d8012119a1f8c00908b50f96004846e879b0024206438580120e121e2c00907e10dd600483748517002414541df8012077a046c00901190f0e0048d1e8267002409940dd80120372094c009025102160048084829300240a443b7801238f2020c00900810e8e0048cbe873700243ec438380123dc21bbc0091b1d0d9e004877e857f002464142a580123662150c0091f6108560048214853f00247c7420380123e2a0eec009057d04c60048dc081db00246fe40b380122142057c009189902b6004820281470024617409b801202ca018c0090061024e0048c18810f123c753405f8b96021c13e405d8d120e02022c0910f9a011424e405b89f60e6a02cc0091859008e1d18c8a804319a46e2400984b2002200ac5370ab9002605680150046072c0108509001204c407680af094a03f420e8532804717f427080088043008407680af015a0b2c217801500be01641508e0f1856008a010c0090262008426d87668043005405681cb0a0a03b4165865b1c1e02bc051838300b9002600a8131015a016c02c87790042026c08c80930011026e09883770ef1008601080ad02621de400a805b00b21394049c1cb012501761b3805f00b22b841e183cd07ca2b7a010c13100be017402d8021054a0eda010c1310ef2005405680211052002428281cb0cb6383c1b383a104ce205a004c1310ef203b405682cb015e017c02d8059085e0a840048e0f0b0e008a010c01501da02b41658131015e31d408c842f0135005614f820b02620a7c0ee805f00b6008400a82f305da047c30c8bc486ef016c1e2429f802a0084098811d06ee0774098805f00ba016c14f875b109e0a96152864509750a7e00a802102620474194813101da02b402e805b09362c5414f87a8878b016400443778f7e04c43bc80ed015a017402d8b1506ee0c3c37f41dd83ba04c425241dd826207721c1c26708f10a7e1bb830e826303b414f823d00be016c1c1813105da334430f861909760f1214fc13100ba01647154131870602b402d8059026220b2076c0ed1e0504c614f84e481db04c405780a30b4611e40768ca68787017c02d80591c522e9c1e18baa894b139c267876a813717f402d80590ef2026c231845d10b21e1440b449b86460c743ad43d18c3e0f42098c05f00ba016415081310e3d10de0e28380853f0a7c6f043d78cd20df21e2cec110350f0e1f28aca876f3bd43df4383815a016c02c81d102e90d8630f8ab4863f13ec6ef42fb8b9e0e0a060c08701810a7e08a83d6815b3d8c05641dd8ef2134441a40ad84b202b40ee829f06420cac3af429f8fba0c7c3bc41dd83ba0a7c02d805902e6045417d85151c050bee12c80ad05f620d4261882885f70c8426787ce83bb0a7c02d805905f632ac12c80ad0146016c02c81dd01261de4190875e85f7017402d82a5107a0b6c3f883b70ee10a7e12c87e8815b02b4051805d00b20a7c1b082fb0492081c16843618b4a0d843d78f631d390d86105836086cf016c02c879b1592053456e43619afa1f141b0830510190d86191876319a2136c3fb42fb80ba0164123429f853e02b402f805b00b20d9c40185911ec61f143f0836106ae0bec5d18ac7173e198c2fd83d917410bee14f836710063d8c3e287e106ae02b41b0859100ba0bec2d18bdc86cf0d9c02f805d0b3a2ed21dbc0a300b6016462d81db02e90d9e30c829f0c92017c02d805906ce1fec32287c51d3a) (ReplayFast.packedGroup 6 0xbcc08880dd0a5a09e404580a51cf9017611d805c812b2ba456c81c315e5018e19786cf0da61a8433a8e3700c635dc04a8b45166a39445a341c399862bfa0d3c32f0da619d471b8d7707b102e60d3832f0d9e1a1426285310172070a0d5c1ab06f514fe026804f05e514c65568ab11aaa2aba1eccb4f07b22d32262cac315b6355456944a7894e138c26488d8894f237c2688a7e8947187429f8540816302c41b4444f88be0e8405d43e192de03747c2438d8a8e161c17642fb8c8a04ec25341bf86ee080c3fc41a19b9e03f46c68c9b0a2a06fc68285308303120c2c0838d09e904ce316862f147104a61f08129089e06043ed85670266136c4f8418b86da17d20c0c1290316159c31183e105e2060406e81a1127e1c3c394818b0c1604a432682270946136c4eb893b05f627ba251c4db13e50606178844f0be60602178c2f107c3182c353418b8c92113c0c0804907c217ca0c0c5790c1604a42b3864d0c46185c0c081a10946062c38787290bb21314334418b8ace15e4305818b089d06062bc86170c16113c2b3821101ba2edc17982ed0036319c088861f05420602334c4cf13d5185e17885788c17159c3ac8567089e182c30b85798252133c2bc460b98e6182a262c4c5044e19c22ecc9d7098a27622e5c3891c5a3724082811306ed128e2dc893f0f2a0212227c1290c921a7478e429d873e1f920d0c669094504a6190812910121a8c34f85670266136c51841298642113c35185670d560a7409485cb09b606822e5c567089e1aac351829d07c23c6a178c58d0acd068611385d90dba19ea094c5670d561a8c06ec1a104220374088810302520e9434140dd8422172c17880dd0c3a3c8a06ec21103420bc406e861d1ce10a76283829c85670b1415985a315d51aae22785670d3e1a8c2c685f28d53081c02945f389f214542f946a38d461a9e32484db12f5109639484248d471a7c22780fd0ace31cc0df469f864219247b9869d8ace1384324875901e11a662e487ba8d271724710444f8642113a348c4db099e26a2346c4cf142119b62678a62896713842678a7a889f1a343488a2a884b174407743ab8b8e0e241d48fe91e3e0eaa0c5c20b010a19b400b802903160ec21e1c5c10b46109425983e7089e0f0a348c7590acd0216042820b0c3a3ef2347c3a9063d1a3618e84cf1329199e1c880ad0261182e28281c7021e3c3a2c0c4831f461e3a2b3c5671132182c2b3c56709ce16042edc4db112516062b384e70b02199c2708617112d16062b384e71ef5159e19085810642199c191868d10de159c2dc85da8d1b0c842c083210d1a0c8c4bb8765093603f418488050c32056c2f7401184220684008468d86460c8427088b48d17133c45f4687899e219a139c1fb04e51a0e14f82ec8cfb0efc76645ff88ba26922b8c00b040e17242b8401180220ebc1d387d50bfd19ee4a48a33145e052c505467988c608c233bc5c7175919ce2db8a268ce327ec4fc82fb127919b62d18a4a8cd30d1c1a288e88ccf116c4bb457184f209fc6098d2080231f5409480530c3a0042067c5a3019d0a5e29c83fc801b0a5c0064131872204c22b6c33f0ae109562e2825482ff00b40bf43918a7615b2181c30307210cc62428330874719141d146638b6a1c6a02bc5b500ad197624188208bc7178c40a46538ca63e32208c5bf082104a60d08128802b18dc00a45698b3215a2329c4db09c2256a310cdd3009a35b22fdc5390ea9160626d84e7116115ee2cc8f2e88b7046422d8f4e8acf21941a6886e8947241c1a689388937139c2c044678b32128a226c4e7099e2352113c00b044d09f613f827d056f0adc1314407897e101c093844c844f19242cc853904163cfc7958de90b8e1f4c2338cd1191a30dc179861f1fa60e2c5da822709360a241b4870d06fa394c52f449b8b322ed41138e831bd21964795849b051217ec29544678b32082c3e98f2b0a723cfc2b38dd3191a168461b80e9009a15ec0ad8467074e3a0c14482271ada17ec3f788068acf16641058de90b8e3cac29c8f3f186e0bcc02684670c42089c7e9838b1d0636542b346218b32082c29c8f3f0faa0e9c1d7857b004e194a2bdc29f0af600c2249c6211a16124c7e946538faa0e9c1d780b70061160626788b28a8315042c040a78c92029a31fc4db09ce2332314c64911a22ad415a4617890206fc423460f853202b4179460b86420c8c45c46058ba21ca43a68be50be9176e311873b0dae0c8419185da8c030a7c3004059890a0162301c2070582092a298c1930a61180615f802b00b109d613a8dec8bff0a7c02c42098412382a2ebc5d711ce0cfc47a45138b8e144a26bc9c109ae26ba2fec8ff06960d0c48845fb8892179a2f1c5e3063a3a2a2f1c9dd064e2602151c2cb049609242f182a306f517ce244883109de365c75184bc8be3364409382ee8bd317a419f833d124d17a649b834912e9176e2ed888e842b08542f445ef8c3e0b7c76645e985da0bcc08b829e8bcb0c9c4ec45d98bb225222edc8b910de014444f45d99416014451845d7869a0d0449441b18a2a06c2067c5c5019d16be1ab812e8b3714342574591897e37822bdc22303f2309c2bd825e8ad314e42b4458d84163dda2c4cc8d0b0f0e9c16e82988b07160c18e8efe8b072614194889a82b31424639810f038a068c0ac819c8b03))) (q (q (ReplayFast.packedGroup 6 0x367421c405d80ba082c2d18ca480bb001401a83630412017409483050416119c05c820f1e420bb42f08601154a0b4c42b87f503ee1e9a02ec00500ba1d6401a816106c60824048830504160bcc17686190c3a0b7409483e104c23c8403285e1041e2a945b48bf717a21cec1358c1b1c1225b2032c57b0b322eb47e9838b0cb23a0c77e8289089214aa02ec30504160bb430e8fbd05da0b7400282f30222040c032803506c60294790805d04c2028c23a809118222f3c5b38bf504d6194a058c0b112c1029601a812880cb1d64002405989f23aba00fc8e3115a23946f38874800b001401f806500b2007c0028117007e035405f4059841605aa002c03506c6016405081d5000901666e98059023e0c1410582ed0c42187c30c857b1a8602940d682b4816329dc0fb8a1480b3007c02c836105dd016600f8501021601642c4849680b3187c02c401f806a076405880a101fe00fc002c01f007601dc03c8157000a2d2c3ab40b181620c1440840b19ba6082c05882ec81972e840a68bc08163187430f8587065d02961e38fa7188900de01f8d3901a6029401b40ad9512144454140a3867213f41a880308113132c415819b1089021631881e280c73c44278405d92e62a4450f8a090ed229e201fccb500d600fc17940379cfa09da01ac035006e35f402e8c7e806f00d401b85a1191a082c6e980a30c321874344808502ce12ec0318d750a990216344803f07dd02060cb8380806b1f4c01a808104221724179865b03320f5a040c12d006a08540178037014602140e280810112082c0d54089806e00d409681c5027e072415d8c8d0136186462284510bdd02161c0812d006a085400e802d006e028c0428667011204347bb82751731022601b808105760732042cdd3025a00d410a8037021a0aec164823d191a02e430c85ef1d460a92040c02d0c8219f202dc33f1a9a3e9201ac7d3041600dc01a85a105da186430f82f30702070c0b280ad097500d601a82bb07b100d61798035006e0df46c58c9a806b1f4c01a805b0112020405880f5070203443a980cb1ad2021439a40cb88e2032c21140d783e6057c48640d1806a016c04480b101ea3b1a040c08102590226165805b8112016c06b40ad815a012c17581fd076e158c2ba8248815b092c2b78242811302c401a80890b42034417982ef19b20b7c0318423072602b2068c0350162168402d82c11da6082c3a982ed0172018c28740b18b4200d464680370c3e186416f8ecd0412180410580b880b7119c01ac7d3060a034415d82c902b600d402d820b0b4200dc17982ed0c3e186416e80b102220afc1de809a816335b400e8fa7012b350c25c405b8416056c01a8753097e0bca01ac15b01a20aec0e6811b02b6034416082c9011e0aec2d0805b006e08f411b82ed014618640fa803705da186416f8ecd05e612d41408127028e02c41b582e707b211d40d4820f029202540d3803516dd06a632980a71e3a06a47d78f9105ee379a08dc15b01a20aec08d81cd84160bb412382dd0459046e01b82c90576168411e82f305da0e3408d861d053e0ae41ce415b8b4200dc0ad83bf039a082c1798fd30af50736251875505be0b74307415b80b6166410580370c820bb430f8289096905266088a5d08ba2a2a068c0d101af082c0e140d19ba6082c01b864105da092c121861f0ade0e04058c1650975016e165805a80c714fc0ad405b806e0e041bd805b039a02c46be8c7f01ae0b6c068813b06be018c0a480ab045208cc7c340b187020dec1b480b1054e331c4ef40639a9e3e2425e405b86f60e040eb80a1006e018c6be8c7f01ae0b6c3228d8b0292311c183805b1fe50526322831503ce10740a48233072e15947d0406386f60e040318368827f05947e4813e8837111c23c440581063e7a1eac38b18b10ede39b83b700610f4e55e8b8b07a62e32113cabb157d03d62e1865b0836183407a8608822f34341134037822e0f5401b82f304760e040e28d0c822f0f5401b810d022e1a241f7c4a900d50f666be836887ab0c1401b83d5051609721eac10d1a310a1614288dd08be2302070c0e11b690ae6202809a806f00dc10582ed05e60ae46be812d0b0e082c176861d0c3e00dc197c4970cb2153a15cc03705720c0e28087ea857300dc10885c905da0b7430c861f0eb20ae4181827902da39f4031837886070bb4179811b0c3a3724803428588ba118c461425d91a2129a122c5070851089e34482f281c3149407041c385da0b740d541a983522ba41ea8ae483530f741f78be08117298454184c314ed01362e4808a806f00dc324804d0569047e016801d023d05ae6b682f280c702940eb404d806e013403181c305da35f417982dd02d6089c12e83790352091212ec1c31afa192415d86db14bd070e324823b0f02297a031c04d00c60bcc0b58d7480c708fc026c0370c92018c02640b98b8e0e945c8404d841635f46b34037806e082c17682f30c3a02e46b6804d0a9902e610582f305da0b7416f861d0c3e00dc088854d0ea20a8432c8284811311142174037860a0ad41058d7d05da0b7417983050b3200dc1c0816b035500de10482ed05ba0aec1648241046e0b0412e8089006e018e0e88a5e806f0dac1738147065e1b4c33a86d10d360bb452f851f0e1a17c418180b900c635dc01b8b3f16a22d4c69e8b368117) (ReplayFast.packedGroup 6 0xcf443140d38f9a3fc418f40c78ba603ba05fd00f073100de0668e4d0a2e023a00dc01b001600da05cc4db0d19014e05b84830f160ac41c14037833200dc00d80439e5616640f382291dce091c06980b88037014c00d8295006e0014021806f003600dc02180c701fa02fa099c3271e91031e32481990036010c01b8005020e05ac037405d802a08ba021c01b00a631cc01b800508f606fa00dc037000a0204063801b00a600dc0cc800502b6018c0e3813b039e017409a854f08f2109a00dc005006e014c0cc806302b602040e3801b027633740b880431fa600a42ae40c784b6014a02bc4e909d9014e01b805700a602fe00284e709c23fbc4414053800a00dc02b819900a6036c037c4cf09ce126c193888080af014c01b819900ae001408481be80af00dc0d280050332014c06d864d00ae04cc48084430bfa02fc22f85d50a6e3ba42cd866280af04cc03786230e621cec3378c1b00ae0c9c11789b9018e0db441141a580a600dc0cc8005021206940dfca37064e05720d2c4df00a50676267883283373eac42340db8a0235740f14057899e28ec51c8a2101b62ec2029c005006e056c02b8005006e066402980808267102c19381330ce62912099c5bb0b6a289206dca3b0b762882029c5c9039e014c00d83f31f8e367413e40bf922a240a02bc057006e0014040c4db065501be317862d096e04ca031c6491efd015e02b834f006e0014495806300de192c4a986230e9101be26d80be80c700dc002819902b6073c7de4057806e00140cc864902b63dfc322813b00ba3de404c8f25044a12ec28c806e806f015c16080570102192402480db033219344a9819b0a12018c01b419b8c92029c7c88811038a2b4206dc28301b609b2040c057058202020b5c481074e076c0abc3af074e06fa040c195010104262408fe31fca04ec7d38297074e0cba040c0570552001432681570336020446580c7059618fa040c0050336055c02b82a90c9a02047c880c70596029a040c15700ae0664002864d03a2020453082cb15a2040a063c5d1018902060e881cf039a33741f982410a99015e06380570a1204242e4827f02d60c0c46880811b9505ae284810f038a19740ce41098a120664324806319aa00de3ba88d1006e372c1d783a7021206fa031c10f038a3ff40fa405783ae031c0cc800500c6015c46881e709f6077a02bc00500c605ac06381990c46069443881b50b7e094c0f3843f0e1e1ca422f84e7099e113402b88d2834b079c0f14063818e06643c081a5090613ec03141a59fca3a8c2c840c7818e172413c8199034a36b2063c649018e335421b8810818f055c0cc82f5000a1924311819b04a6079c2f081fd1f22204452f8f190ca63ebc05384750cae1cec0a3813b026e0b5c12885d10dbe1c4412f81f71eea2fec5ce85b117e639641ac835b018e19aa0fec2530c461e04465863f0c561744752874883eb142475f40db81b6106a0f9c5d70ada0d2c21a41e78b323c220efc4811b9612640ef41e39b9e0c2424081df816a076c08e41a586be06920ebc5c904f209fc6798d9d048507561258edb008615420b9c13b02e62f6c0218f9c839f04ec14b41cd83a204ec0b841c98c4613920a7c14f06f1018e32e80628387139c34341b589ce1a2a0d4c21b058215c40e281b48333066400281a90392070c0d48f15039306640d4800506460c740e0800503520c7478b41c3876a27dc63984e114b107060ae8c730357138444141a98332069e01082f0834b098c00d8f1e806700cc497419b89b6066a0ccc12903321724749821b00160b0403241998252094c0cc419b83360d2c1a488ee833306540028199079e136c742419992a606543268199034a188c26d831d0e1e279421289f0834b0d2c1a484db11dd06664a9819502520014326822f0c56066426d819b925a0d3447d41998c461c3c302419789c228020cacde10f16060e1d3840682d7139c0b2c16506960d2442e416590d60d3442f41618e1e10920afc34d069624ba0aec4e11e95056e51583270d2104b626d812c82af136c4ae415189f213c20a6ca4f0106258209fc377081904b60968a4d0b7e257a096c5bd0b762542093c5011f7d047e4b2808314a5046e5dd81de8217042c4ab85bb12e50436086891706822832068c5bd01a1045e53283b914e504462e68748800b1f4c002410d868e0cec486410b8b7e16f452e40f5859a03d2081c4db0cd9003e007842081eb2d5c21e40dd81062a52068c3451e7502c647185d111c902462d18eda807f011c40e808e803f32d411d801e806f360412e401f88e61832002c005012214146db80050122007c10a87c9014200d417880d1007e0c1401d85e106c63c8410780370ef5007e182801e806f2e940a88b00803f00bc06885e1000a00d417883630122147c790820f08b6082c2c682ed05a6007c10582ed0c32187c5e882f30b1a060c2e4803704fa2c040ca8197177a2f0c0d2815d0381007e1788f2106c62a9401782610162137400f40d1800a16346e980050232167c15a8c8d0c820244002861f0a0a3da46c68515042a0e4c25a40bf94e229ba048c305000a163404840b985360b42048c00508b62042034c1291e41017603481cf02e9013606d82d0800b001402e8209040a03742e48091100a0b7430c861f056e0132052c5d114f10246804827880cb)) (q (ReplayFast.packedGroup 6 0x295a099c02d018e296a073c95712da163c06340638a0231f413e825b0b8e0ea41538f1f078e1a3c10785e104c2039c7ac806281cf25cc5428a8f143e2a441dc828680c7171c664850d061a3b74215845701ce2ddc2a5837480a724d42de89cc805b07bc036802d0d4a3262016c14b00da093c1ae400782ae00b4003813d0266014c031413d800e06fc0164007800e029e09e813f029d001e0ab802d000e270419488dd04b6075417080a683ab133c53e413d84a6168c09e816f841a07520a7c5a305962ebc1b884490bd62d5c7d48225057a053c7a8415789c200b663e802d000e2a2c0ab816f009f3b1c2ca8f2b009e0756114831104063d142a5416f98fa25ac09e89c314822a1c1a4862714320d4c376413d8b4617041658253175e0dc4224813d07220a4209ec20d0c8a152c101813d1f520c4a0abc02d18fa001c5458c7d1386055c520829514be17042d18ec912d60d2431384831fa2177401183850062295420b85bf02f228641dd873a82af297c011816e827f190c763859504d504e629b878c812318cc32f8bd31d75014e27d8156805b31f4016809100a63c62048c4c9137500b663e813904ba0a1402482b1102208ac02482bb00920ac4313802d01463bb439d874118360b3c0168049012204ec2e085a3041a019c0ea82bd06ca3f3a048c5c10b463b242448645012204fc1bb803103f60b4c5c4838b05d2376415f8f270591028e2e085a31d923a7c05142b18b82168c76484890c8a0b2c1298baf0b66083422482b10a7211ba158c2911f5217ac05182251ed50a1663e800709aa29e2135c2290ad5097663e8a5e83932a142618a788273014c241800718fa008c264825d18e22a1409c816f890617042d185dd1fa2080c6fc8290827317042d18ec90271014e3c5805302d5055e1588d5c800f05bc003815702663b3c0df826b125e265c17785bd039226f2135c157026606fc767864d064e252c17785bd147e188c13b806308be008c51141578bda31f40ab825b04d63c6417084e7110509ae2f6815718fa0ca413585ed04b60a1432983490c46136c7d78a670e621c640a58f90850b17b412d864d05c2236c43983490c4617b413b802305090b8627d8d5c82af05742f68c7d02ae09ae4b485bd12cd055e0ab834914be17b412d864d0c461c3c39484cf0966008c1354157899e258a003c16f18fa270c4b58627069216f41708a41052a0ab4176817702ae0bbc0038a8685df16640218229041a0e8a003c96b13860d242de8a41064a0bd40034157827617b403a83cd02920a5c32c8f8302ae0f942fc42ed92d629fc52085bd098629b41718053150d0b8e313858f04e10b864b583490c4e0dac4b585bd108620fc2f682f504b61c3c39d8a870e521d34388858f04ee174c2fa8a751cd6119422c82ab036e1a04372835d02962a22119c403001d05be270816f0466190c2cc85391dce010c114858505fa114c2a583bf07160e541c985490cb21474277423398fa3b5c23182e10466189c4cf8593138e02141a9898e85c317b44b7423388c617b416f8a4312da083c163416f8bda096c63e823302de16f4270893482df13842c98463138e174c0428631069e11f42868511137605bc271888a84b7166429c8be2846713842f68c7d12de31f4119862708c617b4271825b0b1e09f4170425b84b62382170c20f16ed0b7e23182d08467138416f8c7d046616f426489648467189c2318a5f099208cc54082bb05a10b7e63e825c8047008c20c84871fd10a1e1288bf8800f174c318858f05be189413b8cc90e921cc438784650cde09142fa87fd0ffe0cb414380070d9d0b7e4d58a2d0c4e09c207bc0f71ea6152216ec5d30cfd00b600c802d027a03fc1cd42db85ae0d4c09742d18b1e09da166c3a5075a080a164c923020229da15fca730202248215dcdeb1db10ae64b0810111e109c61a182708563120415883cc855f02d415742b786760cf44cf422787a6089a153c0b506610a461658fb31b55097e00282a51b9e0c2412f811c834b335414882bb03490a9614581e2848b1ca43a68244853f26ec46c832514790a6e4708a43064a271a14ac3eb14810a36489822e851321d449a8325129d097e17180e504bd026609d8b5b01322f6a140c0050516082a116c643027604dc116427f8882263c1a5890c84fb09f449a833f131d09f61a4833d128d08ae09d82290b3a3de441c822b06c909c631885d30e6209c43a442778ba62dda122c5d3048909d65248343139908c61188709002909ae0638a50848b062c735400f8a0e003c12241c189ce070212fc2291d6d08b660f822c84b7191409d81370866050c28d809a8467043c6f0417785c208ca01ec501038e043c01e817681ff0f141b2404184523de407f8040845b050c11684ba849304dc09d8fe502860f0427d8366845b0f0404d409986ca02620e4c5d3200a0db40e44133826608b2121c33d0e1d069624181a483670ce427e81b284770d0419b423384423ab2116ce75132d075e0eb831d0bc9075e4ca832112f905c60b881d6842b136c7b042119b1a1d4c256420b83a2073466e81f500ce0492104c1fd1acd0816191832909a625f20fec0d508f100ce4a28032830313ec0c041f5805a1232011c4850045079e2dc856083bf18cc14641db8b6a2b420ebc85f068221e20d2c2ff0a0a0c5c04d41718696) (ReplayFast.packedGroup 6 0x17402183ca80bb05dc02e404380860004005804f0056003463c879718f216ec02b8e7b03c639b404d40438002002c103804f0056003463c8075041e178402183cb1cda39ec02b812101f60a342c78b830c6216d429b87310e1e1d2413b824519921e3433781b708b211944058c970be9013e015804f001b0004015808b001a1a4c005820702ee042409d85c9091202341fe854e811b319c1f98172801b081c0bb813b0b9200342a78551107208dc112826304f10036006813b059a0e941d680ff1b5d022e00085c918fa1eec408400d843600340bb813704c5019e66e8241047e08e413c8ead02da3de2015c02b00b3000441d8049019d00ae000820700b2019c648802b0036172c0ad402b80b200040338c9118fa00ac4e682750392324463e8a4900162a3c2e482070046066c7c28a91075e0e9c29b804704063f34126820f05b6287a031c24d00d900ae02c806718fa00ac0008c910016022c54189bb1502018c51e408b811636fc07385b509860b8c4d8402b80b200040338c7d0b92002c103819b1eb20234015862713750236000800b040e1724033805903363d4c63e8f59041e17840158627154e0ee44e3402b800231f4005820f00463e1464885c9040e0ebc023802b0a4201bc387874901ea1ca40c5406f856e3a644c7406798fa297c34c800080c716d417140598002081c0058c7d00b2006c0038057053e0f2c3cb858f08be08c4146405998fa008c15a405780ae0a6a003c5c9000d003610385c904361274110822504c5001e103821b19e61272000c007001a0bec000404383ea073c02c402d87722daa000c02d001a00040038043003608340ff815b008f14042938093074e125a021c02d0002008c0ad402d801a001c016828b02ee08b4069820a805b001c00687b5000e003400080b303a2193408181db14c100360068001008600b400384db006e0caa021c001001a01ba00fc6230e1e1d342e98e6b177e0312006c0070002003416580430036168c2e08371003e11cc0994043800e0034165846d06e10036003828b008607cc000800704be003432686230c9618fc096870f0c0a232a021c00103c2001c000800d003607cc0ff820d008e07ec32686230a3e0bd4049895310e218a40da81c3108e195c07c808d03d2020c2a3869701be039459e80c30321003613380068003018c0068001005b16640b78042800300b42d185c11d9200340038c7d00c6012406d84eb000201760e781f500b900b6003800d05f600b202ec0d30276112c7e38067006210741c5854f047e152202cc17701a6171c02c8fc719ba071c22540598b8e019c0188391074a08fc2a7402d800e31f4031800d1dae10ec144829b0b7a163c016879708be00dc7368276806f05ac07e402d88760a6c14484a11dae147c03a8e6d0ba618c42c785bd0e6209dc66480d10e9219bc23284591016203c0db85f505561c1a006c00d027e0034016800718fa39b40318ed700920f0c01b8059098626ea02cced71cda00dc02485c10b460e3c02c896514a624742df83a1010601cc72f83f702f22b9a02cced71cda130c01bc0490b4600dc2e0838f01ee28d44b08a65022e29cc48d8a4f029a18dc2df86570d2e01645a6836f1f261d2202cc91b0372046c02c818c801b001c031805d0c8608a42cc8ee7008614e45da820d03fe114c17e803107220e2c2a4865904523c142f38d95061e003423c814101c605a4299405d80ba31f4031802d136227344cf89c700a63b5c2c98be704890176016806318fa072463e80ef18fa01744b28a3d0b7a0b8a02ec05d18fa39b41b9858f041e034202ecc7d09862582000c79705120fa409080fb000100b600385011b6e001c05e8c7d005a24d44e68063133e26ec4e385930046269c22f8c170e561c5402e402d800e00b405ec643045216642b580c9108d00b6031800718fa3b5c280802d004600f4085862701ea042c31380bd029e04f41718a84829f042c398870112da2a3c52b82ad08be3fdc05d839f0a5104f6313810b017a189c08587310e2e0b8c4b98a5d027a14a41cf83ed0fcd04f67ac8ebb152103d65218a49013628a2016cc7d00c63b5c17a829f08760a2414d86330b1e16f42e9862704e21d246648731036e1c5c38c802d148d034e28083cc80c7001c031828b009f034c165804f0b461704129837101b60a0407a8cb5026711ac29140d384b6084205ec921124a246404dc58f0ba602f2031c00700c60b2c09f85a3175e0dc4235847301363ea411287211ea100060418001019b333406680470495018e003806318fa02cc736825b04fa034c08581c903a21cec60d80ef19e239aa077ca8101cf130c53940d398fa140c107896f1cda3d6404e8973150a27345478a9114f2287c29b825108fe0b5c4008612813b07443988cc90e9219bc286834f0a5e1c8422b8e1a80c731f415a8007013a0694031409d98fa25ba031c00718fa09f412d806301a6027449a89cd1376271c48289a70b260ee422f808304ee2a747858a9a813b0274003406384b631f42e383a900c63c7c10785e10c4e09847ca8aa2813b189c03180d318fa09f412d80e712e62a14492809d151e29741dc8083000202d41e3820f0bc22db2073cc7d1eb2189c280836b05ea195c39886df0e2e1c6433780e7041e33243a4850d036e03bc2c78a1b03ce2a32077c13301de)))) (q (q (ReplayFast.packedGroup 6 0x4c016806b800e009a016c0c10027010400c80130caa21d2009c0410032195400988e5004e0b2c01080050106010420480cd01b600643bd80010b8216cc5d78fd11d9217742398093006201ac7a882a30ae63b1c079818080270084002808300821024066865501b6140400c802d03f6117c040839f01fa15ec009807681031df4445402d80320014020888b05aa008404180db005a00640208027000a222c22f808101f21dec2df8083069a049c04782a9080a1acc3818415073e15dc243857a811f0064020845f0a02001444586270ef6009c2df808f03a63d4411187e5073e0024106857a811f0e04013408181060d3417486c70d921ac434a8081080900b601080050106010400c888b05aa009c1a68077005a03e417486c70d821b243588c1b0d2a10140c882a903723cdc1bc402d800a036c2808dcf0027236406d80130b1e00b2020c649004e00d4020831d0032000404788910042006c103886d0b7e204c43084cf112a326c0d881791cbe224a047c0210c9206cc28982b4808300640208333000221dc43c82d910d6188c021c3570179010600c875d0042217c32480270c46006c43e81fb040e07fc106816510d6020c2df80410e860aa434a838106f606e41a7818d185205e42868042803303540678cc50002139c00c827b0f8100660678cc5004e12ac047806b003202640678cc501aa139c01384ab161a373c0108d3901b6032400080df010605ec218408f89ce033c662802701aa12ac010860304ce000421880c9011e037c04180db1b9e05540b18d431559037e0008ecb134d036e07d857e81ab033c66280d3806a009a068c2cb07cd033e0008005040a1954067800109a227f2044c1fb0111033e18d83230caa001426889ba8193032418d8323000a2412064c00112120ca400288f2804319540008021004d03160628933131a188c000898506ae0b6405e40c5819219240008217018a324426b40c981921db43de801b018a07fc1068046819313844e040c58002160a061c001042d02f60fb822e816f02dc2d280b7017a256c060c64f0c2a0f8a05bca6d000227b418e80b6817b284c534800113da0d5c00289ab05aa189c0fb40b98a6e175405940b7800a26aa059c5b904a20b642d740a9939a0cf450f40a797d6303c2ad8c0481472fb42ac8c06813b048408e80eb092d026e000800512f502661c8854b026102362c7821680ef01dc00080050bc5022e36282e880ef286c0468a8f00ee033c045408d8bda023403b89210682000450280990b6a2a32046c627000a271a03bc07701160004502831b1ba22382045c08b011a0a3c52b408d8812022c04680010b820b2c2d1837108ee0354151408b80022814045808d150e026c4b68a8f0b7a027452b8461006a271c16a862712da248452b8083069a214c3f28741073e0b3c18d88e109922a042408dd5092e03e408981050cb20ba41bb8e80813b026c42980228137023454384d514e5026631a8357041e1d22046c96d151a16e427c8035138e189c0458921069a00045028db7151e083c31a831b013a2382045c96d0002281401a89c70c4e0b545468a1b03ee0c6c1a78e2511c1013e31a804e8113020c2df865703d21a5c040c2a91902064203dc2cb0b460f9c0534077806a271a036c6270485019e2da8f5c80cb242408089f480c300040eb89bb1e6227f202fc2b91269017615d8deb1209015e324805680b3002c10d817b0582081c0d4806480af070478c404f80a20d5c730404190be21ac0f4887c804b04640878024804f0014012c00110f5007e313834b0e61005e2288fa718b23b92009c2af078d0006002801f0026013c0008041015200a40128017004e0262027c013009e000463e815b106e130c415404f816e0002009c01f0002004c05580a9009e190c114805903a20bfc64883f90b323b9c5da83b300ae07347568f790bce337407c82d3069e094c1658ec706e201840fd839f08ae0fd437b86c30db20ba411787ad1f6e1e4a02cc04f0452167c00080ab004a3b9c02b8f791e0a092402480a304c9015e02782290c8616645da826f0001013e000804f05fe015c06d828080af00040278c9105fe074463e80ab015201f42f58591175e0bfc02b8025002e04944ac86b5033a062405c4057804a005c09280ab015217ac03b80790f8220ac10781870f21013e000804f0276191400b80250052009c5ad8c4a809f000463e80b70111007e002801f000231f4083401f803e000405580a9014208a42cc8ee71a123d4200fc035000202ac054807b043631f42f5804f175e015c15282ff037a009400b811d01560284014802700d62d6c00f84790762089a00fce6d0f46048c00987b908ae0164260801f0c7d016642d87a3002609dc429405798fa000405b8810809f000463e80b705690006002800080870fc40a8402ba0062392006c61b0426024a000c0590056000400680430abe013c10380570102006a027c001001a010c2af802b18f2015c02783ca80af172409d81c7052e019c7f5404f80020034021855f005631e402787970b76002c02b858f018e19bc01b8e6d00de1cc2027c02b001a31e4000800b0086157c02b85d3040e030402f828d055209342c785b50bea3a240364043801a0004015804f0086081c00585c900360174040c0750101010e027802b001a31e4000800b0b92) (q (ReplayFast.packedGroup 6 0x29453b402b88ea189c554802b0029018e005821b00c601da039c4db00e5022604480a6812309041bc40898146155c2aa8be0810f02ac28e407389c202da033c1d104ae131c2238208808313e428a8eb08057118c2ff401f81a6008c00f833d0191007e00f88df00e62394033802b118a238c2db80d30046189c38787310e521c0438c80b11e5217dc2c5804107ee103c6de8dcd0b5a0e7c13485351ce621d2020c8e300e6019c46285b701a6008c31380b100820c2c28680e1199101ce2e087bb0081019e3b680419022007e00f8dc711c9007e27c87eb11c6174406e88c500ce21a40698023069616dc3138041003e05e464d808711b2054c31980db030a332200fc06701ba010443a88c510d2034c01186270696238c2db86570d2e007c3808e5f031e233c07c84830aee0e7c22f8072810f238c2e884f901ba2314033886901a6008c1a585b70c4e326c46c8633199214340a884f3010e14ba033c0dd118a022445e850503961a4c0bf887501c6120c04880d3004621d44718089117a189c3bd806705ae07dc1a7849106fd038e06980230692238c2db88cf1e82037c0bc86df02fa019a06ec50b0192308c43a886911c616e406980230c4e371c0588ff901b9038631a80dc8113034c044802281bf189432b40dd8002227206cc9a7120a020c49a409d8b6a1c3a01bc4f90fd500860028006803317147104007800e0c6c19182590031001e06e800701b20ca40a380210b3201da003c0dd0002036419481470042168c5048631004e001c01b85bd0692189c2c585d3013903760a385a5004103660a380210b4a139c00c40d5897a0f5425c40d198e631e401380010351031e2008074818b3e14805896e812b031405a81211f4e120404a40c5818e048204ec7490e1e1f0a009c0c50a02192406880270026151c01a809d0601034600081a6819f142438581b90346051403f829c818f12040d64067819219440338099019218f426488a480cf019c06380050f61019e01a80c918fa223431a80c7019e05c4141826d08ae143445480671b8e22aa063c0c70b8e3884063876d114603241ef84c311490276025809c818f228406380cf115216dc6e381611155031e31380c6819f033c06888a70b1e087c45540d18b3e0322067c0cf0986228a067c0c90b16331445240c9915a0004446831d018f0014011409d813a127a062c419003502ee1ab8660817300041fd409189f20c5a044c0011df101d606289cc80e716fc05d40578b46038200ac057002a01cc4e182070036001c1d58f1880e7005402b80718582086c1038b9280af015c4de800b0029015e02b864d1386162c2a9801500e21724162825516ae0ccc23b40718b1e270202bc033132e015c4e080711eca0262038c74f0cde1d3403880b700ae27044cb8015018e268480588fd0802122a038c0571382265c000897f1c461d3c3378015018e0a4c4d040578b4e00542e28255058a183422481e480670004078401580ae270c2cf8071138208bc02b89c30b4a24bc2dc803318f217844d989bd0b9e00542c783b901221c4c605850d17ce1d4c18580b680e324bc117803300ae270c000897f1b6618ec4de80b90131015e019892f00e2192431180571e32057400080f111fa375403a819901f202244d040718c9201c41d48f1880e3015c00d81fb134224bc11785b9073e18ac324862311fa057c03980710b5216ac78c873b19921c4428684af0b59030631383490b7a1d0a050c005018502660508a19000a0262050c0010b4a028204cc001013102864e7800513120c7432a8a188133262418e89ce811f047c48e4037800210c2011c08f18f2008c77d88828047030404780a111121d7401b802308be21f2047c0c1111603240478075013103260d5888a818303042d28215111503060098412817b16ec22740a181423bec05e8c79111502f627080a19b8e220a01bc0370142167c44240a18eda220431985010bda21f42dd82dd0a1a08642418334806f1d7403a8cc510fa162c2cb85bb110a21e40428357006e21da047c099011e006a04cc4cf1101023e04780fc81271744117408f8a8e004a032c065130d01ae29d854e80a70004503404380020f6a020c8c517d221a201fc207001600041594019828e00642d1803e803300040028987131e0b6400c814700d610c4020808f00ee15a47368042808300140358053139a00044c381470862162c2cc8077012608ba00cc147000a00040358431130e18d406f85bf131e09f41ab8019139a117c020858b0b32021403b4041828e00fe2718040803316fc0a380270b460b2c02483710b8200640208477019200fc04c80d90376037204cc1110c0d01ae0a3806a81270cfc12882d90c7214dc2e7814b0e3a04ba047c04100420c6c1918005139a023c735874f0cde024c33c822e8127008418d8323000a163c4e6408f800a008418d832306ae263a020c02100261954020831b064600144e140418002237c52c80051105008600980010042010404786551405023e0008329000a25fa040cbaf0596183423b844901420772020c4e3004100b6002822e80431954000889d0026138444b40138002006402080130caa2272009c0190042004c020865510d1004e32a8027006a00640208013118a009c068888b05aa0d2c19988ad11ca21d431a835711c63edc67e88228027) (ReplayFast.packedGroup 6 0x10c061845f0282047423a80d900e21f940458083012d005e0d08c790076000c00080d708ea04a42fd8017023a01dc09280c3011a09dc04286270275005e08a801f03b20d8c03480ca800701ac63c8021003e36041d3803b01ca00c462283d108a202443448003028e050c00b80af06f9024601d8c790042007c0188c4507a211440358d8101ca05d46c583a7015100c663c806b0076008400f80e5025211d46c083a701ae120401881af0122027c21680a99e66052204fc45508a2049c04f409189020f24054403198f200ec010801f052e01ac072812908ea36041d38105022600d406b80010d1236740188c5100b2017408580d90a3612f47fd800303f202261268138806331e4072812908ea36041d3848101aa051c0188297028617ec63c80771f4e02442f08381046a0222048c091047203b40fc40e583a233d409a81fd02e9035e63c8c730155027e60383dd1625025663c80aa8077025404f83a9075e035c6398d97000200ec0728377092612c43c740d78002350a04fc095000200ec1d783a701ca350c0b3803103e201ac32d8545048d02566c0806b8002120432c8509092a035c04f832f00d6185429e853900760e1414c8094813f035c07284950cb20004025809f0a9200ec1bb409f840e150c07485090a0e3fc42c580050b46027a06bc4950a0e142432c82970a9e15242c5814d029e3fc40748005013f08f42838c790a0211d4094850901b2035c08585e1024e04e404f8b6f04d22ff2074c001090219042fd80e903d60bac172414f852e125432c8e8c829b125474a414989f633ba0a3c07900fa33ba09cc077027200620a2c2e7018501c603880f280eb01d407d40b981020404056408b8172022a0a0c0c30b76010a09cc127027104fe0108159003d04ee077835501e5027e06d809f16ed04be6a480388233130c08c404f809e01fa063c259015502a627d84ee80eb1f9c069404f80ea013a038c0f1006e017406386570dbe00040778063825e3052011c4fb090610b424b8d4909e9007603880628037006c00e80228147028c054408d80020232059c33f016500de01b86991e31031e00c80c70b7200fc03f404f803203c4027813a827b19dc03b413b800203ba01ec03d004d036631380d91539011e023811e80db022c03680b9863202e209bc0eb05d104ce0708357015904c604b807e81d70b5c16a80b481cf02d418c8110814701bc02b812c8033000400c80e6805b002c03b4019803203ac18c802c800f001c0514097800e025a031c00700c5036600380d880cb001c032401f800e007a054c0070151023e003808e80bf001c02f4077800e01da037c00700dd04be0038f94825b001c13e405d800e0172095c00704fd0436003810c8253001c0a4410b800e042a06bc00701ad049e003820e813f001c04f4125800e3e12091c0071dad0486003896e823f001c776411d800e39ea08dc007150904660038a16822f001c4dd4111800e2832084c0071481041e0038a488207001c4f440ff800e294a07ec007145103ee0038a5481ef001c48f40f5800e23c2079c007133d03c6003898e81df001c4c340eb800e291a073c007140d038e00389e281c3001c4fa40dd800e258206dc00712e5034e003896a81a3001c4a740cf800e2a2a064c007140503160038a0e817f001c4a340b7800e287a05ac00713a502b60038a14814f001c4a04093800e2822045c007122d0206003890c80ff001c49a406d800e241202dc0071211014e0038a78808f001c02b8f848033001c50e801912460d040298a91000e287402d8001140e011c10d800b049a01dc7378fdc80a7015c02d40198102001c02d8019152201b42af8a89018a13fc53b8625143a296c23080ab038a0014117833d0e761b5c029807f07421f92029c007067a067c0bc8ced00a501b60038a1d00b604ac548806d0abe00d406880c5151208bc54180ad0c4e0cf40408a5b08c2033c26680928103402c02d406d800e016c0958a1d12460d040008a07006a08ec11786270e761db47c2405b80da0a2c0038005045e189c4b88a1d067e016c54180ad0c660204000896f008e336a040c04900d9016e000806d000e281c31a8047000a08bc3138971143a0cfc010801f1e5a25bc66d805b0a1a1292036c007016a29dc03684d5151101b60038971124601b452d80b514ee00141178dc71522030438180bc80db001c002822f015628740458dc70a0625bc03680010e9a281c04083868117001c002822f016a0b2453b8923143a0b5c4b8833f151200045038047014e18d41298baf03f6173404540b58eda0652052c0070c6a189c3a4834f0149029e0038a0705aa189c4b88a9112de1d0406082cf0e060ba40fd80bd14b6171c5d680a6814b1c340524093821e007a03ac09300e902ae00380aa8163191c05f40078002001a04bc0011d8902062868eb080e705e404b4047940e0d5c50e402f84b200a60028060804700bc0148046803702d40934007800a19240038dc709c201cc3b68033002717046e385a30101001e00382670eda01ca003c0b1003607fc10681290ec2001c0238012800f0014094801b040e02c4003864d0c46138400a831d032e27fc4f3845f07fd001e00385e903e60c740ac8022816301cc00280b10afa04a2058c00700460c742ed40ab8042007a053c2df00ed029618d801e8147))) (q (q (ReplayFast.packedGroup 5 0x33a010c007003b000c0638021003e0072010c7b5018d005600a80ef03be03c200fc76d000d00760008066802f001c3ac80aa800f005c00280070095005e00b8007006a00da003c017000e00ec05f802905ce00b4095862700620072003c349000e00ec01680b90c4e00c43a082cf000204da003c03b000e0264014802d05ce008401d80070132189c014834903f6171c2318bad007d001e00b801f00020b9c016805d002e00a42f680310082038400380a48083005c0638041023200ee028862705ae00ec06e8001026601ba01dc001005a0144024862700760062024c0510c4e00c419e80290cae1b2c39887190e020b5c08082e9000200642e88ff9014e01ac05e8102803b1cc438c801c805b005c024855f005a0124028c0311cae1c6400b8029003b007400c4049802e0a2c313802d0032012406e800109b20382024c02d0032189c26a80d300021364064403f805200c41688076805b02b426a80988053005c0148baf0b9a00fc2e085a31b8e00b402b804900ba01440fd8e6d0062006402980770d9a0a4429b807b01d607b4174805f017202cc0324053800200a400b8baf0bbe168c165876108d2004a024c0490051014601680170052015c025c01901e201fc736800109b203ba01fc01704a600a201dc05b01ea1364040402980520014051402d806a005a014c01900a6189400b80310052086c00580888053014c31280310cae1b7c06d80010126014405b40178076028404d8019005a18942e88029007e043404e874d1d0e005a01fc11100530064018802d0ba21894086809d01be37943a686df0e3202ec01f802d0032043404e874d0ba20d4c41182f90cca184431983f70a1a0b0c0bc84f7091200a2016c001009603ac0318069005a189c03c806f014d01e607580690632189c068806f83ee0062016c0690076012c173806f0c4e00c4016810701c618d43a480718ba20062016c03b00c6012c18c802d2016040a016c14505ce01bc313841f18363d94016406b83f6052c09e406381ce012e025800501e1012e002803701e603bc0378e6d00621cec36b8062807f0004071403b8136371c26a8005006500c6018803b023e012c01f80a08097011c01dc04b007e00ea025c03b1b8e00642dc865280770ccc09040318b6a0062011c1290b1e2dda010c0c501e20304381808108220fdc05e80ad09f6120c01184ee803f32440634017800202d2001c00309f6372a001cc79015612040358003009604146c083a703fe152c150807909e9000e01d8003052e3ef2001c0030b960252001cc7901ae00ec0358003002e009c08a8d81188a0f441cf83a71f4e166400580cd0a2a) (ReplayFast.packedGroup 4 0x3c021400b801e000402180150002002c00e4015802a0004036401d800204c400b8dc70002007415680a0803b003c00b8dc7000e120c27d8015008a0004010801d0141008654e8a97091e013200ec071058d005e0008007000601842648032802b003c0038001002e0054012800709f60c7c0d18e130039005600380150326378200ec00700063bc428e830a802f001c007800100790056007800709f6120c3c7812f09e9004e0038de1000e0004012400f800e120c1d48039000e120c5d983890752171c00080270b96041408982330a95002e0418130801313240844001800e007400080130012005c003800b025a003c02780eb0752001c09086270cae1b2c18f80f904e60ba2007c029002e002c0968007090613ec00080130012042c23a8129008a036432b80150d96003c0758021073e0c7c02a857a8043008c0104029800e120c01c83a90002001c09f800b80160022011c0070006132404787e4804301d407b40138012001c10e8012802b001c00180ff01f6040c0ef80c4801f001c0018015022d00260078009059600842e08baf0b463eca007c0070f0a002605580170046001c283800307520e242e585c71e3e081c1068009021e0e1400080b1001d008e0038021024e178403b80170006011c015800100b204b4011811b1dd6)) (q (ReplayFast.packedGroup 2 0x2ac0038de1000a001c0878183000e044c08283770d520002002c001000e08040068fe880030014000800b0012007c07e40098002002c0038003005e003c6e38008801f00640058001024603440838007000600bc31985bf01e6189c79a850d0f1e01cc088400b8002005c6e3800b001e117c050400f8002) (ReplayFast.packedGroup 1 0x4b2001c0008011000e1db400180070906004c00d84071569000e0038003000a01f4043830a800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24542 : (runProg 6 (evenMask 217) (s24542,get4 s24542 0) p24542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h44 h46 h63 h64 h79 h84 h93 h94 h100 h109 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24542 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4444,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u114 Z897 114),Z5491,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u109 Z1899 109),Z7822,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2920⟩,⟨⟨Z265,Z4790,Z265,Z265⟩,⟨Z1129,Z5809,Z1129,Z1129⟩,(R u121 Z2112 121),Z3388⟩,⟨⟨Z459,(R Z4948 u117 117),Z459,Z459⟩,⟨Z1378,Z6855,Z1378,Z1378⟩,(R u126 Z2386 126),Z3675⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5322,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7081,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2661,Z4064⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),Z5599,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1971,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z4815 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z6257,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2189,Z3498⟩,⟨⟨Z489,Z5049,Z489,Z489⟩,⟨(R u28 Z1401 28),Z6889,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u44 Z2461 44),Z3809⟩,⟨⟨(R Z703 u94 94),Z5366,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1723 36),Z7260,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u114 Z2703 114),Z4235⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1015 84),Z5636,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u7 Z1997 7),(R u121 Z3058 121)⟩,⟨⟨(R u7 Z341 7),Z4852,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1219 84),Z6748,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u44 Z2243 44),Z3563⟩,⟨⟨(R Z541 u79 79),Z5220,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u62 Z1510 62),Z6920,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u121 Z2548 121),Z3876⟩,⟨⟨Z780,Z5400,Z780,Z780⟩,⟨Z1808,Z7456,Z1808,Z1808⟩,(R u126 (R u114 Z2809 114) 126),Z4308⟩⟩,⟨⟨⟨Z141,Z4736,Z141,Z141⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5757 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2044,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4896,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z6788,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u44 (R u36 Z2259 36) 44),Z3609⟩,⟨⟨(R u44 (R u28 Z565 28) 44),Z5275,(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨(R (R Z1600 u79 79) u93 93),Z6990,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,Z2640,(R Z3996 u93 93)⟩,⟨⟨(R u1 Z814 1),Z5440,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z7613,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R (R Z2872 u117 117) u127 127),(R Z4370 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4456 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),Z5506,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,Z7830,Z1924,Z1924⟩,(R Z2928 u128 128)⟩,⟨⟨Z294,Z4796,Z294,Z294⟩,⟨(R u7 Z1139 7),(R Z5848 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 (R u109 Z2121 109) 121),Z3425⟩,⟨⟨Z473,Z4964,Z473,Z473⟩,⟨Z1385,Z6864,Z1385,Z1385⟩,(R u126 Z2393 126),Z3756⟩,⟨⟨Z657,(R Z5333 u93 93),Z657,Z657⟩,⟨(R u1 Z1672 1),Z7145,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2665,Z4096⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4582,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),Z5606,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1975,Z3018⟩,⟨⟨(R u71 Z325 71),(R (R Z4822 u93 93) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z6685,Z1182,Z1182⟩,Z2226,Z3505⟩,⟨⟨Z493,(R Z5194 u93 93),Z493,Z493⟩,⟨(R u28 Z1410 28),Z6894,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2495,Z3827⟩,⟨⟨(R u7 Z713 7),Z5373,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1755 114),Z7267,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2735,Z4254⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4696 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5650,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u71 Z2013 71),Z3071⟩,⟨⟨(R u71 Z361 71),Z4861,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),Z6756,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u44 (R u36 Z2247 36) 44),Z3569⟩,⟨⟨(R u28 Z549 28),Z5237,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1518 62),Z6934,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R u114 Z2607 114) u122 122),Z3880⟩,⟨⟨Z798,(R Z5412 u117 117),Z798,Z798⟩,⟨(R Z1816 u100 100),Z7511,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u126 (R u114 Z2816 114) 126),Z4320⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4749,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1079,(R Z5770 u117 117),Z1079,Z1079⟩,Z2059,Z3319⟩,⟨⟨(R u65 Z421 65),Z4922,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1313,Z6813,Z1313,Z1313⟩,(R u109 Z2325 109),Z3619⟩,⟨⟨Z577,Z5295,Z577,Z577⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z7008,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,Z2645,Z4012⟩,⟨⟨(R u65 Z843 65),Z5462,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z7624,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R Z2876 u127 127),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4464,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z908 114),(R Z5542 u93 93),(R u114 Z908 114),(R u114 Z908 114)⟩,(R Z1948 u46 46),(R u57 Z2941 57)⟩,⟨⟨Z298,Z4802,Z298,Z298⟩,⟨(R u7 Z1146 7),(R Z5869 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 (R u109 Z2128 109) 121),Z3445⟩,⟨⟨Z480,Z4986,Z480,Z480⟩,⟨(R Z1389 u92 92),Z6876,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u63 Z2407 63),Z3784⟩,⟨⟨(R Z678 u46 46),Z5341,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1695 65),Z7197,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u36 Z2674 36),Z4116⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4603,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z999 84),(R Z5613 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1984 7),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z332 71),Z4828,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1204 u20 20),Z6718,(R Z1204 u20 20),(R Z1204 u20 20)⟩,Z2234,Z3531⟩,⟨⟨Z515,(R Z5204 u117 117),Z515,Z515⟩,⟨Z1449,Z6899,Z1449,Z1449⟩,(R (R Z2505 u108 108) u128 128),Z3839⟩,⟨⟨(R u7 Z720 7),Z5380,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),Z7284,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2743 u61 61),Z4264⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4703,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z5718,Z1032,Z1032⟩,(R u71 Z2021 71),(R (R (R (R Z3120 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R u71 Z365 71),Z4869,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1232,Z6761,Z1232,Z1232⟩,(R u44 (R u36 Z2251 36) 44),Z3583⟩,⟨⟨(R u28 Z554 28),Z5258,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1554,Z6946,Z1554,Z1554⟩,(R (R u114 Z2612 114) u122 122),Z3885⟩,⟨⟨Z803,(R (R Z5427 u93 93) u117 117),Z803,Z803⟩,⟨(R u36 Z1821 36),Z7538,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u63 Z2827 63),Z4336⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4775,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1101,Z5780,Z1101,Z1101⟩,Z2072,Z3351⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6822,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R u109 Z2344 109) u125 125),Z3647⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z5308 u117 117),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1614,Z7038,Z1614,Z1614⟩,Z2651,Z4022⟩,⟨⟨(R u65 Z851 65),(R Z5469 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1837 36),Z7641,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2888,(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R Z5570 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1956,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z314 7),(R Z4809 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z6065,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2185 u108 108) u122 122),Z3469⟩,⟨⟨Z485,Z5010,Z485,Z485⟩,⟨(R u28 Z1395 28),Z6885,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2432,Z3801⟩,⟨⟨Z691,Z5347,Z691,Z691⟩,⟨(R u65 Z1703 65),Z7226,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u114 (R u84 Z2696 84) 114),Z4201⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1006 84),Z5620,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u7 Z1992 7),(R u57 Z3033 57)⟩,⟨⟨(R u7 Z336 7),(R Z4834 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,Z6736,Z1210,Z1210⟩,(R Z2238 u108 108),Z3546⟩,⟨⟨Z522,Z5209,Z522,Z522⟩,⟨(R Z1472 u61 61),Z6905,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u121 (R u114 Z2535 114) 121),Z3868⟩,⟨⟨Z758,Z5387,Z758,Z758⟩,⟨(R u36 Z1773 36),Z7363,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u62 Z2781 62),Z4280⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4722,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5747 u117 117),Z1046,Z1046⟩,(R u36 Z2036 36),(R u126 Z3207 126)⟩,⟨⟨(R u71 Z369 71),Z4874,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z6774,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u44 Z2255 44),Z3591⟩,⟨⟨(R u28 Z560 28),Z5268,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u63 Z1568 63),Z6966,(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2623,Z3984⟩,⟨⟨(R Z807 u79 79),Z5434,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u36 Z1825 36),Z7583,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u63 Z2839 63),Z4352⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4785 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),Z5786,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2079 u100 100),Z3382⟩,⟨⟨Z440,Z4941,Z440,Z440⟩,⟨(R u28 Z1347 28),Z6838,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 (R u109 Z2377 109) 126),Z3663⟩,⟨⟨Z599,Z5316,Z599,Z599⟩,⟨(R (R Z1653 u92 92) u94 94),Z7059,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2657,Z4042⟩,⟨⟨Z859,Z5476,Z859,Z859⟩,⟨(R Z1893 u45 45),Z7672,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R Z2904 u64 64),Z4432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4450,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z899 114),Z5492,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u109 Z1902 109),Z7824,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2923⟩,⟨⟨Z267,Z4792,Z267,Z267⟩,⟨(R u7 Z1132 7),(R Z5812 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 (R u109 Z2115 109) 121),Z3390⟩,⟨⟨Z469,Z4949,Z469,Z469⟩,⟨Z1379,Z6856,Z1379,Z1379⟩,(R u126 Z2388 126),Z3677⟩,⟨⟨Z652,(R Z5323 u117 117),Z652,Z652⟩,⟨Z1659,Z7094,Z1659,Z1659⟩,Z2662,Z4084⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4571,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z947 84),Z5601,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1972,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z319 71),(R Z4816 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z6489,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u44 Z2194 44),Z3500⟩,⟨⟨Z490,(R Z5052 u117 117),Z490,Z490⟩,⟨(R u28 Z1404 28),Z6890,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u44 Z2472 44),Z3823⟩,⟨⟨(R Z704 u94 94),(R Z5369 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1743,Z7263,Z1743,Z1743⟩,(R u114 (R u84 Z2705 84) 114),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4667,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5645,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u71 Z2007 71),(R u121 Z3059 121)⟩,⟨⟨(R u7 Z342 7),Z4856,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1220 84),Z6749,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u44 (R u36 Z2244 36) 44),Z3564⟩,⟨⟨(R Z544 u79 79),(R Z5222 u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u62 Z1513 62),Z6923,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u114 Z2590 114),Z3877⟩,⟨⟨Z783,Z5401,Z783,Z783⟩,⟨(R Z1813 u100 100),Z7460,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u126 Z2812 126),(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4737 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5758,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u36 Z2047 36),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4899 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z6806,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u44 (R u36 Z2260 36) 44),Z3610⟩,⟨⟨(R u44 (R u28 Z566 28) 44),Z5278,(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6991,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,Z2642,Z3998⟩,⟨⟨(R u1 Z817 1),Z5441,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1830 36),Z7615,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R (R Z2873 u117 117) u127 127),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4461,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z5511 u93 93),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1925,Z7832,Z1925,Z1925⟩,(R Z2929 u128 128)⟩,⟨⟨Z295,Z4797,Z295,Z295⟩,⟨(R u7 Z1141 7),Z5850,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2123 121),Z3427⟩,⟨⟨Z476,(R Z4966 u93 93),Z476,Z476⟩,⟨Z1386,Z6866,Z1386,Z1386⟩,(R u126 Z2394 126),Z3759⟩,⟨⟨Z663,(R (R Z5336 u93 93) u117 117),Z663,Z663⟩,⟨(R u65 Z1689 65),Z7147,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2666,Z4103⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4584,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,Z5608,Z961,Z961⟩,Z1976,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z326 71),(R Z4823 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1186,Z6713,Z1186,Z1186⟩,Z2230,Z3506⟩,⟨⟨Z499,Z5195,Z499,Z499⟩,⟨(R u28 Z1413 28),Z6895,(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R (R Z2501 u108 108) u128 128),Z3828⟩,⟨⟨(R u7 Z714 7),Z5375,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,Z7273,Z1756,Z1756⟩,Z2738,Z4256⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4699,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5713 u117 117),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u71 Z2016 71),(R u44 (R u28 Z3081 28) 44)⟩,⟨⟨(R u71 Z362 71),(R Z4864 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1226 84),Z6757,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u44 Z2248 44),Z3570⟩,⟨⟨Z551,Z5240,Z551,Z551⟩,⟨(R u62 Z1519 62),Z6937,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R u114 Z2608 114) u122 122),Z3881⟩,⟨⟨Z800,(R Z5413 u117 117),Z800,Z800⟩,⟨Z1817,Z7520,Z1817,Z1817⟩,(R u126 Z2818 126),Z4330⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4768,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1082,Z5771,Z1082,Z1082⟩,Z2064,Z3322⟩,⟨⟨(R u65 Z422 65),(R Z4923 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z6815,Z1322,Z1322⟩,(R u109 Z2334 109),Z3620⟩,⟨⟨Z583,Z5296,Z583,Z583⟩,⟨Z1606,Z7020,Z1606,Z1606⟩,Z2646,Z4014⟩,⟨⟨(R u65 Z845 65),Z5464,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1834 36),Z7625,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R Z2877 u117 117) u127 127),(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4520,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z909 114),(R Z5544 u93 93),(R u114 Z909 114),(R u114 Z909 114)⟩,(R Z1949 u46 46),(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z304 7),Z4803,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z6029,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2171,Z3446⟩,⟨⟨Z481,(R Z4987 u117 117),Z481,Z481⟩,⟨(R Z1390 u92 92),Z6877,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2423 u45 45),Z3786⟩,⟨⟨Z679,Z5342,Z679,Z679⟩,⟨(R u65 Z1698 65),Z7218,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u36 Z2683 36),Z4192⟩⟩,⟨⟨⟨Z35,(R Z4608 u117 117),Z35,Z35⟩,⟨(R u84 Z1000 84),Z5614,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u7 Z1986 7),(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4829,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1205 u20 20),Z6722,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2235,Z3533⟩,⟨⟨Z517,Z5205,Z517,Z517⟩,⟨Z1461,Z6900,Z1461,Z1461⟩,(R (R Z2506 u108 108) u128 128),Z3854⟩,⟨⟨(R u7 Z722 7),Z5383,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z7295,Z1765,Z1765⟩,Z2772,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4704,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,Z5723,Z1038,Z1038⟩,(R u71 Z2022 71),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩,⟨⟨(R u71 Z366 71),Z4871,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z6764,Z1235,Z1235⟩,(R u44 Z2252 44),Z3585⟩,⟨⟨(R u44 Z555 44),(R Z5264 u117 117),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u63 Z1557 63),Z6947,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2613,Z3955⟩,⟨⟨Z804,(R Z5429 u93 93),Z804,Z804⟩,⟨(R u36 Z1822 36),Z7569,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z2830 63),Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4777,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1102,Z5781,Z1102,Z1102⟩,Z2076,Z3353⟩,⟨⟨(R u65 Z430 65),Z4937,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6824,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R (R u109 Z2345 109) u125 125),Z3649⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z5310,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u28 Z1623 28),Z7041,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2652,Z4023⟩,⟨⟨(R u65 Z853 65),Z5470,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z7642,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R Z2899 u64 64),(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4554,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R Z5579 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1961,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z315 7),Z4810,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z6073,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2186 u108 108) u122 122),Z3471⟩,⟨⟨Z486,Z5019,Z486,Z486⟩,⟨(R u28 Z1397 28),Z6886,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u109 Z2438 109),Z3803⟩,⟨⟨(R Z699 u94 94),(R Z5348 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),Z7229,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2697,Z4216⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4655,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),Z5622,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1993 7),(R u121 Z3046 121)⟩,⟨⟨(R u7 Z337 7),Z4835,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),Z6740,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R Z2239 u108 108),Z3547⟩,⟨⟨Z529,Z5212,Z529,Z529⟩,⟨(R u62 Z1504 62),Z6909,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u121 (R u114 Z2541 114) 121),Z3873⟩,⟨⟨Z771,Z5388,Z771,Z771⟩,⟨Z1791,Z7364,Z1791,Z1791⟩,(R u62 Z2786 62),Z4286⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4724,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),(R Z5748 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2038,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4884,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),Z6780,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u44 (R u36 Z2256 36) 44),Z3593⟩,⟨⟨(R u44 (R u28 Z562 28) 44),Z5270,(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨(R u63 Z1569 63),Z6973,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2632,Z3986⟩,⟨⟨(R Z808 u79 79),Z5436,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z7598,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,Z2848,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4786,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),Z5797,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2081 u100 100),Z3384⟩,⟨⟨Z452,Z4942,Z452,Z452⟩,⟨(R u28 Z1349 28),Z6849,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 (R u109 Z2380 109) 126),Z3665⟩,⟨⟨(R Z621 u45 45),Z5317,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7067,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2658,Z4044⟩,⟨⟨Z864,Z5478,Z864,Z864⟩,⟨Z1894,Z7681,Z1894,Z1894⟩,Z2910,Z4434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4451,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),Z5501,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u109 Z1908 109),Z7825,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R Z2925 u128 128)⟩,⟨⟨Z287,Z4794,Z287,Z287⟩,⟨(R u7 Z1135 7),Z5814,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2117 121),Z3422⟩,⟨⟨Z470,Z4950,Z470,Z470⟩,⟨Z1381,Z6858,Z1381,Z1381⟩,(R u126 Z2390 126),Z3753⟩,⟨⟨Z653,Z5324,Z653,Z653⟩,⟨(R u1 Z1663 1),Z7106,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2663,Z4086⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R Z5604 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1973,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z321 71),(R Z4817 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z6597,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u44 Z2198 44),Z3501⟩,⟨⟨Z491,Z5054,Z491,Z491⟩,⟨(R u28 Z1406 28),Z6892,(R u28 Z1406 28),(R u28 Z1406 28)⟩,(R (R Z2478 u46 46) u64 64),Z3825⟩,⟨⟨(R u7 Z707 7),Z5370,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 Z1744 114),Z7264,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u114 (R u84 Z2707 84) 114),Z4244⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5647 u117 117),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u71 Z2010 71),(R u121 Z3060 121)⟩,⟨⟨(R u7 Z343 7),Z4857,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1221 84),Z6751,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u44 Z2245 44),Z3566⟩,⟨⟨(R Z545 u79 79),(R Z5228 u93 93),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u62 Z1515 62),Z6932,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u114 Z2598 114),Z3878⟩,⟨⟨Z796,(R Z5408 u117 117),Z796,Z796⟩,⟨(R Z1814 u100 100),Z7496,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2813 126),Z4318⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4738,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1076,Z5759,Z1076,Z1076⟩,(R u36 Z2049 36),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4901,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u93 93),Z6811,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u44 Z2261 44),Z3611⟩,⟨⟨Z573,Z5283,Z573,Z573⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z7003,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,Z2643,Z4000⟩,⟨⟨(R u1 Z823 1),Z5454,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1831 36),Z7616,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2874 u117 117),(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4462,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z5519 u93 93),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1927,Z7847,Z1927,Z1927⟩,(R Z2930 u128 128)⟩,⟨⟨Z296,(R Z4799 u93 93),Z296,Z296⟩,⟨(R u7 Z1143 7),(R Z5864 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2125 121),Z3428⟩,⟨⟨Z478,(R Z4977 u93 93),Z478,Z478⟩,⟨Z1387,Z6867,Z1387,Z1387⟩,Z2401,Z3762⟩,⟨⟨(R Z676 u46 46),(R Z5337 u93 93),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1692 65),Z7153,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2671,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5610,Z969,Z969⟩,Z1977,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z328 71),(R Z4824 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,Z6714,Z1197,Z1197⟩,Z2232,Z3517⟩,⟨⟨Z503,Z5198,Z503,Z503⟩,⟨(R u28 (R Z1419 u20 20) 28),Z6896,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,(R (R Z2503 u108 108) u128 128),Z3829⟩,⟨⟨(R u7 Z716 7),(R Z5378 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1757 114),Z7275,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R Z2740 u61 61),(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4700,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5714,Z1023,Z1023⟩,(R u71 Z2018 71),(R u44 (R u28 Z3091 28) 44)⟩,⟨⟨(R u71 Z363 71),Z4865,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),Z6758,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u44 Z2249 44),Z3575⟩,⟨⟨(R u28 Z552 28),Z5242,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1520 62),Z6939,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R u114 Z2610 114) u122 122),Z3882⟩,⟨⟨Z801,Z5415,Z801,Z801⟩,⟨(R u36 Z1819 36),Z7521,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2825,Z4332⟩⟩,⟨⟨⟨Z194,Z4769,Z194,Z194⟩,⟨Z1088,Z5772,Z1088,Z1088⟩,Z2070,Z3326⟩,⟨⟨(R u65 Z424 65),Z4924,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6817,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u109 Z2336 109),Z3644⟩,⟨⟨(R Z593 u92 92),Z5305,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1611 28),Z7021,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2647,Z4016⟩,⟨⟨(R u65 Z847 65),Z5466,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z7626,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,Z2878,(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4535,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u114 Z910 114),(R Z5549 u93 93),(R u114 Z910 114),(R u114 Z910 114)⟩,(R Z1950 u46 46),(R u121 Z2955 121)⟩,⟨⟨(R u7 Z305 7),Z4804,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z6041,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2180,Z3456⟩,⟨⟨Z482,Z4988,Z482,Z482⟩,⟨(R Z1391 u92 92),Z6881,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u109 Z2428 109),Z3787⟩,⟨⟨Z683,Z5343,Z683,Z683⟩,⟨(R u65 Z1700 65),Z7220,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u114 Z2693 114),Z4196⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),Z5615,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1987 7),(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z334,Z4831,Z334,Z334⟩,⟨(R Z1207 u20 20),Z6731,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2236 u108 108),Z3534⟩,⟨⟨Z518,Z5206,Z518,Z518⟩,⟨(R Z1469 u61 61),Z6902,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2507,Z3861⟩,⟨⟨(R u7 Z723 7),Z5385,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1770 36),Z7298,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u62 Z2774 62),Z4276⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4712 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z5736,Z1041,Z1041⟩,(R u71 Z2023 71),(R (R (R (R Z3123 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R u71 Z367 71),(R Z4872 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),Z6770,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u44 (R u36 Z2253 36) 44),Z3586⟩,⟨⟨(R u44 (R u28 Z556 28) 44),Z5265,(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨(R u63 Z1560 63),Z6957,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2619,Z3966⟩,⟨⟨(R Z805 u79 79),Z5432,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z7573,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u63 Z2836 63),Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4782,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5783 u117 117),Z1114,Z1114⟩,(R Z2077 u100 100),Z3355⟩,⟨⟨(R u65 Z431 65),(R Z4938 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z6828,Z1341,Z1341⟩,(R (R u109 Z2346 109) u125 125),Z3651⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5313 u93 93),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R Z1630 u64 64),Z7048,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2655,Z4024⟩,⟨⟨(R u65 Z854 65),Z5471,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1841 36),Z7655,(R u36 Z1841 36),(R u36 Z1841 36)⟩,(R Z2900 u64 64),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4556,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),(R (R Z5582 u93 93) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1962,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z316 7),Z4811,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z6081,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2187 u122 122),Z3472⟩,⟨⟨Z487,Z5027,Z487,Z487⟩,⟨(R u28 Z1398 28),Z6887,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R Z2452 u79 79) u127 127),Z3805⟩,⟨⟨(R Z701 u94 94),Z5349,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,Z7237,Z1706,Z1706⟩,(R u84 Z2699 84),Z4220⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4662,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1009 84),Z5623,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u7 Z1995 7),(R u121 Z3047 121)⟩,⟨⟨(R u7 Z339 7),Z4836,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1215 84),Z6741,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z2240 u108 108),Z3548⟩,⟨⟨Z535,Z5213,Z535,Z535⟩,⟨(R u62 Z1507 62),Z6915,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u121 (R u114 Z2542 114) 121),Z3874⟩,⟨⟨Z774,Z5398,Z774,Z774⟩,⟨Z1802,Z7369,Z1802,Z1802⟩,(R u62 Z2787 62),Z4304⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4734,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),Z5750,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u36 Z2041 36),(R u63 Z3231 63)⟩,⟨⟨Z386,Z4886,Z386,Z386⟩,⟨(R u121 Z1270 121),Z6785,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u44 (R u36 Z2257 36) 44),Z3594⟩,⟨⟨(R u28 Z563 28),(R Z5273 u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1574,Z6980,Z1574,Z1574⟩,Z2634,Z3988⟩,⟨⟨(R Z809 u79 79),Z5438,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z7603,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2857,Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4788,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),Z5799,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2082 u100 100),Z3385⟩,⟨⟨Z453,Z4945,Z453,Z453⟩,⟨Z1358,Z6850,Z1358,Z1358⟩,(R u126 (R u109 Z2382 109) 126),Z3670⟩,⟨⟨(R Z625 u45 45),Z5318,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7070,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2659,Z4056⟩,⟨⟨(R u84 Z892 84),Z5479,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1895 u45 45),Z7726,(R Z1895 u45 45),(R Z1895 u45 45)⟩,Z2914,Z4441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4452,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z5504 u117 117),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R Z1920 u117 117),Z7826,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z2926 u128 128)⟩,⟨⟨Z293,(R Z4795 u117 117),Z293,Z293⟩,⟨(R u7 Z1137 7),Z5845,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2119 121),Z3424⟩,⟨⟨Z472,Z4953,Z472,Z472⟩,⟨Z1384,Z6863,Z1384,Z1384⟩,(R u126 Z2391 126),Z3754⟩,⟨⟨Z654,Z5325,Z654,Z654⟩,⟨(R u1 Z1666 1),Z7139,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2664,Z4088⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4576 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),Z5605,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1974,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z322 71),(R Z4821 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z6649,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2207,Z3503⟩,⟨⟨Z492,Z5193,Z492,Z492⟩,⟨(R u28 Z1407 28),Z6893,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2489,Z3826⟩,⟨⟨(R u7 Z710 7),Z5371,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u114 Z1746 114),Z7265,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u84 Z2710 84),Z4248⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4695 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5648 u117 117),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u71 Z2012 71),(R Z3069 u127 127)⟩,⟨⟨(R u7 Z344 7),Z4859,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,Z6755,Z1223,Z1223⟩,(R u44 Z2246 44),Z3568⟩,⟨⟨Z546,(R Z5233 u93 93),Z546,Z546⟩,⟨(R u62 Z1516 62),Z6933,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u114 Z2602 114),Z3879⟩,⟨⟨Z797,Z5410,Z797,Z797⟩,⟨(R Z1815 u100 100),Z7510,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u126 (R u114 Z2815 114) 126),Z4319⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4742,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1077,Z5769,Z1077,Z1077⟩,Z2058,Z3318⟩,⟨⟨(R u65 Z418 65),Z4921,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z6812,Z1288,Z1288⟩,(R u44 (R u36 Z2262 36) 44),Z3613⟩,⟨⟨Z574,(R Z5294 u117 117),Z574,Z574⟩,⟨(R (R Z1604 u79 79) u127 127),Z7004,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2644,Z4010⟩,⟨⟨(R u65 Z840 65),Z5457,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z7622,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R (R Z2875 u117 117) u127 127),(R Z4388 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4463,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,(R Z5540 u93 93),Z907,Z907⟩,⟨(R Z1945 u46 46),Z7848,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2939 57)⟩,⟨⟨Z297,Z4800,Z297,Z297⟩,⟨(R u7 Z1145 7),Z5866,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 (R u109 Z2126 109) 121),Z3443⟩,⟨⟨Z479,Z4980,Z479,Z479⟩,⟨(R Z1388 u92 92),Z6868,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2406,Z3763⟩,⟨⟨(R Z677 u46 46),(R Z5338 u93 93),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1694 65),Z7194,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u36 Z2672 36),Z4114⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),Z5612,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1981 7),(R u57 Z3021 57)⟩,⟨⟨(R u71 Z329 71),Z4827,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),Z6715,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2233,Z3519⟩,⟨⟨Z514,Z5201,Z514,Z514⟩,⟨(R u28 (R Z1420 u20 20) 28),Z6898,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,(R Z2504 u128 128),Z3830⟩,⟨⟨(R u7 Z719 7),Z5379,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1758 114),Z7276,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R Z2741 u61 61),Z4262⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4702,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,Z5715,Z1027,Z1027⟩,(R u71 Z2019 71),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4866,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1228,Z6759,Z1228,Z1228⟩,(R u44 (R u36 Z2250 36) 44),Z3581⟩,⟨⟨(R u44 Z553 44),Z5245,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1553,Z6941,Z1553,Z1553⟩,(R (R u114 Z2611 114) u122 122),Z3884⟩,⟨⟨Z802,(R Z5424 u93 93),Z802,Z802⟩,⟨(R u44 (R u36 Z1820 36) 44),Z7534,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,Z2826,Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4771,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1098,(R Z5779 u117 117),Z1098,Z1098⟩,Z2071,Z3335⟩,⟨⟨(R u65 Z427 65),Z4927,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6820,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R (R u109 Z2342 109) u125 125),Z3645⟩,⟨⟨(R Z594 u108 108),(R Z5307 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u28 Z1612 28),Z7030,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2649,Z4021⟩,⟨⟨(R u65 Z849 65),Z5468,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z7634,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2885,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4546,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5557 u93 93),Z917,Z917⟩,Z1951,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z306 7),Z4806,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z6057,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2183 u108 108) u122 122),Z3458⟩,⟨⟨Z483,Z4989,Z483,Z483⟩,⟨(R Z1392 u92 92),Z6884,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u109 Z2429 109),Z3789⟩,⟨⟨Z689,Z5345,Z689,Z689⟩,⟨(R u65 Z1701 65),Z7225,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u114 Z2694 114),(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1003 84),Z5618,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u7 Z1990 7),(R u57 Z3032 57)⟩,⟨⟨(R u7 Z335 7),Z4833,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1209 84),Z6733,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2237 u108 108),Z3545⟩,⟨⟨Z519,(R Z5208 u93 93),Z519,Z519⟩,⟨(R Z1470 u61 61),Z6903,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u57 Z2518 57),Z3866⟩,⟨⟨(R u7 Z725 7),(R Z5386 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1771 36),Z7334,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u62 Z2780 62),Z4278⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z5745,Z1044,Z1044⟩,Z2030,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4873,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),Z6772,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u44 Z2254 44),Z3589⟩,⟨⟨(R u28 Z558 28),Z5266,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u63 Z1566 63),Z6963,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2620,Z3976⟩,⟨⟨(R Z806 u79 79),Z5433,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u36 Z1824 36),Z7577,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2837,Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4784,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5784 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2078 u100 100),Z3357⟩,⟨⟨Z436,Z4939,Z436,Z436⟩,⟨(R u28 Z1346 28),Z6830,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R u109 Z2347 109) u125 125),Z3653⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z5314,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1640,Z7056,Z1640,Z1640⟩,Z2656,Z4032⟩,⟨⟨(R u65 Z856 65),Z5474,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z7659,Z1871,Z1871⟩,(R Z2902 u64 64),Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4562,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,(R Z5584 u93 93),Z943,Z943⟩,Z1963,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z317 7),(R Z4813 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z6133,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2188 u108 108) u122 122),Z3473⟩,⟨⟨Z488,Z5040,Z488,Z488⟩,⟨(R u28 Z1400 28),Z6888,(R u28 Z1400 28),(R u28 Z1400 28)⟩,Z2454,Z3806⟩,⟨⟨(R Z702 u94 94),Z5350,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,Z7258,Z1712,Z1712⟩,(R u84 Z2701 84),Z4228⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1012 84),Z5633,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u7 Z1996 7),(R u121 Z3048 121)⟩,⟨⟨(R u7 Z340 7),Z4850,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,Z6743,Z1217,Z1217⟩,Z2241,Z3550⟩,⟨⟨(R Z540 u79 79),Z5219,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u62 Z1509 62),Z6918,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u121 Z2547 121),Z3875⟩,⟨⟨Z779,(R Z5399 u117 117),Z779,Z779⟩,⟨Z1805,Z7455,Z1805,Z1805⟩,(R u62 Z2792 62),Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4735,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5754,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u36 Z2042 36),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z387,Z4887,Z387,Z387⟩,⟨(R u121 Z1271 121),Z6786,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u44 Z2258 44),Z3596⟩,⟨⟨(R u44 Z564 44),Z5274,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1584,Z6981,Z1584,Z1584⟩,Z2635,Z3990⟩,⟨⟨Z811,(R Z5439 u117 117),Z811,Z811⟩,⟨(R u36 Z1828 36),Z7612,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2858,Z4364⟩⟩,⟨⟨⟨Z247,Z4789,Z247,Z247⟩,⟨(R Z1128 u94 94),Z5800,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u57 Z2086 57),Z3386⟩,⟨⟨Z456,Z4947,Z456,Z456⟩,⟨Z1367,Z6851,Z1367,Z1367⟩,(R u126 (R u109 Z2384 109) 126),Z3671⟩,⟨⟨(R u109 Z632 109),Z5320,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7073,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2660,Z4060⟩,⟨⟨(R u114 (R u84 Z894 84) 114),(R Z5490 u117 117),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R Z1897 u45 45),Z7798,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2916,Z4443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24542 ok24542)
