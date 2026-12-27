import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s33026 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309887) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 1053967664244621336) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 8486466144289054965814) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 972870984980430890) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 7527046293573482151976) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 8486529206778466173004) (lf 129207314768067) (lf 129207314768067)) (lf 66527500754985)) (node (node (lf 46730922074131) (lf 1116991671687872519) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 9150395803058917769260) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966672) (lf 666609718516678668) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 811059)) (node (node (lf 981886983952629915) (lf 1080958476085461016) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 434217) (lf 8412553066105004310580) (lf 434217) (lf 434217)) (node (lf 12691900407449987498008) (lf 7674638245168773726220) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3227913))) (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 8412490002516081475612) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369543813) (lf 8855464076158700388406) (lf 15369543813) (lf 15369543813)) (node (lf 9445746397715736690848) (lf 936857581526843462) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 253963) (lf 3482023) (lf 253963) (lf 253963)) (node (lf 96768366002312) (lf 7822257249148155150376) (lf 96768366002312) (lf 96768366002312)) (node (lf 112713566560397) (lf 8486484175180238897236) (lf 112713566560397) (lf 112713566560397)) (lf 130307900137643)) (node (node (lf 954862087519248530) (lf 1008922873824018516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7583703081) (lf 8486340038001930223660) (lf 7583703081) (lf 7583703081)) (node (lf 8043744303020015894674) (lf 972865488697360416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147495)) (node (node (lf 990879889489084564) (lf 954863182198259736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12752216218) (lf 8634031088580233429044) (lf 12752216218) (lf 12752216218)) (node (lf 12765696388194831515674) (lf 7231916392896497319958) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227927))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 8486322014807327686684) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 8634031091878768312378) (lf 15503843527) (lf 15503843527)) (lf 8634112179769926238370)) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 8634031081983163662376) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6375989319) (lf 8855446079352376918102) (lf 6375989319) (lf 6375989319)) (lf 15906480301)) (node (node (lf 963870385950048390) (lf 1117019159478976523) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3691421747) (lf 8634031084182186917932) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721043) (lf 747672311913824264) (lf 52232775721043) (lf 52232775721043)) (lf 1007707)) (node (node (lf 10805829783) (lf 954875276826345496) (lf 10805829783) (lf 10805829783)) (node (lf 4228341791) (lf 8486529193584326639668) (lf 4228341791) (lf 4228341791)) (node (lf 15101305045) (lf 7305631313796454940698) (lf 15101305045) (lf 15101305045)) (lf 3178789))) (node (node (node (lf 79790579942186610048679940) (lf 3375457) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 9150548916650155622428) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362498449544) (lf 9150611983537613340730) (lf 114362498449544) (lf 114362498449544)) (lf 1892455)) (node (node (lf 11879587985) (lf 136348502523928) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577771) (lf 8855473075661373751336) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396716473473078771728) (lf 9150666044325327929434) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1657386792259289136)) (node (node (lf 1269787) (lf 837761893560287256) (lf 1269787) (lf 1269787)) (node (lf 4228309015) (lf 8486529189186280128556) (lf 4228309015) (lf 4228309015)) (node (lf 999917878962176198) (lf 8191020978444014092300) (lf 999917878962176198) (lf 999917878962176198)) (lf 2105593)) (node (node (lf 87046200935750735069642768) (lf 1008923970718318616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 7896125297933001785398) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 7969903254934091546656) (lf 123710025195727) (lf 123710025195727)) (lf 3457325)))) (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 1117019159478976536) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 8412697182392592056374) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401457315872) (lf 7674737344151785357360) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 95118293049477) (lf 3457387) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112224777) (lf 8264916056523206393896) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398212802) (lf 8855473095452583051340) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 66528037642281)) (node (node (lf 46732801155093) (lf 981884783385329718) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 7896026213243641315372) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 720652914447876108) (lf 6107619411) (lf 6107619411)) (lf 2007251)) (node (node (lf 18143888236557) (lf 918833285130780696) (lf 18143888236557) (lf 18143888236557)) (node (lf 335897) (lf 7822338320538517733428) (lf 335897) (lf 335897)) (node (lf 136904298930391) (lf 7674755343157132083220) (lf 136904298930391) (lf 136904298930391)) (lf 3178765))) (node (node (node (lf 873787397950718084) (lf 3440973) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 6715425576528734748700) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 8855491097756464660534) (lf 125908377182341) (lf 125908377182341)) (lf 7181475939)) (node (node (lf 81605370723245044590002182) (lf 3424627) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90067113590792198824411146) (lf 9150422822457658785832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 8486511196778003169364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 129758144315562)) (node (node (lf 47830836387863) (lf 1117009264881107028) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 7822338316140471222316) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308436063486623764) (lf 118755511042136) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 7986798647)) (node (node (lf 1302559) (lf 1026920777309929496) (lf 1302559) (lf 1302559)) (node (lf 4094124085) (lf 8412679166894570913844) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 792716005171658774) (lf 122610245066907) (lf 122610245066907)) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 8264979100320919928860) (lf 1368103) (lf 1368103)) (node (lf 14027382981) (lf 8265105217603160948794) (lf 14027382981) (lf 14027382981)) (lf 13134604255219359170596)) (node (node (lf 3288473609) (lf 3506557) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 8855401018067335692328) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 8634112172065223917654) (lf 14027448519) (lf 14027448519)) (lf 13503521126143666995278)) (node (node (lf 2214797335) (lf 810733698323546136) (lf 2214797335) (lf 2214797335)) (node (lf 92484965266054652776169490) (lf 8265105209906579554348) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 52232641372183) (lf 5682263784414951669772) (lf 52232641372183) (lf 52232641372183)) (lf 2105589)) (node (node (lf 12819095707) (lf 1035940071326973976) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 8855473082258443518004) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 720660610156855322) (lf 14832803997) (lf 14832803997)) (lf 3211559))) (node (node (node (lf 9740061028098951421958) (lf 3490145) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486322024707362447494) (lf 8486511165991677591580) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1663051) (lf 9150639005135377612858) (lf 1663051) (lf 1663051)) (lf 61029808136231)) (node (node (lf 1204243) (lf 1080956277062172683) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 9150666016837537234984) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206735) (lf 8855473106447699329120) (lf 15101206735) (lf 15101206735)) (lf 1153054011597390000)) (node (node (lf 85232590957989897410068490) (lf 1026913080728420376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642742935) (lf 9150638997438796218412) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 7453160222693544607756) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249018081)) (node (node (lf 1008894837821505680) (lf 1080981565829988376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624713411) (lf 8633995060882726027318) (lf 13624713411) (lf 13624713411)) (node (lf 15101321423) (lf 972865487422292000) (lf 15101321423) (lf 15101321423)) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 8264898035527627112476) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369543875) (lf 9150566945342316298294) (lf 15369543875) (lf 15369543875)) (node (lf 123710025179345) (lf 909823888732012592) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 774704907479523460) (lf 3244399) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7046766601) (lf 6715425583125804515368) (lf 7046766601) (lf 7046766601)) (node (lf 42336231399437) (lf 8265105231896812109908) (lf 42336231399437) (lf 42336231399437)) (lf 13282196226605860044840)) (node (node (lf 117108525670547) (lf 1053942377423388726) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 8486322023603420708908) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 909809595953266710) (lf 14698586323) (lf 14698586323)) (lf 991349)) (node (node (lf 10478020867438799912972) (lf 1008905279020367896) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1531963) (lf 8486421107193269551156) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 693636813369327638) (lf 16711885013) (lf 16711885013)) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 7896017197248293535772) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736546106338197510) (lf 8043699252721969889338) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15772459235)) (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 8265060171711282511912) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 9150611997831264501844) (lf 1695823) (lf 1695823)) (lf 15906726117)) (node (node (lf 84023517546404981246148614) (lf 1035947767908483083) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030833297) (lf 8486421102795223040044) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330785941) (lf 5903633718300100444168) (lf 121510330785941) (lf 121510330785941)) (lf 8121032793)) (node (node (lf 6375612447) (lf 1116992771199516696) (lf 6375612447) (lf 6375612447)) (node (lf 499757) (lf 9150548929844295155764) (lf 499757) (lf 499757)) (node (lf 999920078253867162) (lf 7674737329858134196246) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277083))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (node (lf 88859811120685952419553286) (lf 9150422815860589019164) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027382921) (lf 8634058113476532584506) (lf 14027382921) (lf 14027382921)) (lf 130307497681061)) (node (node (lf 5436219409) (lf 92361661284363) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 8855419032465845207080) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 8486511200076538052698) (lf 14966972615) (lf 14966972615)) (lf 1974385)) (node (node (lf 5972893719) (lf 954848888546885656) (lf 5972893719) (lf 5972893719)) (node (lf 4094074901) (lf 8412697176895033917484) (lf 4094074901) (lf 4094074901)) (node (lf 119311441748119) (lf 6272559594774731063308) (lf 119311441748119) (lf 119311441748119)) (lf 1941725)) (node (node (lf 14966841503) (lf 963886874261880856) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 9150666023434607001652) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034775) (lf 7231916398394055458848) (lf 53332690034775) (lf 53332690034775)) (lf 3326247))) (node (node (node (lf 756683911430455428) (lf 3391845) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 22542605918217) (lf 8855464061865049227292) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 8634031101774372962380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 127008761233574)) (node (node (lf 10134659219) (lf 963864887317676076) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693858444) (lf 7822230229749414133804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027432081) (lf 8634112179761805312100) (lf 14027432081) (lf 14027432081)) (lf 958563)) (node (node (lf 102814874558611) (lf 1116985074618007576) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282282134) (lf 7896026217641687826484) (lf 12282282134) (lf 12282282134)) (node (lf 48934106603545) (lf 6493974566855176880140) (lf 48934106603545) (lf 48934106603545)) (lf 3195139)) (node (node (lf 1335331) (lf 1080983764853276696) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 8043735279319965663286) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099679) (lf 765702103586127908) (lf 122610245099679) (lf 122610245099679)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 6862963500321660567580) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15369609413) (lf 8855446061760190873654) (lf 15369609413) (lf 15369609413)) (node (lf 9445746397716005191888) (lf 936856482015215684) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 918828892453707908) (lf 3342703) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121808009) (lf 8264961092519480180776) (lf 97318121808009) (lf 97318121808009)) (node (lf 1495237412451287052) (lf 8855401042256591503444) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 13355992209000575549514)) (node (node (lf 117110136348821) (lf 981896878013235276) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941055115281) (lf 7527109346167288709164) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134467) (lf 747685507328426016) (lf 14430134467) (lf 14430134467)) (lf 2040053)) (node (node (lf 121506572230805) (lf 1080962874132037656) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550665754) (lf 7896161325630509187124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909840411) (lf 7969714098252183502870) (lf 52232909840411) (lf 52232909840411)) (lf 3326223))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 9150395794262824747036) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893165251) (lf 9150503897146556252218) (lf 13893165251) (lf 13893165251)) (lf 15504007363)) (node (node (lf 1433759) (lf 3506553) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 7896161319033439420456) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 9150639019429028773972) (lf 7449747535) (lf 7449747535)) (lf 16175177933)) (node (node (lf 118209782145171) (lf 1035953265466703879) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855234388183685070992) (lf 8043735273822407524396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9002984002601856041108) (lf 720650714149552136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140754200461528)) (node (node (lf 4228112407) (lf 1008908577555300376) (lf 4228112407) (lf 4228112407)) (node (lf 4094009373) (lf 8855419039062914973748) (lf 4094009373) (lf 4094009373)) (node (lf 15101305051) (lf 972859989864153110) (lf 15101305051) (lf 15101305051)) (lf 3473693))) (node (node (node (lf 1237127) (lf 3490139) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 9150503880653881835548) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564237449) (lf 9150593969139103825978) (lf 14564237449) (lf 14564237449)) (lf 1099008066820260004)) (node (node (lf 14026940557) (lf 119855827861528) (lf 14026940557) (lf 14026940557)) (node (lf 11068316686594672508940) (lf 9150593959243499175976) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 62128917192781) (lf 9150612001129799385178) (lf 62128917192781) (lf 62128917192781)) (lf 62129454063665)) (node (node (lf 48930482233353) (lf 1053928081825431576) (lf 48930482233353) (lf 48930482233353)) (node (lf 134152566636692) (lf 9150566939844758159404) (lf 134152566636692) (lf 134152566636692)) (node (lf 122609976631495) (lf 7305577262904345001996) (lf 122609976631495) (lf 122609976631495)) (lf 2097342)) (node (node (lf 53328528777241) (lf 1035944469373550616) (lf 53328528777241) (lf 53328528777241)) (node (lf 499761) (lf 8264979114614571089974) (lf 499761) (lf 499761)) (node (lf 12913153249393756454942) (lf 792721502729797664) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260715))) (node (node (node (lf 614411) (lf 3539301) (lf 614411) (lf 614411)) (node (lf 57727649128487) (lf 9150620974244193681436) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410282221763) (lf 9150548943038434689100) (lf 120410282221763) (lf 120410282221763)) (lf 66527500755045)) (node (node (lf 14161207443) (lf 1026919677798285319) (lf 14161207443) (lf 14161207443)) (node (lf 4228259887) (lf 8412526040109193527340) (lf 4228259887) (lf 4228259887)) (node (lf 16175079633) (lf 9150666049822886068324) (lf 16175079633) (lf 16175079633)) (lf 974931)) (node (node (lf 120409073901723) (lf 954857684640038936) (lf 120409073901723) (lf 120409073901723)) (node (lf 450601) (lf 8486322028001467220020) (lf 450601) (lf 450601)) (node (lf 66526963769429) (lf 738667311682322444) (lf 66526963769429) (lf 66526963769429)) (lf 3350935)) (node (node (lf 2886000675) (lf 1053965465221333016) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 8634031089679745056822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967038111) (lf 972868785957175334) (lf 14967038111) (lf 14967038111)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1080989262411497496) (lf 15235080355) (lf 15235080355)) (node (lf 55530505150469) (lf 8634040096878999814198) (lf 55530505150469) (lf 55530505150469)) (node (lf 53332689952801) (lf 7305793455477668479024) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 95118293082253) (lf 3359083) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727649128485) (lf 7822194198753371848744) (lf 57727649128485) (lf 57727649128485)) (node (lf 981897982156300482) (lf 8855464088253328293964) (lf 981897982156300482) (lf 981897982156300482)) (lf 66528037642341)) (node (node (lf 46731190509587) (lf 1116991672695062580) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243495) (lf 6863008545114027376684) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1103463281961631756) (lf 1728595) (lf 1728595)) (lf 679987)) (node (node (lf 981886983818403986) (lf 1116987273641295896) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 434201) (lf 8486340042399976734772) (lf 434201) (lf 434201)) (node (lf 123709622509781) (lf 792710507210866700) (lf 123709622509781) (lf 123709622509781)) (lf 3260681))) (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 8633850931400998748188) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377247941) (lf 9150611981338590085174) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746396616225063072) (lf 972888577166475338) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 385055) (lf 3506545) (lf 385055) (lf 385055)) (node (lf 96768365985928) (lf 8264979106917989695528) (lf 96768365985928) (lf 96768365985928)) (node (lf 114912724033677) (lf 8634058127770183745620) (lf 114912724033677) (lf 114912724033677)) (lf 129207851638955)) (node (node (lf 954862087049461892) (lf 1035944469373550603) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 62125695639569) (lf 8633913990591875072044) (lf 62125695639569) (lf 62125695639569)) (node (lf 1744981) (lf 87969185464352) (lf 1744981) (lf 1744981)) (lf 8121147479)) (node (node (lf 990879889489084556) (lf 963870381587218456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12550750362) (lf 8855392017465150701620) (lf 12550750362) (lf 12550750362)) (node (lf 122610379350219) (lf 7305703369191469744150) (lf 122610379350219) (lf 122610379350219)) (lf 3277079))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 9150404801462079504412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 8855392020763685584954) (lf 15503909063) (lf 15503909063)) (lf 1876069)) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 1053944578930204834) (lf 8855392010868080934952) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449731143) (lf 9150593984532266614870) (lf 7449731143) (lf 7449731143)) (lf 8855504637150434525356)) (node (node (lf 963870386419851398) (lf 1117021359509012586) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3959857203) (lf 8855392013067104190508) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 792708308187611144) (lf 52232775721031) (lf 52232775721031)) (lf 1007675)) (node (node (lf 12819112095) (lf 981896874993221656) (lf 12819112095) (lf 12819112095)) (node (lf 11732412989545260630046) (lf 8634103146174271488052) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305037) (lf 7674566195271317061658) (lf 15101305037) (lf 15101305037)) (lf 3195173))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6715398561535624495238) (lf 8486484144393913319452) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118760544960648) (lf 8634112156672061128762) (lf 118760544960648) (lf 118760544960648)) (lf 61029942616135)) (node (node (lf 14027071633) (lf 810733703893778460) (lf 14027071633) (lf 14027071633)) (node (lf 130303739125925) (lf 9150620980841263448104) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448525) (lf 8486529217773582450784) (lf 14027448525) (lf 14027448525)) (lf 140753663525072)) (node (node (lf 50031738724379) (lf 954855485616750616) (lf 50031738724379) (lf 50031738724379)) (node (lf 7986470967) (lf 9150611975841031946284) (lf 7986470967) (lf 7986470967)) (node (lf 999917878962176150) (lf 666609717644263436) (lf 999917878962176150) (lf 999917878962176150)) (lf 2105585)) (node (node (lf 123705863954589) (lf 1026938369496236056) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033730115) (lf 8043699250522946633782) (lf 5033730115) (lf 5033730115)) (node (lf 15101321435) (lf 909815093041643552) (lf 15101321435) (lf 15101321435)) (lf 3522861)))) (node (node (node (node (lf 286731) (lf 3178821) (lf 286731) (lf 286731)) (node (lf 55528357404707) (lf 1080992560946429976) (lf 55528357404707) (lf 55528357404707)) (node (lf 11953940565910645915652) (lf 8486484158687564480566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1585320401457250336) (lf 891809490222497840) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112710479093893) (lf 3506539) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670217) (lf 8412490009113151242280) (lf 3288670217) (lf 3288670217)) (node (lf 1679437) (lf 9150621000632472748108) (lf 1679437) (lf 1679437)) (lf 13282196226605860044900)) (node (node (lf 46732801187861) (lf 1008906381149601846) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 8043600165833586163756) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 76974069186572) (lf 5839151171) (lf 5839151171)) (lf 1859795)) (node (node (lf 33537319477269) (lf 954862082686615576) (lf 33537319477269) (lf 33537319477269)) (node (lf 991273) (lf 7896125296833490157620) (lf 991273) (lf 991273)) (node (lf 16711885015) (lf 972858890352525332) (lf 16711885015) (lf 16711885015)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 6862999529118679597084) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 9150639002936354357302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7181492323)) (node (node (lf 1187975) (lf 3506547) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 7822338313941447966760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 8634085149367948017748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1062978719843958954)) (node (node (lf 47832447000599) (lf 1035945568885194763) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 7896125292435443646508) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308434414017740820) (lf 5460866824533992112136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7986667575)) (node (node (lf 2214846491) (lf 1035927976698888216) (lf 2214846491) (lf 2214846491)) (node (lf 4094124077) (lf 8486466143189543338036) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 7453367393773962166294) (lf 122610245001371) (lf 122610245001371)) (lf 3162395))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 8412553052910864777244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564253893) (lf 9150548933142830039098) (lf 14564253893) (lf 14564253893)) (lf 13134604253569890156580)) (node (node (lf 5435957257) (lf 3539325) (lf 5435957257) (lf 5435957257)) (node (lf 33538393350187) (lf 9150548923247225389096) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966989007) (lf 9150621006130030886998) (lf 14966989007) (lf 14966989007)) (lf 110620845065368920025317422)) (node (node (lf 48930482233367) (lf 819740897712504856) (lf 48930482233367) (lf 48930482233367)) (node (lf 1482805) (lf 8855401020266358947884) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 5903624713299868942348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105581)) (node (node (lf 14966579355) (lf 1053954470104891416) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 9150620987438333214772) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 7674638252865355120666) (lf 14832738461) (lf 14832738461)) (lf 3227943))) (node (node (node (lf 9731907717) (lf 3514795) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 8634085118581622439964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 9150666026733141884986) (lf 58829979623499) (lf 58829979623499)) (lf 127008828350631)) (node (node (lf 1543675923) (lf 810742494416699399) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907620) (lf 6715425585324827770924) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948559) (lf 9150621011627589025888) (lf 16174948559) (lf 16174948559)) (lf 140753663295664)) (node (node (lf 87421711769747) (lf 1035920280117379096) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465886920854) (lf 9150666019036560490540) (lf 104465886920854) (lf 104465886920854)) (node (lf 1777753) (lf 7674521151578461880332) (lf 1777753) (lf 1777753)) (lf 17248952545)) (node (node (lf 123156108132508) (lf 1117010363385823256) (lf 123156108132508) (lf 123156108132508)) (node (lf 14161584323) (lf 8855355989767643299894) (lf 14161584323) (lf 14161584323)) (node (lf 15101321375) (lf 87968313049120) (lf 15101321375) (lf 15101321375)) (lf 3309873)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 9150341751067296202780) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 8412724203990356328502) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 909823889134665776) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 918820095555379332) (lf 3260783) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121824421) (lf 8486313014205142695976) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 8412679184486756958292) (lf 44535388872717) (lf 44535388872717)) (lf 13282196226605860028456)) (node (node (lf 117110136283283) (lf 1080963973643681803) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 8633895976193365557292) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 972859990736568342) (lf 14295916739) (lf 14295916739)) (lf 958565)) (node (node (lf 88521223397525) (lf 1026919677798285336) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 8633995059783214399540) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 6493974572352735019030) (lf 16711950553) (lf 16711950553)) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 8264952078723155656732) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504384708614) (lf 8412634134196832010298) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15369789635)) (node (node (lf 1302663) (lf 3424633) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 8633995053186144632872) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 8634112170965712289876) (lf 5436465227) (lf 5436465227)) (lf 15906726093)) (node (node (lf 84023517546408279848181766) (lf 1117012563415990362) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030800529) (lf 8855355984270085161004) (lf 132503030800529) (lf 132503030800529)) (node (lf 117112149942421) (lf 7969669054559328321544) (lf 117112149942421) (lf 117112149942421)) (lf 13872496543863466164312)) (node (node (lf 2080595991) (lf 954865381221548056) (lf 2080595991) (lf 2080595991)) (node (lf 499741) (lf 8265123228703135580212) (lf 499741) (lf 499741)) (node (lf 999920078253801626) (lf 891795196571336726) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375389))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 8412634117704157593628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253833) (lf 9150566947541339553850) (lf 14564253833) (lf 14564253833)) (lf 125909316706469)) (node (node (lf 9731940489) (lf 94567060045848) (lf 9731940489) (lf 9731940489)) (node (lf 33538393350181) (lf 9150566937645734903848) (lf 33538393350181) (lf 33538393350181)) (node (lf 999913480378728646) (lf 8634085152666482901082) (lf 999913480378728646) (lf 999913480378728646)) (lf 62129856913489)) (node (node (lf 2214797333) (lf 1008892084880637976) (lf 2214797333) (lf 2214797333)) (node (lf 3557072917) (lf 8486484153190006341676) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881991) (lf 6493920523659648335884) (lf 122610110881991) (lf 122610110881991)) (lf 140753864851676)) (node (node (lf 1318945) (lf 981901273039798296) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 7527109351664846848054) (lf 516145) (lf 516145)) (node (lf 53332690034767) (lf 7453277327278972731424) (lf 53332690034767) (lf 53332690034767)) (lf 3162411))) (node (node (node (lf 106507) (lf 3424613) (lf 106507) (lf 106507)) (node (lf 57727112241189) (lf 9150611967044938924060) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 8855392030659290234956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15503769766)) (node (node (lf 10403094675) (lf 1035922479140667403) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 7896017206044386557996) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 8855473108646722584676) (lf 132506252353741) (lf 132506252353741)) (lf 958547)) (node (node (lf 120407060603027) (lf 810742494416699416) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465886920854) (lf 8043600170231632674868) (lf 104465886920854) (lf 104465886920854)) (node (lf 66526963769431) (lf 7674566187574735667212) (lf 66526963769431) (lf 66526963769431)) (lf 3252619)) (node (node (lf 2617548835) (lf 1117012562409111576) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 8265096208204882935862) (lf 15235342531) (lf 15235342531)) (node (lf 14967070927) (lf 792723701350400036) (lf 14967070927) (lf 14967070927)) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 7527046286976412385308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931077) (lf 9150593966940080570422) (lf 13758931077) (lf 13758931077)) (node (lf 8302034753247350751392) (lf 972885278631592004) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (node (lf 792726454291169416) (lf 8412535045109425029160) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1495239061920055308) (lf 9150548947436481200212) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 13355992209000575549482)) (node (node (lf 117110136283269) (lf 1035940071326973963) (lf 117110136283269) (lf 117110136283269)) (node (lf 62125695672361) (lf 7822257251347178405932) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 792721503602212896) (lf 14430134419) (lf 14430134419)) (lf 2007269)) (node (node (lf 88521223348365) (lf 1116991671687872536) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178115550791936065562) (lf 8265096207105371308084) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002698) (lf 720658410730946582) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277077))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 7527091322972686172188) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430036163) (lf 7896161328929044070458) (lf 14430036163) (lf 14430036163)) (lf 15504007331)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 8043735271623384268840) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 9150666041026793046100) (lf 5302214727) (lf 5302214727)) (lf 16175177901)) (node (node (lf 118209782210711) (lf 1035953265466703883) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026328720) (lf 8265096202707324796972) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002017000365523092) (lf 6125057697579801018376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712106200)) (node (node (lf 6375596055) (lf 1026922976333217816) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 9150566944242804670516) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 82470754910230) (lf 14832853205) (lf 14832853205)) (lf 3490077))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 8486457122796149047324) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564335753) (lf 8486529196882861523002) (lf 14564335753) (lf 14564335753)) (lf 1099004218327990436)) (node (node (lf 10805715081) (lf 123154362794008) (lf 10805715081) (lf 10805715081)) (node (lf 11068316684945203691532) (lf 8486529186987256873000) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62128917192721) (lf 9150621008329054142554) (lf 62128917192721) (lf 62128917192721)) (lf 1657386792662138960)) (node (node (lf 5972959257) (lf 1116978477548142616) (lf 5972959257) (lf 5972959257)) (node (lf 1499191) (lf 8486511174787770613804) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 7453151215494289850380) (lf 122609976631447) (lf 122609976631447)) (lf 17181687998)) (node (node (lf 53328528777233) (lf 1053958868151468056) (lf 53328528777233) (lf 53328528777233)) (node (lf 401441) (lf 8412553067204515938358) (lf 401441) (lf 401441)) (node (lf 12913153249393488019486) (lf 7674728328156437577760) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326251))) (node (node (node (lf 1155085) (lf 3178857) (lf 1155085) (lf 1155085)) (node (lf 2751782921) (lf 9150638988642703196188) (lf 2751782921) (lf 2751782921)) (node (lf 129206375243971) (lf 9150566957436944203852) (lf 129206375243971) (lf 129206375243971)) (lf 57731273498665)) (node (node (lf 14161240211) (lf 1026919677798285323) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 8486313016404165951532) (lf 7449485359) (lf 7449485359)) (node (lf 15101206673) (lf 9150639029324633423974) (lf 15101206673) (lf 15101206673)) (lf 1007715)) (node (node (lf 120409073868947) (lf 963864884028997656) (lf 120409073868947) (lf 120409073868947)) (node (lf 450585) (lf 8633895980591412068404) (lf 450585) (lf 450585)) (node (lf 53332287332377) (lf 7969759128750899150860) (lf 53332287332377) (lf 53332287332377)) (lf 3482023)) (node (node (lf 11208532131) (lf 1080987063388209176) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8855392018564662329398) (lf 1613893) (lf 1613893)) (node (lf 8265145767599913156766) (lf 7305703380186586021930) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162431))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1117018059967332376) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021381) (lf 9150548930943806783542) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332287299617) (lf 7674728336952530599984) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112710479126669) (lf 3391851) (lf 112710479126669) (lf 112710479126669)) (node (lf 2751766537) (lf 7895981175048344272936) (lf 2751766537) (lf 2751766537)) (node (lf 1053955576194228418) (lf 9150611993433217990732) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 62129454227497)) (node (node (lf 29139004497941) (lf 1116991671687872523) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 7527091331768779194412) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 666609718919331852) (lf 5839167571) (lf 5839167571)) (lf 111830139851395718072385586)) (node (node (lf 981886983952621714) (lf 819754091852234776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 991285) (lf 8633913994989921583156) (lf 991285) (lf 991285)) (node (lf 14564384981) (lf 7674737324360576057356) (lf 14564384981) (lf 14564384981)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 8855211860285916020764) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289221) (lf 8855473083357955145782) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 118754638626904) (lf 1859683) (lf 1859683))) (node (node (lf 647199) (lf 3359091) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 8412553059507934543912) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 9150566961834990714964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 129758144512202)) (node (node (lf 954862087519248516) (lf 1053958870097805396) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 91882494582086001678942224) (lf 8855274919476792344620) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 87969185513504) (lf 48933972254741) (lf 48933972254741)) (lf 8121147447)) (node (node (lf 990878240020267148) (lf 981884780365135896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 104466155389082) (lf 9150539922645040398388) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610379350171) (lf 7674638250666331865110) (lf 122610379350171) (lf 122610379350171)) (lf 3293463))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 7527109337371195686940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 9150539925943575281722) (lf 127008023044291) (lf 127008023044291)) (lf 57731139018789)) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 1053944579064422562) (lf 9150539916047970631720) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449862223) (lf 8486529212276024311894) (lf 7449862223) (lf 7449862223)) (lf 62129856929895)) (node (node (lf 1677910037) (lf 1117024658043895920) (lf 1677910037) (lf 1677910037)) (node (lf 3959873587) (lf 9150539918246993887276) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 972852293282758664) (lf 52232775720983) (lf 52232775720983)) (lf 1007677)) (node (node (lf 14966595743) (lf 1008918473160097816) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 9150611980239078457396) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101304989) (lf 7969714100451206758426) (lf 15101304989) (lf 15101304989)) (lf 3309861))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486285992611741450374) (lf 9150566931048665137180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118761216065672) (lf 8855473085556978401338) (lf 118761216065672) (lf 118761216065672)) (lf 61029942616103)) (node (node (lf 14027202705) (lf 1035913683047514123) (lf 14027202705) (lf 14027202705)) (node (lf 97318390243469) (lf 8855491090059883266088) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 9150612004428334268512) (lf 123709085573325) (lf 123709085573325)) (lf 140753663525040)) (node (node (lf 85231410240267290920763402) (lf 981877083783626776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691307031) (lf 9150620983040286703660) (lf 3691307031) (lf 3691307031)) (node (lf 972895731106496662) (lf 666609718046916620) (lf 972895731106496662) (lf 972895731106496662)) (lf 2105569)) (node (node (lf 123705863938193) (lf 1035945568885194776) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 8265060179407863906358) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195679) (lf 936836690403262496) (lf 123710025195679) (lf 123710025195679)) (lf 3178801)))) (node (node (node (node (lf 548875) (lf 3195205) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 1117021358502264856) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758931139) (lf 8634058111277509328950) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401054597152) (lf 891809490625151024) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 112711552835717) (lf 3539307) (lf 112711552835717) (lf 112711552835717)) (node (lf 7046832169) (lf 8486276985408123666472) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921925) (lf 9150639015030982262860) (lf 44535388921925) (lf 44535388921925)) (lf 13282160193960349040680)) (node (node (lf 83417800140907063963435012) (lf 1035927976698888199) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 8264961094718503436332) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 720658411603361814) (lf 5839151123) (lf 5839151123)) (lf 16376414418)) (node (node (lf 10478020867438799962132) (lf 963869282075574296) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 991257) (lf 8265060178308352278580) (lf 991257) (lf 991257)) (node (lf 15101272277) (lf 7674539171474529533974) (lf 15101272277) (lf 15101272277)) (lf 3326221))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 7527082315773431414812) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 9150666024534118629430) (lf 1630279) (lf 1630279)) (lf 7181459491)) (node (node (lf 1302673) (lf 3539315) (lf 1302673) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 7896125290236420390952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 8855446078252865290324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 129207784521898)) (node (node (lf 84022336846697872777953286) (lf 1080981567373705302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318390276241) (lf 8043699245025388494892) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308436063486509076) (lf 5534689829625983565832) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2039929)) (node (node (lf 2214846487) (lf 1053942375476805656) (lf 2214846487) (lf 2214846487)) (node (lf 4094124061) (lf 8634040095779488186420) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 7674728322658879438870) (lf 120410684874907) (lf 120410684874907)) (lf 3195163))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 8633913981795782049820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277897) (lf 8265123232001670463546) (lf 13356277897) (lf 13356277897)) (lf 13134604255219358924836)) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 8265123222106065813544) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 9150639020528540401750) (lf 13893198023) (lf 13893198023)) (lf 13503521126143398363182)) (node (node (lf 1677910025) (lf 837755296490422296) (lf 1677910025) (lf 1677910025)) (node (lf 3557187621) (lf 9150548925446248644652) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038939215151126) (lf 6051198665889813790732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105565)) (node (node (lf 12819095703) (lf 1080976068271767576) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 8855491096656953032756) (lf 12819292335) (lf 12819292335)) (node (lf 8265136760400524181660) (lf 7969732118148251156512) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260711))) (node (node (node (lf 11342520453) (lf 3539297) (lf 11342520453) (lf 11342520453)) (node (lf 1384489) (lf 9150593952646429409308) (lf 1384489) (lf 1384489)) (node (lf 58829979639883) (lf 8043735291414593568844) (lf 58829979639883) (lf 58829979639883)) (lf 15503999174)) (node (node (lf 3422724115) (lf 810742494416699403) (lf 3422724115) (lf 3422724115)) (node (lf 1062946280693907596) (lf 6862999537914772619308) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206733) (lf 9150639026026098540640) (lf 15101206733) (lf 15101206733)) (lf 1153054011597390000)) (node (node (lf 102815008792731) (lf 1053934678895296536) (lf 102815008792731) (lf 102815008792731)) (node (lf 12752183462) (lf 7527091336166825705524) (lf 12752183462) (lf 12752183462)) (node (lf 53332287348821) (lf 675616916899020812) (lf 53332287348821) (lf 53332287348821)) (lf 3162371)) (node (node (lf 123156108132496) (lf 1008926169741606936) (lf 123156108132496) (lf 123156108132496)) (node (lf 15235326147) (lf 9150503894947532996662) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 747687705076613156) (lf 122610245099727) (lf 122610245099727)) (lf 3326257)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 6641602571436743295004) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907840311491) (lf 8486511180285328752694) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 972874283515314224) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92919941079177) (lf 8855247895680004816936) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495239061920104516) (lf 8486466160781729382484) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1925227)) (node (node (lf 99516339626117) (lf 1116992772206690358) (lf 99516339626117) (lf 99516339626117)) (node (lf 1450033) (lf 8855256905078282829868) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 972859991139221526) (lf 14295916691) (lf 14295916691)) (lf 958549)) (node (node (lf 88521223397517) (lf 1035926877187244056) (lf 88521223397517) (lf 88521223397517)) (node (lf 32439015923739) (lf 8855355988668131672116) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454570708) (lf 7305631311597431685142) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260687))) (node (node (node (lf 4630683653) (lf 3244369) (lf 4630683653) (lf 4630683653)) (node (lf 125905424130181) (lf 8486313007608072929308) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504854511622) (lf 8633995063081749282874) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 15369789603)) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 8855355982071061905448) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 9150621005030519259220) (lf 5436465223) (lf 5436465223)) (lf 15906726061)) (node (node (lf 84023517546408279781031942) (lf 1035951066443415563) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 797232803100295312) (lf 9150503889449974857772) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002018649834406084) (lf 675614717875765256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140754200461528)) (node (node (lf 4228112411) (lf 963872580610506776) (lf 4228112411) (lf 4228112411)) (node (lf 4094074925) (lf 8486484157588052852788) (lf 4094074925) (lf 4094074925)) (node (lf 990912328639266970) (lf 936831192845123606) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391773))) (node (node (node (lf 581639) (lf 3440987) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 8486421093999130017820) (lf 100616656707747) (lf 100616656707747)) (node (lf 14564335813) (lf 8412724206189379584058) (lf 14564335813) (lf 14564335813)) (lf 130307497435301)) (node (node (lf 10805715085) (lf 100064618266648) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 8412724196293774934056) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 8855446081551400173658) (lf 1712209) (lf 1712209)) (lf 62129856913457)) (node (node (lf 1677893641) (lf 1026906483658555416) (lf 1677893641) (lf 1677893641)) (node (lf 16376045732) (lf 8634058105779951190060) (lf 16376045732) (lf 16376045732)) (node (lf 122610110881943) (lf 7010429357724455305228) (lf 122610110881943) (lf 122610110881943)) (lf 17248805055)) (node (node (lf 6509830175) (lf 1008922871206674456) (lf 6509830175) (lf 6509830175)) (node (lf 516129) (lf 7822257256844736544822) (lf 516129) (lf 516129)) (node (lf 53332690034719) (lf 7674638256163890004000) (lf 53332690034719) (lf 53332690034719)) (lf 3195179))) (node (node (node (lf 221195) (lf 3457381) (lf 221195) (lf 221195)) (node (lf 3288670247) (lf 8634112140179386712092) (lf 3288670247) (lf 3288670247)) (node (lf 120410416455883) (lf 9150539935839179931724) (lf 120410416455883) (lf 120410416455883)) (lf 127008761233574)) (node (node (lf 14161191059) (lf 1116987274648551468) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 8043591158634331406380) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 9150621013826612281444) (lf 123709085556881) (lf 123709085556881)) (lf 1007735)) (node (node (lf 120409073885339) (lf 819749693805658136) (lf 120409073885339) (lf 120409073885339)) (node (lf 450613) (lf 8264961099116549947444) (lf 450613) (lf 450613)) (node (lf 53332287348761) (lf 7969714092754625363980) (lf 53332287348761) (lf 53332287348761)) (lf 3260675)) (node (node (lf 2885984291) (lf 1026943867054456856) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 8412670160794827784246) (lf 14161633475) (lf 14161633475)) (node (lf 14967070879) (lf 972867686445547556) (lf 14967070879) (lf 14967070879)) (lf 3473723)))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 7822194192156302082076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369674949) (lf 8486529194683838267446) (lf 15369674949) (lf 15369674949)) (node (lf 9445746397716005191840) (lf 7674755370644922777670) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 385041) (lf 3441009) (lf 385041) (lf 385041)) (node (lf 96768366002340) (lf 9150404808059149271080) (lf 96768366002340) (lf 96768366002340)) (node (lf 114912724082885) (lf 8265123246295321624660) (lf 114912724082885) (lf 114912724082885)) (lf 13355992207350703931434)) (node (node (lf 810733704834072708) (lf 1117004866834595916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7583703085) (lf 8264979109117012951084) (lf 7583703085) (lf 7583703085)) (node (lf 14698569923) (lf 936836691678330912) (lf 14698569923) (lf 14698569923)) (lf 2007253)) (node (node (lf 121506572181645) (lf 837769590141796376) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015911211163) (lf 8412670159695316156468) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844703002650) (lf 720658411133599766) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162391))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 7822239228152575868956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503777987) (lf 8043735281518988918842) (lf 15503777987) (lf 15503777987)) (lf 15772442819)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 8265096200508301541416) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989323) (lf 9150566962934502342742) (lf 6375989323) (lf 6375989323)) (lf 15906676941)) (node (node (lf 819742003734659206) (lf 1053968763756265483) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1080961229026295952) (lf 8412670155297269645356) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9003002018649834291348) (lf 738665112659066888) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140754200461528)) (node (node (lf 6375858207) (lf 1053944574500093976) (lf 6375858207) (lf 6375858207)) (node (lf 4228341815) (lf 8634085131775761973300) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 6272613645666841002010) (lf 14832853197) (lf 14832853197)) (lf 3522845))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 8634031075386093895708) (lf 127005875314855) (lf 127005875314855)) (node (lf 118761216065732) (lf 8634103149472806371386) (lf 118761216065732) (lf 118761216065732)) (lf 9003074083391570215076)) (node (node (lf 11879456905) (lf 126450682494987) (lf 11879456905) (lf 11879456905)) (node (lf 11068316686594672459788) (lf 8855464068462118993960) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12396644407632502292496) (lf 8855491117547673960538) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1657386792662138928)) (node (node (lf 5972893705) (lf 810740295393411096) (lf 5972893705) (lf 5972893705)) (node (lf 4228309043) (lf 8634085127377715462188) (lf 4228309043) (lf 4228309043)) (node (lf 118211661586583) (lf 7674512144379207122956) (lf 118211661586583) (lf 118211661586583)) (lf 17181687998)) (node (node (lf 6509830173) (lf 1080980466318344216) (lf 6509830173) (lf 6509830173)) (node (lf 1441185969645944864) (lf 9150422830154240180278) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 12913148743045081579550) (lf 891800694532128800) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375405))) (node (node (node (lf 42334217805837) (lf 3228009) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766631) (lf 9150666010240467468316) (lf 7046766631) (lf 7046766631)) (node (lf 129207314784459) (lf 8486511192379956658252) (lf 129207314784459) (lf 129207314784459)) (lf 66528037642343)) (node (node (lf 945840594210685075) (lf 1035926877187244043) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3154468903) (lf 8633886968994110799916) (lf 3154468903) (lf 3154468903)) (node (lf 16174948497) (lf 9150666050922397696102) (lf 16174948497) (lf 16174948497)) (lf 1007699)) (node (node (lf 837756402579759250) (lf 1008900880973791256) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 991287) (lf 8855256909476329340980) (lf 991287) (lf 991287)) (node (lf 66526426865689) (lf 765688909446594572) (lf 66526426865689) (lf 66526426865689)) (lf 3514795)) (node (node (lf 11476967587) (lf 1117015860944044056) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128323) (lf 9150539923744552026166) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843297) (lf 792726999885283370) (lf 1843297) (lf 1843297)) (lf 3244351))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 548869) (lf 548869)) (node (lf 1017906985415508131) (lf 1080990361923141656) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 11953868503918561476612) (lf 8265123229802647207990) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1585320401457315920) (lf 7453376415266868084784) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112711552868493) (lf 3441003) (lf 112711552868493) (lf 112711552868493)) (node (lf 7046766629) (lf 8043555127638289121320) (lf 7046766629) (lf 7046766629)) (node (lf 1053962173398221003) (lf 8634112166567665778764) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 66527500738601)) (node (node (lf 46731190542357) (lf 954863185621057590) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 7822239236948668891180) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 720652914045222924) (lf 6107603027) (lf 6107603027)) (lf 2007267)) (node (node (lf 1286173) (lf 837768490630152216) (lf 1286173) (lf 1286173)) (node (lf 8120606745) (lf 9150422829054728552500) (lf 8120606745) (lf 8120606745)) (node (lf 15101272279) (lf 5903633724897170210836) (lf 15101272279) (lf 15101272279)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3391821) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 9150359765465805717532) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 9150620988537844842550) (lf 125907840311429) (lf 125907840311429)) (lf 6913040483)) (node (node (lf 647215) (lf 3391859) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 8855274917277769089064) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 8412724220483030745172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 129758144512170)) (node (node (lf 1237015) (lf 1080980467862077524) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 9150422824656682041388) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308436063486623812) (lf 909823889604427824) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7986798679)) (node (node (lf 990879889489035404) (lf 1008906378532012056) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 499771) (lf 8265105214304626065460) (lf 499771) (lf 499771)) (node (lf 122610245066955) (lf 792716004769005590) (lf 122610245066955) (lf 122610245066955)) (lf 3326231))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855876) (lf 7822257242551085383708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 8043744288718243676218) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13134604255219359170628)) (node (node (lf 2214731785) (lf 3473789) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 8265105207707556298792) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 9150611998930776129622) (lf 14027448523) (lf 14027448523)) (lf 62129856897071)) (node (node (lf 18143619768329) (lf 756690501989793816) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840803) (lf 8043744281021662281772) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 5534689831825006821388) (lf 48934106488855) (lf 48934106488855)) (lf 208915397509180)) (node (node (lf 10671579287) (lf 1026932871938015256) (lf 10671579287) (lf 10671579287)) (node (lf 12819325111) (lf 8634112153373526245428) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 720660609754202138) (lf 14832804045) (lf 14832804045)) (lf 3162407))) (node (node (node (lf 9740061028098481635332) (lf 3473761) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486322021408760414342) (lf 8412724189696705167388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118761216049288) (lf 9150620990736868098106) (lf 118761216049288) (lf 118761216049288)) (lf 57731273252903)) (node (node (lf 7674638256168252833928) (lf 1035920280117379083) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130303739076749) (lf 9150638995239772962856) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595533) (lf 8634112177562782056544) (lf 132505178595533) (lf 132505178595533)) (lf 132506990543024)) (node (node (lf 85232590831888008332066826) (lf 1008898681950502936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 8855491092258906521644) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917878962077846) (lf 7231799293808627335180) (lf 999917878962077846) (lf 999917878962077846)) (lf 17249018097)) (node (node (lf 88521290514576) (lf 1053959967663112216) (lf 88521290514576) (lf 88521290514576)) (node (lf 13356277955) (lf 8486421108292781178934) (lf 13356277955) (lf 13356277955)) (node (lf 15101321431) (lf 936836690805915680) (lf 15101321431) (lf 15101321431)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 1117024657037197336) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295802051) (lf 8855419040162426601526) (lf 14295802051) (lf 14295802051)) (node (lf 123710025212113) (lf 7674755358550294872112) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552966797) (lf 3162479) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 8633850937998068514856) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921869) (lf 9150666036628746534988) (lf 44535388921869) (lf 44535388921869)) (lf 13282196222757368004648)) (node (node (lf 99516339626131) (lf 1035927976698888203) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 8412535047308448284716) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 720658412006014998) (lf 14430150867) (lf 14430150867)) (lf 2007157)) (node (node (lf 10478020867438799962124) (lf 981883680853491736) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8120508441) (lf 8412634130898297126964) (lf 8120508441) (lf 8120508441)) (node (lf 136904298930389) (lf 693636812966674454) (lf 136904298930389) (lf 136904298930389)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3539277) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 7822230220953321111580) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027664488512300269574) (lf 7822338323837052616762) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15504023779)) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 8043699242826365239336) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 9150593983432754987092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175177963)) (node (node (lf 84023517438318590189256710) (lf 1117010364392734806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833321) (lf 8265060173910305767468) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311307530389) (lf 5903624711100845686792) (lf 119311307530389) (lf 119311307530389)) (lf 8121147481)) (node (node (lf 4228128799) (lf 1080963973643681816) (lf 4228128799) (lf 4228128799)) (node (lf 499765) (lf 8855401024664405458996) (lf 499765) (lf 499765)) (node (lf 999920078253867210) (lf 882787997316579350) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244315))) (node (node (node (lf 73735) (lf 3342681) (lf 73735) (lf 73735)) (node (lf 88859811120682653817520134) (lf 8855274910680699322396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335815) (lf 8412697184591615311930) (lf 14564335815) (lf 14564335815)) (lf 130307497681093)) (node (node (lf 5436088337) (lf 126452897726475) (lf 5436088337) (lf 5436088337)) (node (lf 33538124898341) (lf 8634058103580927934504) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966972619) (lf 9150666042126304673878) (lf 14966972619) (lf 14966972619)) (lf 13503516619794991923246)) (node (node (lf 48929945346057) (lf 918820090991050776) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557187605) (lf 8265123224305089069100) (lf 3557187605) (lf 3557187605)) (node (lf 103367511405016791359471638) (lf 6124985642184786214924) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2007277)) (node (node (lf 14966579351) (lf 1117004865827602456) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 9150639001836842729524) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 7969759139746015428640) (lf 1826911) (lf 1826911)) (lf 3309863))) (node (node (node (lf 11342585993) (lf 3375461) (lf 11342585993) (lf 11342585993)) (node (lf 2751782949) (lf 8486529180390187106332) (lf 2751782949) (lf 2751782949)) (node (lf 99739700883462732043010058) (lf 8265096220299510841420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15503999142)) (node (node (lf 1812127763) (lf 819749699241558060) (lf 1812127763) (lf 1812127763)) (node (lf 1062944631225090188) (lf 7527082324569524437036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948557) (lf 9150666047623862812768) (lf 16174948557) (lf 16174948557)) (lf 974965)) (node (node (lf 120407194837147) (lf 1080956277062172696) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752183446) (lf 7822239241346715402292) (lf 12752183446) (lf 12752183446)) (node (lf 66526426882133) (lf 6272613637970259607564) (lf 66526426882133) (lf 66526426882133)) (lf 3187075)) (node (node (lf 123156108116112) (lf 1026940568519524376) (lf 123156108116112) (lf 123156108116112)) (node (lf 13624729795) (lf 7896161326730020814902) (lf 13624729795) (lf 13624729795)) (node (lf 14967070935) (lf 7969759141945038684196) (lf 14967070935) (lf 14967070935)) (lf 3277107)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 6715389547731715719196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295867589) (lf 8634085132875273601078) (lf 14295867589) (lf 14295867589)) (node (lf 123709622460577) (lf 7674737355146901635140) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 918828892453732493) (lf 3309935) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318121824393) (lf 9150395800859894513704) (lf 97318121824393) (lf 97318121824393)) (node (lf 1495239061920104460) (lf 8634040113371674230868) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 61030076604459)) (node (node (lf 117108525670533) (lf 1035930175722176523) (lf 117108525670533) (lf 117108525670533)) (node (lf 7583703087) (lf 9150404810258172526636) (lf 7583703087) (lf 7583703087)) (node (lf 14698602707) (lf 909811795379175450) (lf 14698602707) (lf 14698602707)) (lf 958517)) (node (node (lf 86322065875085) (lf 1053941275965161496) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665770) (lf 9150503893848021368884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 7674566193072293806102) (lf 1794139) (lf 1794139)) (lf 3293455))) (node (node (node (lf 4630814725) (lf 3293521) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 8633886960198017777692) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 8855355991966666555450) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15772475619)) (node (node (lf 1695879) (lf 3473785) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 9150503887250951602216) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 8855491114249139077204) (lf 6376005711) (lf 6376005711)) (lf 16175177957)) (node (node (lf 100615985488019) (lf 1117015861950873696) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961229026328744) (lf 7896161321232462676012) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9003002018649834406036) (lf 7969714090555602108424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17181909236)) (node (node (lf 6375596059) (lf 981886979388424216) (lf 6375596059) (lf 6375596059)) (node (lf 4094074909) (lf 8634058110177997701172) (lf 4094074909) (lf 4094074909)) (node (lf 999919527894007962) (lf 936831193247776790) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440925))) (node (node (node (lf 1122439) (lf 3473755) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 8855355975473992138780) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027366537) (lf 8855446063959214129210) (lf 14027366537) (lf 14027366537)) (lf 1099008066820260036)) (node (node (lf 11879456909) (lf 117656804573208) (lf 11879456909) (lf 11879456909)) (node (lf 11068316686594672508964) (lf 8486511172588747358248) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 62128917192783) (lf 9150593986731289870426) (lf 62128917192783) (lf 62128917192783)) (lf 62129856716849)) (node (node (lf 2214797321) (lf 1035913683047514136) (lf 2214797321) (lf 2214797321)) (node (lf 16376045716) (lf 8855419034664868462636) (lf 16376045716) (lf 16376045716)) (node (lf 119311441649815) (lf 7231790286609372577804) (lf 119311441649815) (lf 119311441649815)) (lf 2097374)) (node (node (lf 2214830105) (lf 1026937269984591896) (lf 2214830105) (lf 2214830105)) (node (lf 4228259873) (lf 8043618185729653817398) (lf 4228259873) (lf 4228259873)) (node (lf 53332690001951) (lf 7969786161343779700768) (lf 53332690001951) (lf 53332690001951)) (lf 3244331))) (node (node (node (lf 352267) (lf 3506533) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 8855473069064303984668) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 8855401037858544992332) (lf 129206509478091) (lf 129206509478091)) (lf 62129454243941)) (node (node (lf 10403111059) (lf 819754097288069172) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 8264952087519248678956) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 9150639028225121796196) (lf 132505178579089) (lf 132505178579089)) (lf 974947)) (node (node (lf 120407194820755) (lf 918828887084204056) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120623157) (lf 8412535051706494795828) (lf 8120623157) (lf 8120623157)) (node (lf 66526426882073) (lf 7969732107153134878732) (lf 66526426882073) (lf 66526426882073)) (lf 3318163)) (node (node (lf 3422855203) (lf 1035951066443415576) (lf 3422855203) (lf 3422855203)) (node (lf 15235375299) (lf 8486457137089800208438) (lf 15235375299) (lf 15235375299)) (node (lf 14967038159) (lf 792724800862027814) (lf 14967038159) (lf 14967038159)) (lf 3506491)))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 7895981168451274506268) (lf 95119098552483) (lf 95119098552483)) (node (lf 14295801989) (lf 8634103147273783115830) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397716005126304) (lf 909835983762571334) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (node (lf 92919873962120) (lf 7527109343968265453608) (lf 92919873962120) (lf 92919873962120)) (node (lf 121509793849541) (lf 8412697198885266473044) (lf 121509793849541) (lf 121509793849541)) (lf 130307900334251)) (node (node (lf 954848892909928580) (lf 981901276059746388) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 62125695672337) (lf 8412553061706957799468) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 972865488294707232) (lf 14698569875) (lf 14698569875)) (lf 2007221)) (node (node (lf 720662262378037388) (lf 918834384642424856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12752216234) (lf 8486457135990288580660) (lf 12752216234) (lf 12752216234)) (node (lf 12765696389844702937114) (lf 7969759134248457289750) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211543))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 8412535038512355262492) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430101703) (lf 8265096210403906191418) (lf 14430101703) (lf 14430101703)) (lf 15772442787)) (node (node (lf 927837191354318982) (lf 3375485) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 8486457129393218813992) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449731147) (lf 8412724221582542372950) (lf 7449731147) (lf 7449731147)) (lf 15906676909)) (node (node (lf 963857191810515078) (lf 1080990361923141643) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1080961228892078224) (lf 8486457131592242069548) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1761367) (lf 6494001586253917896712) (lf 1761367) (lf 1761367)) (lf 1007723)) (node (node (lf 10805829787) (lf 1116994970222805016) (lf 10805829787) (lf 10805829787)) (node (lf 4228341807) (lf 9150593965840568942644) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 6493974574551758274586) (lf 14832853149) (lf 14832853149)) (lf 3244321))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 9150539909450900865052) (lf 127005875298467) (lf 127005875298467)) (node (lf 972891882010476680) (lf 8855464078357723643962) (lf 972891882010476680) (lf 972891882010476680)) (lf 1099008066820014244)) (node (node (lf 14026940553) (lf 136347495104519) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292645) (lf 9150611973642008690728) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716465226540220432) (lf 9150639022727563657306) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1657386792661942320)) (node (node (lf 84628054144109948558278664) (lf 819747494782369816) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4228309031) (lf 9150593961442522431532) (lf 4228309031) (lf 4228309031)) (node (lf 122609976533143) (lf 7969660049559096819724) (lf 122609976533143) (lf 122609976533143)) (lf 1818814)) (node (node (lf 6509830169) (lf 1117009263874179096) (lf 6509830169) (lf 6509830169)) (node (lf 1597507) (lf 7822338321638029361206) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 7674755349754201849888) (lf 123710025195735) (lf 123710025195735)) (lf 3391789))) (node (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727112241161) (lf 6862963506918730334248) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416439491) (lf 9150593979034708475980) (lf 120410416439491) (lf 120410416439491)) (lf 62129454243881)) (node (node (lf 1220629) (lf 1080962875676033076) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 8855247897879028072492) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353681) (lf 9150666053121420951658) (lf 132506252353681) (lf 132506252353681)) (lf 811091)) (node (node (lf 981871590655615122) (lf 1026915279751708696) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120623129) (lf 9150404814656219037748) (lf 8120623129) (lf 8120623129)) (node (lf 66526963769369) (lf 7305703363693911605260) (lf 66526963769369) (lf 66526963769369)) (lf 3178761)) (node (node (lf 15235063971) (lf 1035953265466703896) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021443) (lf 8265105215404137693238) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018385) (lf 891806192090267690) (lf 53332690018385) (lf 53332690018385)) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p33026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174223480190ba200275cc3650f9d1f2e18181b507263ae41e187cb115e1ff2411c8031045395601e8e549ebf13bc25247ab91761eaa7aec02508553d6e0e58f4a9eb3008c0c24f578c02306a7aac1c1017d3d4e0fd82409ea3110c2b24f3586160cf23cac0531e6902a63ca80a89e9f03947a6c4c9017d3d2e0728f45899602fa3c4c78901011e8627c86228f37037405f4793912a1e6a3c7c04f0152013c3c78793117622bc3bf87a100c23d140964f498dae137a7a3c4f90dd93d16136835b04c53d0e408877e9e83013c03c87771dd93cfe06c80909e7b0f9478e4ec79d8e02a279dc2fd1d713ce6409881d917a207279bc309017d3cd61af82529e67013c054878f11761dfc03280051d753b6619880be808b0114049481581523b64097406381521e3c3c988bb115e1dfc40a8063000e10ba798c05b061602fa794c1b500ea3ca2797c5fd09b93cb602180989e570d9c3e74f2981de0d9c3f844f189e202fa791cf2309113c6606484bb1e313bb6259804f1dd93c9e02784309e4b02a43c788bb1062137a791c021017d3c86027800700c51e663cc80a89e3f013c0a3812e9e3b1a5c2394f1b8f0220d278cc28f0ee7013c3b94f178f1e02a2034c04f00d13c56054878f11761dfc0324ebb9d760932453c8c3114e1c12789c04f04e200b40304eb39d6601a2788c04f00c53b8e027802f00c53b4e30184e09d8702b405c86cd0da20cf23e7c04f1da621743e7824b001e00147614ed3809e1e143d28ee29d8f3b4c12847ff912a1ffa3b8c01501523b1c3b8480f915e203a40dc80310351e263c480a88f231e440544f0f815a0cd2786c0ef02590aa61c982a89e1714242e8859c9d5f016c7574f0986160cd23c6c83910061e32783c201061e0b1252eca5d132e2e840838a3694bb3c1c082810914b93c1e4ed810b12b13c1618582629e071d1c45888c311813b8605680b31dc13c0622185688efb1df44214eaf86163aba429c8c310a53bfe76d87d6916722d445947978f2e02a241ec8c310793bf612c836c9df703cc0c24eb181aa3ac2038c0db00e11de606987788fa722ec3e94ef983f219a41294eb5915e1f2a3c0c8af0f011fc602880a91db204d23f3c8cd0fe1185e071861703d91f563ea87e706491e2e45e878a9c8b3ad419248a58e0a1d1c72288a49def087c14e4eef80ee014c0fc8eef05561f2476bc8bd0fa93b4e76b87ca8f8f014c77747898f1e22ec3c44779807202423bbc81b01521de43cc476f8f8e1f3c3b787770efe20647694ef58f2602a23b9c0a90f1e1e4c3b787730efe2054769ced300c93bce45788149de31f3c42e88189ddf07e41264eed87ca10c2775c3e50a9210da774c31105893b9e0a68ece9dcb0144064828b029a02a43c787930ede1dcc3bf87a11dc70184001812c8fcf22f43f34ee1807601c276fc4c7017d3b7676c80a89dab3b540544edb915e1e8276cc7a11daf22bc3c94ed58f2a39ac09647eb8eee1faa769c00708613ac60cd8eb08f3b22ec3ce4ed180a200b406381471d9f0184759c0a91d661dfa3d8c8950f613afe75f87c69d9b06cc0964ecb91761f1a764c05700e11eb645e87ac902322ec4084ec7917a1e42762c0f102791e8e3d188950f993b0e09680611d831e7475fc8bb0efd3af63bb87ce910b230c4424ebb8f9e02a43bb8796848f0c44160423f847e00641234eb983f2092a75bc0f703093ad605487e51d6722ec3c74eb180820242757c1fb04c53ab602d831303f6099244fc6dd0ef71dec44f4eab8036009c11e4ea987162a0a753c4d509493a963b187589d471c7420b85c70a693a86101870c9d3f1c642c887348efb1df445c4e9d810a12ba74dc16303190d5e38f83569d330e344bf473b8e32162c39d4e918e8e182c74888c09d2f1c643b387349d2b1c6439d4e939cc600a2748c8c310c53a3e26a86e2915322a438247b78f6e20fe45a883e90a3214446687b28e6f1c6439b4e8d90763a2e46688509d13038419a4e878b3a1c1442a88b51151211e46688469d0b1c34741c023004a1902740c5cb010a07940d14e7f8e5615d4095854c9cfb0c4415e4e7b861e0afa405c5c70d7a108c252476d880e005440588bb0ed939e635985bd08fa129273bc71b0cae1d4429a4e758ec21cda739c3a1074607f418882be9ce3157c2ac80fc9cab015c06e829900e132261f78e54990713341f784889903320464186770d06322a641cc8f0cf23222640cc85190619f46404e6f864a1f1c45d87e48ff722ec3fd41e9816202ec0f44e6d902e39ae44a87a29cd302dc0144e678e261934732c74710e622d44624e6383fe1c32730c4cf0911397e07a85209cbb170c2554e5b8e16158a72cc1c50bf5395e078811e83df170c25741eb83de02b40f5473d8b261cf239cc7190e71395626684829ca71c7c119865e9ca30fa424e84c70905393e28c851b0e120d54726c23b045200a2725c5cb0ea539263a0846b0b36391e3a388511c8b233445f4e4384020af2720c8b110e3230c4384e3f8e8e1f8445088c69c7b170c3a94e3b8e8211ac2d04e3989d213ec05f4e3781f605fa71ace35195a15bc6604e358ae615e464c4a4f874e0ecc5274e3387622d0a512c3b1144938c62898515005138be18e86e09c5b1d0c1a283bd074e0e5a715c201061e09aa714c7410ba214242cd4e27863a0b5a399c7110e65) (ReplayFast.packedGroup 6 0x24ec49e87130e7e4044456500d83fa0afa805d00d2016405448d86b30d7a24f4807893aa02b01e40399002a01701e403b882b202a24ec35f86b111e624f439f869d0de2402a80ac82f0fc601cc03b900f127a1ad4479901305b60824109835511f9404e35a9011876223ca807c07900ee3fd2806c07900e6222c444882d200a1b0435986bd11e624f449d873f0e26402e1d888aaa01304641ac50079166221a802c91b2007136424b4fff80ea01cc7ff500186fa243a7ffc3b31ffb07740c74ffb907e149c1fd84010cae24ea7fcc4cb09fe02fa7fbc07900ee1adc357893b127a3fd6314869c9fe7046429b4ff18a0e16827f7c05310323bcc75e8ef5001609327f6c079097e21aa7f5c5bd0b693fa61c983c29fcf121c24483e903dd3f961f28fe388623d0c0324fe189a206fc2ac8e370b5207942fd4fdf838a038c7a24e6d80a2152425e8e6d02693f7601780c9051e01927edc6370d49030e0618491006602027ecc5c5034d3f5e7a18f109fab00e404945ed8bda3f4e28b85ae9fa3071c07b817c9f9f1b042564e378b5238da7e6c6d30cc61b2a310c3610259186e310874d0c353f2e0dc836702593f2628b85b90bbe16ba7e3c0f3037e064c0be4fc58e621a427e1c17d030203ec2d747d5859207d43ea4fbb8eca3eea3ebc2fd03f20e4c1b387d69f8307040f64f678c7e3d9a7dfc6410e193ef62e487529f77161c7dcc5e70c313ede1f983f10e193ed640d842e9d7f3afc1264f0d86ce3c343d1824a9f67216c2ed4fb184f63cea7d7c02d00cd3eb627386e29dff3bfc15647d78fae0ab2789c1f31e263afc1254fab89a2111a7d4c059039a02fa7d3c7650bce1d6a7d2c1cf02791aae35986aa9f4718c432b4fa18d5e1aa27aac0591ea93e7e2cb81689f3b07441e84f9b8b8e1d4a0b2c393036a05927ccc35704853e5e18681d11e953e561aa81249f2716142878ea29f230f842174f8f8a7e04fa7c6c7630ea53e2e01e80709f13004c2184f8786b609427c2c2f70cca1b543654f8386ca3b3203fc49300fd078630281e085cf0b9c3a94f819cc60902737c7190ea5203617b86650daa39bc126440b849a1f243e8880d1036220420584330ade1a3a7bfc54902693df6087822100513dee1ad83d08f271e4c00a4f7987ce111a7bbc53f0cc2111a769ce6304891f5e76987d69eeb199c7b9c3e108613dc626484469d8b07347624f6f900e1d1a7a7c4ef0dd91f5617a87d505553d0635987529e7b008c1ab82449e533a2c2cd4f278f3a3b32405c041024a047404880990046036440582449e3f1ad41764f1d9d82018278cc3ed07d61c3278bc0611d823b3277cc7651de3179c3ab4eef81b600ec7644eeb905a230230ac61503d93b4e75a8f3a9da33bc42184ec78f0201923c7c05b0f1d3b0e2628ec28f1301cc3c44ebb80a63aea713c0531d8d289603c8f18919b12ec7a0476f80aa1dba465c1ad1da11f2e02987ca855301dc15448c9896e3b4a463c0791e39231603c8f3c918713142ee48bf86063ca245ec0551df112f625e8eea917701747a748b5835a3c7a457c4b51e4d22a617e8eee8e7b1c6439e4065809e0192030c04f00c1019e02780668d3b1cfc34e469b8e7e1a6a34cc73f0d31167e3a0859e8b371d042cd464b8e26192a0b2c07502c9092e029824a810301cc04042ab80ee0aaa0b3c07502cd05a603a816888670154219443180aa10c2238c07908e110be02a842e886f015421b443580aa10d2127c053049d094e0298252849b014c126425180a6094209ac051026904be028812e82630144098413380a204ca096c051025911be03c846e80ff01cc03f48a189b21252296c7150a5914ae38a852a8a531c5429442ad80ee0ab2239c07908e50e5e3a183968b431d042d0459d8e8216721cdc74307350e663a183988a4f1c5429348998766289244bc3b11c4d1936389864c8c8f1c4c32346498e2619222c5c7190b15225645a88a8909322d442447a9916a1ea2439c8b510e5223e46188be904f230c41347df91861f7a3dac8c30f6921f6457887c90d722ec78b48099176223a403c809100d1fe640487f88fc720243f147bd90121ef2434c86b10d121664358858909721ac425484390d6210a416c86b10591eee43587ba91132284444482b914220aa43ac8a110e9220e46688829007200c44c48819006220242fc80310bd213e401884e9073200c41c485d90ba225a43fc85d10fd1f1642e87c4869322541a4485b912a216a426c8951099203645e880c8f8722f43e1474791961d1a460c8c90e8d22fe4608746915b22fc3a348ab918e1d1a3f7c8c50e8d1c1645687048eeb22ac38243498fde0d2200ac77500293cee0298f3a9d9b03bc0288ecc9edb034c01c8ec89e0b016c7824f0b8e823c2a038c05700e139d638c8e748cb31c6c32c426380b6098a135c05b04d5099e02d826684cb016c132426980b609a229bc71d0a6d04f602c813c828701640a1414180b2050209fc059027d195e38d86568cbf1c6c32f465b8e36196a32ec71b0cb914f638e853c8a731c7429c45358e3a14d229dc71d0a750d6638f835886ab1c7c1aa4e2b80b638aa39ac19b0e693dae2e18f698eca1d4a762c0591d893d9e31e80288fc322843f0473581aa079a2c5c58b0e693d9636084a49e1b06d402983671e193d8e3d2880107853d8630981ea888f)) (q (ReplayFast.packedGroup 6 0x162439c47758eea42864218526a13f11ac714509d8b9612aa84dc3fb0cb5426625f86cd212f21743cb50958c521922849c6850c914246235859aa11f15ec846c5070a51422e28285710a51422631482a708d61a72843c5cf0b394216455877b0db51fd644487f4913f227c4555083915621d43234fe589763f923dcc7b90d3541d63a190748efb1df429447038e061fba840cd170a4d41fe3888733116241f6438888f0df6192283dc30f0402099283ccec1025941de18581fb0526099283ac2a7115a1f9c1cb5073840a1c32838c70d040a0e8a837c85310c61822836c07705ea1e5a79cc4bb07ca10dc79c8472a0d703942805069897e0f943348436a0cf19a421a506581de2052831c5bd2035053e0a781328bb717fc2ed506183920e740be505f81c2070c05f505d81c2071405f505b86120b7c82cc1fd057937de012903b1c62047a6a1d0591a8609ec6fb5059851a09d41458d40a0af10ec014504d80b241323efc5170fbd3fce2e285830a1e3fca82ac6290c95414e247848d1aad414641f88869faf3f5c217504f9abe053c6a3504d80ba159a825c0e301aa35723eac6970fa9412634b8470a08f21a44605045862202fa821cc831912410635986a681d703ac0778d48902b014440a503f809600a281ec7650ead40ee31c870ca073130c33184309dbb06b476e8132a06f07241ce903586220f42819c39d1cf90cfe06b8094866f0cfc0578336a063172c04781a6a05f0ecc523502b8c4e1922814c5050ada14a2812c5c10a6940763b38736a037145c2d8412581e605f2090c125002e0482737c7691cdd405632b83fb0a4d404e3858656a0231444751500f8a2214d2802c6af0ea5400643988869fff1d9c3a94ffb8d6e1bb27fbc8ab0ef61b8268bc843118125062dd85110a6d24fe1048358927b171c20b853a927720f443886470dfe149a49ac5110a7524c611c835892571074491c50f0a71246e11983588f431dac3d049179156222434e48fd8a1e14da479c58d0a69239e15a83a291cb173c2d847f3907e1fca46ec6310d49233e2de847d0b5d228e31986568fef218c30347df82ea16c2381c83f0a511c063de874686631c041d788fd06aa0cc438083b111e60ecc47287031236023c1d788fd0ec624fc3b0894100e601dc11c822b1276239c34183211afa0b7c6c1470386621c041d788fd076223cc3b1893f0ec225043b2893509b2405441688a30e060d6411c822b1276239c34183210dc11c0e1988765126a1c043b1893f202a20ac43384d9075e23f41d988e50ec2250408c892311ba15e40ef860c8e030cc43b1893f0eca24d403c80730e021fd4415900506621d9449a87010fee1eec7ff88e50fce1d844a08711115a01d403c87410e861cfc4988917127a11f40ba8d168e031c043ef893a8e030cc43b28935119e22c445c8869110a209c43888b30ec225043808703126217bc49585730b9e1c443b1893f201e1a0c49e86070fde405426a86fb123639e476cc3fb0c8d3a3e08b853a921f18d431980288fbf0cc43b28935119e22c43da8fff11ca22e443487df0ec225043808703126217bc49585730b9e1d8c49f874d0e9601cc03b860709aa136448d8419095e023c81448cf86621d844a087010e0624c42f7892b0e461d9449a85730ec624fc39986890d060e14473893b204623f2381c3310e02173c3b089410e2201d403c87411c8e167a380c70112620cc43b0894106fa243c381891710530f1c3af47b9910622b2381c7410e2201d403c807707361c0c72385a08e030cc43b289350e961c0449e87b90a061c2c28b85111256248c2b68829123620be23e86a490530cc43b1893f0eca24d43a5807900e613647fd8829092d1ee6198876112821c443b1893f0eca24d43a6807900e616bc2d8847d1236136424b882f10561ef44558fff0e8640aa387c5110b5d1c06198873f0ec22504388807500f201dc45688830d3a1c041cd89170ebe0f1c80043318f7224d48128e8f0662406c198901d10ae2224387893b201e404c49e470fa0220cc67478331127e407442b88890e1e24f4807893b0e361d4c35f88cf11e53a3e3a0901d10b21ee449a85c50b822394491871507662302387d01d066224fc3a088590e1e233c35a88f28e1f1d4c38788c0919f407442b87e100e601dc813460f86523b62198c7570e820cc480e885711123fdc74743318f7224d42f485eb203a215c4448ff70fc2233c03980770b8a183c47286e9062a0ecc3ac830d017e0cc416c88f2a05b07940f180bea057245c0ba88e4a05323cc813c31d05b140763dc8935203a40968108930a0231afc808502384660d52810c5e30ead40763dc8935203a01d403c8ff10b3e168449185cf0a06142449585830ac2186480fc4490a69407603a80790b7217044988ff112451ece3f387b2a0170ad435347b9a0161ee43a9871f0e3223f41c289409e073c0c399501b8ea61c7c1d788fca0330ad41cf4e8f90b21d4c38f870f11fa0ebc46047b9a01601d403c80730f7223942e485bf0b9640644918931123624fc7f8885710563a3c24b47b980ea01e41d98fff0f721ecc3de882b1d16406c49887410b421bcc3a3501ba01601e403985bd1236405424b8e8f127d406603a80790b9216fc2e589231262246c7f890151056215a80bc3430735402e805893f1fee1adc35786bb1106) (ReplayFast.packedGroup 6 0x42fc2d0516b915a245c745916aa34b08148d251cf875e473a8f0c67d2179477e3858560a3bb106477551db845e19628ecc36f23af071c07b817e9d1b38a47469028a3ab0dd461651d38cda2e7a5bcc37d16f12dd61be8b7496fb0df45be51d18ba2428a8e7c3b3147147363ed8488a3971bfc48b51c982c20e828e3c7010321471631386772105470e117865ea383345c295478980aa1e228dfc0e5067946f615082df053d46ee1818eb8a3731d843ab51b79cbe1c328dac51b0e1946ce2838ff11d1a149a8d8c0f106e146be28d81390ad11bae1fa86eaa35b0dd46024f2581a23c927ffc38513f91c6638c8ffea3571dac30f51a986ea24527b7cf6f07b9469e0fe865c8e1316c43848752a34b07f432c51a389ee1bb28d0c3751845467e1ba8c2aa33b0df45fc519b86fa2dda8ccc7110e2a2e928cbc1bf017d46561c28cae9dbb014476e49178e7e245a8c9c1dd208d40068008648925f15ac2bc856d125d46464588732a31f1c4c8c14a37876628da471c3af0766238a8c6c37d145125260ef8948a3170df45bd51898ae627428c3c1dd031946164cd837d1309460e39f8629122d4606223845c970b1d0c39f8b84a2ff15e42b68bb0a2fb0df447b4a2b87660e9c515517b8af215ec4cd4efb8b8a3bea7bec2311ef93cf60788f3c9e43032c7904eb984f63ae2203c3e3080d176e25b85da9cdb06ec7364fe985fe3fa27e6c4c31f993c361818f0c901b09e440648cd8196233274dc3ad1d353f060708fc0a18706dc8614a97871a2a5a859c5bd216545e638e90baa0cf130c833407f818a01fa82fc30d20bd18860dc86209e8f1dac7a34f4f8d723d3a154c2ff0551232606788c8a2ef12fc46348c589762312461c1bd118522f618088bc897b015425e48f38b8223ca8b4c5bf22d1457e2dd915ea227072c88950ed8b9643b28bac1c1027d1f7e33b902a8ed316fc3ef473d8ed21cf280bc3a9202d237635888dc8b53072c2d445898ed2162271bc1cb1c6d45be3b087589c870c3c7215165a2ca45bc04a5173890e121428883e90a7545c60378460a2df006400d82bf017a12128b6c6690edd45ae37f85a0a2d305d42d9516782ea0e8a80bc07500ee405a8b2c0af01620afc0138484a2c70afc18883a0a2c31d2c3ab515f82ea44c28aec31d1c7e0b62849c109211508461089092a2b71d2c39c51598b0a14d28abc30b04d1455601180170485018e0318001001a3f5a133c1fb04cd454e31886b10cb1454618a82a0a29f3b047884eaf85263aba7f1c3e108651dbe7f1876e8bdb07e42f6514d8a2e17bc2b0514b8bde406a8a4c7650eb540be1d3902ea28f1a0c33e8c5aa28b0e341c28986a2871a0c33e8cf0a283100482a513f8b8214da19dc0d705ca0cea89ec62f0cd944ee65a8401191516a607d85a8a27318142704fd581a63f5289bc03b1cad44d650d8a2108022872899c1fd048144c628885b0a25f072c092512d8e1a3c64895c63b005144a62bc907e9cf7080473d512786060d7c7134409806e191420451258d6618f423d86a4a2470cd435d833ca24303840f381ed066a0cf4496c5c50ed624b288fc1fb04d544762b885750aee32ba88dc3af06822292763c6691d8d44662e581a6a22f141c2935047a08e183288ac6110b2e17ea889c5ab02fd44461ad9036a21f1484386510d8376442e2a4812e925f413449751098b9223f2883c2a71c59441602e80590e1615a2881c1f91d751f1e17e87c69e2709c47895101863a2512496c6bb0ea523c6496831d11e143fe0ba83a0a1fb205c7798e6b1dea002409750fb8c5e196287cc70b0ac943de38f8e4aa1eb20743e450f38c4e191a878c3031e5543be2e388fca1db1b0404784aea0cb06cc83250eb8d721abc2424fe3802600147f150e98d6e195a872c05900ae4392873c5050a4d34c60a88d30a1cb361c87281531a5b052469650e580b2361c02b8d2f9a6205146974d8782ae05540a68d86a1c7094c3d18134a1c3017402d8672a1bf16fc3a950dd80b601641e38372a1b708e41aa50d98c5e19c2430c84710c1435e764801904c53c863c188171e4210ba86ac2f71d753ae60a68eb88edf1dbc12650d38e16081a868c3a10589433e0f98ec7860a0932237cec71069101e259848d08de101c407881ea19b1d8c3ab50cb92b60e144a450c98c6e19b2863c3e9090516a62d48184a18b3a8413150c38b3205a284bc1bd060e0f0a454c1b301de04d23edc5190dd70fdc38646e78b5632222f6c2fd04a50c8e373874b0dd50c7e0dc8134863716f423a85ec863301e434b81f906323aec12688a90fa20c7c40186ca86330c6415587db1dae200c3c883230d950c6618d8319212e1b2a54bc38907062a5a80fc5870c32413471c49af871a26ba77dc1a31df63f622c1c5e70eca160c30c850f203e1582860c8ab11121a6285fc88910ad3f9e7f38e5c9d0f26ac33c89a890a31d041a281631d0d063e428818ea15701f41dc90aaa17b1c8439950bb8a1e1c327b8c4631ee2119a85cc6290c8d42de2e2861ea16b070c82250b388fa12b2775c62f0cad228677588a0a1631b143158698a15f1b0404782eca15b10442108028a15706443db852a9ebb005c7ae50a981fe0d6244ec8731139429e44786fd0a513afe75f8064a14b189c38988a49acf42946b5848d1acd429624784911b59428e82386088b13))) (q (q (ReplayFast.packedGroup 6 0x4b748c24123a5660e3c091817525921af48b391688247106409151a78a0a4202872c0230a424b0215bc01f040e0adc05f48d7a5fa4b92091c6bd071e048c45191a7120643748be437781c63a72091c5cb0d7a0e3c4519201234e022c042801d016647a486e8377094a135409192db03da058487288d711c223642b991e086ef24dc1bb890aa34f172c35e92012536022c96092e493a3274478589d2816b469c05a82b725c94a6e38585210cba05c4739438f883a0e3c3b08e9ea3c33c2c2e887f6a2bf121c211c4cf23710e3e97985c9071e14448af81750be616d4965929b09090e3e2e492bf08464b0c2e48f8d25be4bac1c7926f25a617247c692c325be4bfc5be85c90a76045c0888f8d0e364bbc33e80b723c24a4c32d8e6300524c1621e866ca5df2edc3998f0311624bc442992ed25de38a4235930387622bba977c3b115e94bb61d88af2a5d74bdc5df8bb10aea266a1c7c5c91f1a4b7c21192c324de0e3c969cbcf17762f445cb92d317610e3e385850325fe4bac05b865b25de0e3c34492eca5d71c445db873311624bec97553018c561b1434d4bb78e821cfc5db52ff8e4a1c8c5b8501393360dec5bf4423a026108a979c11906ad4bc61d88afc816f015c02e80ab016e4bc28f0c6350c6618bc8f08e69088e015c97952fd816a0afa97dc65b02c239ca97cc38d13214bde21289910aee2e9a97ac3b115fd0e3e1c78998884b15fc2b9898c871f0e3c2124b8d97662e3471d8bbca5e702ac978c50108c14bbe11182351c614bb61c6895c91ff4b6c1d081c30341109654a8235152a23fc2124bc98d121a045e452eb90a6223c1d88afd15de38ec57a52e9930615d45a652e793e615d465e52e580524b8e0b89162a5c34aa40b892a9252205b409f52df9cea4b0c96ec38506ea0e0c4d844238d7a1724211853aa5b706840d280d503d94b4e26c92d2a5b31d0439f8cdea5af30446028bed18564b562e88e48a5a711ac95e52d18d7a195a900d20109594b3e18482bea59b39d44fe52cb82ea4acc964c75507414a461e3929106e54b1e3a58758a58b02f42fd52c3878e490a95cc8ad1d1638ea211c423257212b2211c6bd08453e3638d86b71f190e1e1bb8386a5831c6c31a870ca2b3143c2e49158a57f143c8ac52bd8ba21fdc71452bb84ba18bc33752b9832e4ada38cc6b70e3147862e4870b0c6a18cc8f0853aa56f39cc32f52b582c20a9437851dd8d7a4772959c71b0d7a392a1c3c387134d4ac60b085a0a4e70eec93952af80f60692956c1d303414aae0b092a9878e0e82953c3c7073d499e3a09266a54b12bc3bc8460a5472d046518c7119661d0418e84d90cfa3fda950c855109239fa809c6bd2025108e2118656884b088c71844238b8e108c29d86bd23d218d41fb9163091203cc05d84c7084a05fa94fc13d0ad14a7635b865ea537009c8b15299870627ca921d243073d4a5e31d870ca52b010406b8090930b0df41c68984a5270e344ca52919cf60e7a944c70b25114a3e1d88afaa51b0ec457b524f8762493a212c5c7084a00a41f484af032e14ea8b1d16307454a2e7208732a513097c33a4f038e223c0a7fec07d1ff94a1e31a82230cb14a1635b8eea844f18d41138658a5070dd458b52818b76144402580470a75469e8d382bea4ff142459b527d865e0bc293dd0b92143428443b52798a0e49de2828cbca4eb1d8c371527383a60f7250ac3b30762285274ec5cb1d3949c620091b2a4df2dd45df51a78c6a469a936c40121012f0e1c28bc2a4d70e344c7526982c20a941d152678a0e4202932c4011275498e12e836ca4b70ed492d5261869e229292fc3b11181064603e8190a4bb15e4609525b8426483a92cc37d160d495e1528ff4a4ab21fc40c5229a45221da929c3cb0eb549461c28a42a49f077c82351678b7a487c23a817522ce16c43858e730742197418884a1084e0afc0d191ef003e42d290dc71524362ffa926c5170ac1420638a9080a1271c5484988c0a49701ec16e5249866602fa384c1750e1147be04291eea48f01ec0c850939086424a922c333065602fa921ce7b06d949060ee81d7132148fe2c98e96a307100438a88c10fde460c416887309320b448a0523d8ade15e465f523b86fa2baa91cc4f90dc538fe439914085b701f471f82daa32b46545cd52378086024a91ac38523e548ce1ba8c1aa463131c30c522f84ba19c2916c385177948ae18a83dca453210c296522787ee1902912c3852315488e1ba8beca4430df45b64fd585463f54178521f8a3e05ec2d8521d898e121268bcd170a59486e2828702a1cf1004873521987de1334242521788ba00fc232521586ea2ff2909c375182148460b0859ea41f1cfc314920d9cca1922860c73f0c524302905c1dd03ae27d260bc37d182d47860888028a00f42c480391e0a413189432b520790e64152902c37d1819480e1c68a00a403122426384ae9d1f0e0c502495983ba256251bc3af146d10962e384251d1d221e443887321713f1e7e3861ca3ff008c01282c5017a12223fbc8530fed47f64448ff4a3f7141444a51f986fa30a28f4c02123d147de1c18a0ca3eb146401451f386fa2dba8f8c37d16e547be09181a4a3db097433951eb804a006c09151e9816e12228f3c1ed034547961c6899694570ebc51551e38a5645ae42188768de345ac37886f30d3a) (ReplayFast.packedGroup 6 0x26024a2c0b70af2141c39f858b8e224cda05bc0b720464b0c2c5896706f2269a2c5d02325860e241bd8a98816f02dc2c592c3204630341bc8ace8b171cfc05b858a923b0fc4972458b871e408c2c58abb0712274a2c5d0231386408c961858b12ca0de44d2458ba0464b0c2c58b0b06f22a1a2c5d02326562b4205bc0b70b151fde38a8aae8b170e3c96190230b164cbc3fb84d915660e244e547f78fee26b41bc896c8fef1fdc5898379151d1fde2bd87150e82493a2c5ca0b07122b9205bc38f128a02dc2c58b451652457c811846b12f20cdc54181df0642374c56480e303da02ec280458b816e0e3c2c592c3204626841bc89628b1702dc4a2838f0b16408c1c48ac48b17457c8118337063a3a542b5858b13822aaa2c5c74108d61364693924e816f25143fb80b713061d844bb846b09b23a542c5856b257a25ea05bc7f7128a39d405b89ce91430eec152839e816f11ac38a874125420ec445088ad07f63a2c05b92eb02464bea3fbc945254215ec3fb891d166a23d40ef846b09b2048c30692bd10c62d3441e932c923b15ec9508389150a2adc48e83b10466048c84d9266950b15ec38a8b4a90c3393c38647f78af61d84961915f20462ab43fb8a8108d6136495e858b15091fde19b87610af6141c74a858b0fee2c1459581df0ba239fc43086088fef1d8423584d90fee173c3ad832103be0f2c56486171ba52ab681187610af61c543a0858b07122d2c95b8aac96971d049984ac988d613647074945871e2514961902317f60de45614945a5422b244a28b6b141e048c1d883890af6499c57483fb264d2b26283876125862b245998981162a11ac2c5916516952b2681187610a0e1c542c58e950ad62b2495a85d113d12b26283871518ee0e2456483b125a931de3a092b718ed45962e891649d4f11a47534cab99562d7428383b10e221fbc98f857d13f14cee1d887eea6734c7c42a532d8e364cb299bc3b126414cd64219314a667125c4a18414a6631364927532f95820e244ed532d8e1a140c28d85190a523934854532b8e2a1364557c57b249d270e557838913854ca618e86df11360ec44474ad195a20e244f847f78fee166a4e0c38913814ad64e692b513014c9e119865aa64b1464386532383320d5a544c38b1511105635e92c902e24a8409186570cb2105472653218fde4c7e41f9314a63705849815315a3e614a2983c31d113d4c0e7398354a5db3a2c2ce52b7876217440ef90a2a56b0ec472452a1822a08ec1ac51f381fe0d5a8d6c34b214d45969508e28a14f39d405a50158a12174473f4b8d863a1b7242bc3fb210120ae35e8419256d02d61c780b5092e16fc0ba882b10ae46645c68b97174a2efc5808bcf17a2136439f914b22fe0ec47754b8d871e125c0ba80b51056215c8cc91e10b7e2e348a592a923e615e480a85cf23161cfc5be922109b23bac30392ed10c6141441e85290a4e03fc1fd80d5034a010c32d501582ea45849644b8d892e05d498d8857816a125c0ba838f10560e141d788570b7e1c5c8a592a9242a475491184d9171a1cfc775856d23593bae447886302ea16fc823860703a6173c0d183a322ca16ca5c6c49702ea0e14954919e96f3181c431883d214d215e1c2849702ea4c52415c175262d1e4e26784848b3f03fc0d04497a56a125c5dd837d25862dca24bc38f256a125c5d280b5172e2efc5db91990a0e2f3c2358b01076223044568e4910b2220c2e88ff1176205848f0931717a242c49878bca892f02d495a838f23322e345db838f0f26167c2838579260611ac98f8b7910aa215c42c8853107e20ac46088630a52445c97a80ff07f6136480384970c1a4a3c03d81d31dd61d440d34b79976e11ac98f85791fe238a40b091e125522df48038b79202a4bb422186711cf60e8a80ac5071182499c42183fb152214a480a865b046a03fc983531f8af21adc3b1931f10a6218c371875709aa173c303531f8d6e3fc40b092c8a6074c0c1be931116d9167e5c48af108d60ec446088ad10b2220c7148b990b3e2e8c8588b9f263b18bc987459f88d61d8c98b81610b3e4a362e787568f270e3c5d092f106fa4c445bd410d8f2604325c6c38f1736141c5db928d118221645c6816126374aa45ba53198212423a98bc6b725914bbe27586e2a56b02d41c292b52586484a95ac3af25b21c5c4608859256a141c98c931b25de15ec98b92a902c238ec4e7531b99da15ec5065319a56a141c38b92d91182210c294810926224c5e1ba89b0a5df1c5c1c792d9118221649778161262b4aa491952b5871e4ad490a53138c5e196a988c74125520584460885925fa173c414530f888619b2986c6b721f54c2e2218670a423173c90853098b9e43328e5c46b092a12642ff82d12396166a983c75101a94bf6283859ca5df31fc8c28cd71c7633b206ac1a1034a035404a52b5a5b2329465c8b4518ea0ed423592a9256a4a9a975c5071c754b7e3a0873f19a54b4e1e38ea4a5971be484052c9a3c239cc32c52c18e3618bc38648a3846a197a091c6350c664b9205ac123016a1da62f78768816b1af420c88a32566048c21380b50cae441631a839f25ca1d54882529b875e0ec45804a9186fa0e2c5484ca38e821cfc65151e98e4a1c845fb44278b961af400d808b084e48028f0c63522c5461666b8507195d0e061c08970a2cf)) (q (ReplayFast.packedGroup 6 0x278244ac38d112927461be8c0692cb1ccc4588871107a42544c0852890c3105420892df0e2639d45af8cef0762223c45588050fc2228473a8b5f25c22a144fe4719882239d4657838d13a9104620a871f1cea21843b18aaf08221c62432c3b11385104697088650af24c0c0b0837d134a104460189a312ca2f824d2c38d1349219638992d913a2141c55d857b03be2afc2e88609214621941d888491cfe2c5a55fcc7912ca333255dc9cf141a27ac2b686f293a32d6465e92e718f60ec42a64719882a1c4c6518e7525c2274438c4ab386fa2fc2557c6b91c951c664ef8c9b194a2d140ef911d0e31218620a8aaf0e2639d4970886113a215e41be838d133e269437989ac93a3328c981816113a20dfc55948618e264b6455d930302c2242c1bd89cf141a27cc43089829577326c5a28cbb13be31d488e9330955f2abc20a8e7525c24c0c0b08abb0af20df455f4abb82c2172c3898abb12152afe1c689a50822268a485cc2b162e30144858c1095774b641bd835506ae283c50689eb13e6260c10480ff12223a32559cbf117de2fe44858b0693a325e44e883b11c8d2abe9708e75155e2ac61be837b13bd2abe5fe8aad871a2682555c1750e3e249254cd16b228121be794886e93871cfc4e14a8f888619ca544c82b241d2a1e01192e295032d3c5978a8116752a161d8837b02b6054c90d8bf295032d244be85710de5282e43987de912b0ec44be434186821cac44a49d386821cac8fd49cb87622be24e1c46b230527062ba906f1c51260607f893e92ef011c7a9496d888647b24b2c57b0de50b4e31486dd05960b4c800892e922311a418e83b10e261d1c3f182dd00f6225c455887520aa1a5c1fd89112651258e03d891891430c741ee88a1128b20ac44b49339c8e3c2a497c6290d35249e48f9094924b41c48b149218e7e399485c491f8fc621e248ec42708b924661d8915c92231354253490b9e16216409149078be611d42d944f187622d42271c4e309e123c685f869891df4ce42ce48d7804e1482436c3c922dd1256235849490cf38fc3f7482b84120d5238cc5d10762428a379c46b0802445c8d9884102c2222492b83a28dbf220c858454d8802469a2a5c72b11490e3e8b183a300460e3a24bce8b10dd109e7db8446871f009c2909072816f1c4c90740b5871e46b405b8175092e02d49818b9a816b125c05b91ad071e109c05a85bf0e322e8c0ba91e10e364aa48a5876116de2e6495987530e5645842e788d717121364578831d07622e8439f8eeb0c0e1bcc432886710921dec2a58e2f0dbe10b433191d2892f109c05a88d7092e02dc2df8427016a46b45de8af70e2a05d438d914b0ec22e9c3a9850522c217d409188430a5203fc96d4497816e05d441591ad092e109c57e80b70b7e02d438c8bcd0e2a05d438d8b932552452c3b084d916f64bc45d687530e560c742b6850522c2173c5bc860701fe219443681a11092201c0e9854d06c20f7224bc0b702ea20ac21380b5016e46b424b88d78ad63a5224bc5bf0e3205d438d92a922961d843a991610b9e125c5758aef15fe2bcc26c85050c0e21944248e7f12e5125e39f87150b7e05d41d881231dd6428c42181d3034203fc8148baf09b22e2a213c0b7082b05d498141238e7e497a05bc415024602dc959876126651056091842721ba0df44884123824602dc9598761092e0e3c959876111ae24a420a48d7882a43741be8906824702dc9598761092e048c9598761082a24cc86e837d1211162e38a88c110863c0c37c93148247048c05b92b30ec2109c49b90dd06fa242a213c0b725661d8420a84968247048c05b92b30ec2125c20a88f521ba0df447744118a0e4ce47854123816e4acc3b084970e7e4acc3b086bd084e1054964801f0042058446b839f0eaa24bc1d8801f084e008446b87152566172c7c686bd24ce22b43a383fb1d161f8c32b865f24023c2c882820900f623c416e40b7a14e02dc7c69323262d02de853858b25be02dc1c781231956334a091c58b25be02dc38892a1071e24644908b3b193a31bc6568123076211ac1c588ad157a220c11990b106b232a4087865b215a104412b930b21c924662c580b712320e2c8118acc9233162c05b89190716408c5584919a04602dc2c58a8925be1c4443048d38a323932430c3b1115a3a2c98d92ea8fef0df460c458b816e1c44950838f0e361fdc430858b19462d044928c71024613641d8831d25463fdc344866f0cda1c3456082571239162e2c5838b20462b3a2c5c58b0716408c547458b8a0e1d042bc858a90c31c441c78cdd196e2d9c1d8837d262230a23fbc0b70e224a841c7873f124e21843fb891f167231b4091831d09b20ec49948ff70d8a1a246508abb046619bc1ac865b04ae043c85647f78e224a842bc87f712322cb409183b106fa23045f18843265a4b823fbd0230fee0e2c54347f789b20c7438887f707623fdc344896490c3249c05b838f10c2234c1c590231555234e1c790231d520c7426c846b0e7e1c441d89329115a3fdc3628e8b0d122afc714931d1571218649380b7128a21841c5902315012186235857909b24af41c692a10e36234c4bd812310c1249e05b892706fa4b0c60749278e7e02dc38892a1071e1c6c4b18c73124e38cc09188ad1d161c342818e3b02c24aa45fd837f13b9258e05b8945071a) (q (ReplayFast.packedGroup 6 0x270e4f689c313892a261d8868313e31c4c54449d18c7200a2493c683124e225a1b1c2b70ed20b4c73a8cd7230a0d8c73a8ced16be1c4c499496392224aa2499c3a112230584091858b90b227421b1c2d31cea0f1c60d837b13f90b4e15b88f705a6162c1b18911070a0df49218aea92230f1c1c2923a86c723dc2c582b705a624441c28769176e258c92185790762499c200871306fa2dec9108ea516fa0d8c49990a292c7490c300491191ee162c15b82d30ed20eec1e38601070a15e41d8926708020df45bd8b6d12222b3c5be49118e261d041d8888f100a0c741b183dc8c030e148f8458b856e23dc16987690e2639d496c858b16022d641d787ef107e4c644c1458b93e239d415b876925b223dc16987130b16141c1d887ef118220fc42c8911138618044b1931915e24aa45078161210e4332578c8ef15e22b3e35c84ef24e9258e5e887630eb6173c58a83a092232f3c98c8a0c8c031c4c3b492d9076222ac3f08507138618041098897054a4a9c47785cb122118061d889c30c520c743898507172e0d8c1ae924316fd0d8e2e5831d0e260ec4460885911561f843f7883f111e226c28381d30c0214a44a280ff12c638ba1aec88f100a0f741ae83631149244638983b11182216448889330b35162e73a876905a6490c2c549f19cea0adc47b82d3078e27c49418b0093e30f1c73a82b70ed223dc169858b159e0f1c3b483bb07960f244f8871307624b643f78af110e618a44e188ef0d721d8c57e821306ea192c48a83fb09c64bbc74e80be95fb1ae44818ae495e347545e84ae58ec643343728f970dc527c696c858b13e22b3e8cf8bce93e3141c38983b1063a048c44788ab1386210c42c88050fc20f740e988ef0b961804294894501fe3fdc4b1c1a10c062c52300c1d30246216428386010c0a4bf42cd932902c21a5c4b181a2928b14a429380ff0c8a492c88c48efa4462e5a2c5d21317750b4e3b482d3128a162c4f888ef1d4a2d5a4f8c76911de2d54921868315c9162e1698945074205843b4858b13e223bc66e92d3240927c61d885790e261cfc09188590ebe1d642e7876321464bf40ef89f091df0e840b085790a0e23bc3af4945878e2b3c5778769078e2bc42bc8ae50cf22bf428386f316262ccc59890cd263e25142e78855162b058497e4b13878e1c7c2088aff86fa2c5257ec76915a12bc61e387690d062b94577c37d16252b962bc8ad10a0e0d541049095266a21da568c37d16152b3e1e385790e3e1da42c58acf07624814933837d23f210042088be8959f162c1e385790e3e1da4389873f0762048c1be87ef10862aec566cabf1593141c98f4abf981e10445f14abb8802219c4c0852c91df173c47749458e3e24941d1870b1cf619ba2c5c5790d060ec42c586f5105644a2169c7691cea0b4c1d0839f128a2aec7528b6a957705845ac8b691cf61c7c55d875f0eb2173c2fb874b0e9a4bf48e6885510e642e484a83fb0802082459a8359032e12b255dc677151e2d924a2c2d30742058473a876925b21c4c4a28abb19be33fc1d885070ec623043ad8859210d2aee3b48713024621643af87590b9e1d8c97e8ce0928b1da496c839f054a1c4c1d888ab0fc22512169ce7505a6260c1698e75078e0dec58b4ab18bee1d5a169ce75078e1da496c871f0e260b4c6158c110762270c44788ab17da20143f08411185a22840ef89b085a71c4c54082d307622a22167c713059e223c456920f1136220c36e82c9125d2a061bd8a0c85a70b4c1d8871f06f60d541048a0f10ce10444e749d399c2104463d42d38cee1a141bd835506ae28244708971088619b431c8f7c859f0b4c44d8871110a4254167892e910f221c49748f791ee241e961890693a31674499c5cf0ebd242e06886d705f63912483c37d155923de73a8861a586167e5588bfc88231d8c55742b788220adc73a91950b3e0e149618e7508220adc8ca8b750b3f39d46768cc3177e167c9618c1a8b3f1414314873f0e261cac88d42b78b3e0e1420888610b3e4b0c8c5923b25fe0adc5db85790e260ec4091837d1e06216447b8b7316e21a0c4e18f0b16fa48840b08906856f0e140ba92a90af2462c0ba92a90e7e48ec0ba92a907620df45b8850521020adc20092208b3f21842088e751266167c485856d06ea4b0c602490b9cea167c961871325b20ebc46088432426141c29480ff06ea4b64602890b25ae17440b085cb255a428a2cfd2d90e262c045d88bbb22fe2f3c1d881230ba2270c421885921464bf45cb902903a605842e5859e926721842088e7502ea4aa4499919f1cea10444308933075e05d495487130e7e18a43f7887313a2084c5a689d3162d274673a817525522184208914106ea0adc5f6493396022ec48bf8bcf0762141439f908108020adc5cb49078ec62a1c35c85cb07460e848b183cb003247bc7d6904490cf1c4c39f8866912b0ccc27e832290c339d4208886110cb4b0c91a42b782ea16fc4838a871ce60e8c1d091631cf60f2c00c820523de0ada430c71319362d1465c8ba507621cfc430816102ea24cc6524861a552485238cc7331c824252208c41508221c7c73a871910c21d8c557886525be1c4c9708a8513a2141c98f87ef07622a045ae486599da335c5af886518fd218620a84110e3221849708a8525be1c4c4e88507112a4c82542c57d0ade) (ReplayFast.packedGroup 6 0x17a419183c92491005620a8021002a0e149618b7c802b031420a802110ca00541be838525862dea00ac0b5070a061c03f86290e7e1a0c389839111d623b457a850724f610141ff891115e61c8c3998719116220f4453852903ee03b400a837d069101fe39f86830e2617f41d8807f24b63c0c15292a71df24bfa20ac021016a171438f8415120e2512544caab06a9241e48392c3150f0df44b2c38d1359241e9618907016a2a1c57f837d1616141c4b2872312222c22543c73f2586241c245871f0e262a241d8837d159a1fba4b2c68312c9274e2f390cc928b1b0c7b449438eca3ee2010c919004124a61c18ba4923302d4488c5c50eca179c1c78929203d240e8d4890291df210c55d4709a5da22b22f2c6b9016a1dac0ba85e5003e458a2f2c5c502ea1c241d083a31d0217842f2904488eb02d40ba91631d02007c05f84750bc245a21c7c3cb02da0e821b1c4f3207a17a405f80851fcd064e43a87de804300840c9894306c62d145b486f316690d8e0c98021128623d43a08713071e18a41b1834b075e1fbc48c86f311de4aa41e38910923323d43a08c9b18ea0d044cb92ab17f90e3e65c8c8d076249b21b1c1930042250c47a80c5016a1c4c1b186f3172e1c7c091838f10b2058448c436391ea2e9463a871f07620d8c1c74943816a1714737923f0d8524662ce85cf2079064e01080c510da2bc496c8ca5197a153463d40218042064c73a87410e260ebc4568e8b11ea02d43b2891902c24a342ce4919816a1d941d0916307463a041e5801f208a24262f4875691ef141c93f4193804203144368af125b2329465e909313e500860c980210e8202d43b287130b8a21b45d28bcf1602240c47a81230762210c42c888f24ce14a440283fb01fe24645e8831d121205840b68ff10b3a11a42e788f712530f243ad4909874249cc0d048f58a0e142464d4021816a1c7c20892e10e8203145438713071e0084386862510da24244a1892911ea245488085070762048c1ae88ab13e2210c0e987e11289242605a87650e3e2a1c062838f00421d641e488d90e1a05b448492e503fe0d52484cf1907ee23da46cc11506ad21b639e80b4832703140c98e751775064e97080c5032624241bd88d88b2719dc36282ce832702d454380c50e3e1c4c981802109161c34312819318222bc496c8cdf13a632945ac8cbd02460c74455850510860d743f0852903a603fc4a283590412483a0c9c16d016a21b41ab84e50eca17140c985930c4500860b687650a42008478c83f511ee2cce1e4875891ef1d942e284e5094e065404290b70bd202fa272c4f509ca02fa062c0b50eca17142f191610e1102d621280b5018a39d447b8ce4966327d42bb8cbe95fb42fc71d40c5816a39d421280c519ee2bf45e14ac98ae615fc4f142d3a47a15cc64940c585a60e14062436382c2265a169d2c3018a109405a8afd233503162128e75016a2d8c57e82d319b22f140628363198e2b2496e43638e7e0ed438b88ad1d163c2c1b191c885a702d42128e7505a62f124cbc73f257110964cb8424965b0e0c4fe4b2b8e1a2c5631c912a905b1ae420b8f5e884b39d4212882d258648ca586c63b04ae19c24cbc3851059261694b8028905b03142128e7525e64b0c9374425965a2cac57e89850afe25cc4cb8629165626142bf856b161a1d0457e8713018a1724212850f0a6a048c1d88f9307f620b442c87ef131221cc8e5864a930b2c343a08b2b15fa1c4c4c292f111820df442c8b7b018a2b241be8b7b162a2eb2597c38d12e5261659780c516562bf45648984965f4b0c5868b2b15fa031491d871d25fe1d04389837d16e20ec42e885091e063924341922108222df2564d0dd22f2143c2e4871d254e4a445648829040a155408b85351e324b92596c38516552c3696180c516562bf4586860096574b0c73a8afd16534b748094b15a5563c2a586c17516192c4e94c8bba961b1c74288892495fb4bcc06248fd8b0a23f257bc3b116992bc61d88b589593172494892e111fa15544144aab844208c401449c384ba18e421e8670934b0df44d249639ce624ce0c9835692331ae427790cd094a173c234859a8b1710049149140842b146481d40c5818a162c10a88f7816a1fde1c689f48b170854062858b016a4b0c3b4c37d161d162e10a80b5018a162c3b492c306fa0e145bb4769816a1da41be92c3183d1da62bc80b525861c4439f83b10fde0df43b48ac918111da65558503263d162e1be92c317e908560628e75016a32c405a8e7516c608545e283b519ee1cfc67287151182210c1698cd9263228121b1c3c723410b4e0ba92a92341085605a8e7516c633dc67287150246210c10a8cd90a0e24cc1e382b798460dec502421582ea1da47398cc706b203fc81440c586c60b4c0628215070a2bda10ac2d3018a23dc1b182b70ed208549168713070a2ecc283896316e908561698363018a0f1c1c28b74818b0b4c062821525862c3210ac37d06c5031647b8363056e1da416992df0e261fdc1d081610762031466985070b162302062c39f054a1c4c0c387590ec601fc66a8507126501fe1d8918f0c521c4c45688830d3612fc447889b0d060c74493891912421b8410a80c500fe10043c684dc8fef0f1c3b48c1707620f1c38f8a890fee1044578857d13852bc6389812310860ec455d837d17c9))))) (q (q (q (ReplayFast.packedGroup 6 0x3bee33290cf0fa222043464eeb9fde10c476ac00d00263aea639c6b118e53b4626286ce9d8711f47f54ea98b72178c2d84e9d81e2050274bc1cd028517862f092310b5d3a362e886089cff097414f4e6f8966137a122c04b048939765bd83d09c9f11441504e4b8c7211143384e498d06391e389907f0dee1bd49064793967215a21fbc70b0b6216d41fb87929c831d5c2f78b3b899e120a4bccb3b12fa15e44bc4e3f968a2d7c2bd8982967715fc2be8b3a86bb21641ae4e3b8e3e40ea719c48d0db538a631b866e9bef38c429a4def890216ba6bdc3ad111d24be3148875111224bc3244d7780962c2a4a1c5ef1285350e02c83a101ee00a2157c2b9055e02d269fc1bf01c63b7a693c0d11e9133b60278f148fdb034419284df10721fb266ec3570479335e14a81fb04c51026246840899ab0d947d84cd3896a151c7c84cbf81be015c0e88f44996f0fbc64190430c6e111a655c30f017d328e25d83e5085d328616082bd040a1a9264ec0f72225325e0dd8f7e98ef1ad431891da98e718c43534c718b7644c2637c0c900c931b63c18f1098530774305493780b601641b848db9cea24dc1c688da8efb1df4399492f925e082415282ea983f1ad48054c1989aa118260bc3b3230d303e0da8fe896af16fc5ab4c0d8d5e1a9a604c763166521b6047886c905b171c4164a15875e2852603c6bf2385300e35990b28e7316fc39c42278d7e089a5fdc5bb201d2fe607891748b0717042c14be9804e37da5f1c3071d852f8603c9098979b014476a44a980a243f2253c4a90ea2129a577ca9106e24c945774bc38cd23b447634bbd828e3c8473588b50022000c7eb4bbb80ea41925d7c713111d2eb63a18715074e345a5d1c71320f9187e3b285b90c3d2e260eb87b6935b26b439e8b889743195c94390ac97270ec418e83dc971708ac1aa4b89871a30aa3dbc507020e14a43db8e9a8c3f178c30f4b7f83ba18221a7c7ef107e14a4840834f07f648244524b7d827243e25bdc32b06452de60698094965310545944a9d8b922a740144b77a34a0b125b9c1bf0309241e014817107410ca617782f106520b120fbc1f7070a241a16bc2a705ad2bb61d38aec96e34ba45af4b6f8d6e19625b6cf5905792d9e0e883a096bb2d7416482d51af52d766bb82cd1bdd2d5e087817303491ce60b9873896ab145c3864b4b817a2d2a5a8c1c7027d2d3e05c8f0e969702c419a4b4183fa0b0a59cc1c701ee04f259bc1c903092c2e1f4802895ff04bc004886a85571a5c1554af787ea120a57ac37106da2bce0e6813e91a71c6c386871b236a234a577c05900512b4638b9198959b148407a8356957f0c4c1324abb8a9241924b0c39312c121962df851f02e62194559c7930b6921962df88650b6212140b98e68955f23d493b8ca482df05bc2d84a9d822223fe0b888fe92c7258c7264a9791061a6a548c37113cf03e438649db970e0a9c5e74963821e0d5a4afc10f005125762a8870c9287145c4324319860a0c62499c5c91c6200a408885369223023c84e438198a638b4608406380aa018a0fbc1f7152e0e02483ca97071625721bcc90706f20dec4b8490793620e2454e4903871a0df41c5895e91df04ec2b448ed9a860a44146827d1a7d23ae07a870c914f02c405d81ec90db172c7e748658b7e16ba430d02d017e020c77d47398a3e16c2379c385152117964b18354832b1474242401f832a007a1a4c8610ade15f44f341e38aee27720cdccbb141e15c46674195816a03163b283c70eb1007e00a856b016a1714062876b09e6188c30c80b50ed617940f181e509e61ae459985e91e46007c0ca8e5c818b0054062856b016a066c379856b016a1ce42f38fa7209a0f2c1a4485990b215bc2be897a90b32cdc2bb89788e73216439c4861992e15dc4ed47398e720e145cc48598e5a15f48b347398aee0e144c546f38ad60e3c05a87650b8a13b430c86230bd20794499801e833740440cd46018a0e1c22062c0c50c022ca200fc3a122c6007c1d14601816a1d9400a856b0e71031605a84ed25e600542b585c50eca250c31181d30e7a0d740628cb9199a15c4506435d968a2d342b88982818b4bcc00a886d018a2ff4602857113610316062860111ea18a439f871310c21bcc2b88a0f063a0ec41ae46f3999e2bdc18e835c8c03329465e857113e5163e41c84de804315947d28560802b005401092c308290d261e483488337171420b84ed1d4614f428987650b8a188c30c819b1cc2129a20ac72d071a459a00fc01f208907de54b899a802b00840fb80151d2e4b0c5944015802a02d41b1c7650eb1005605a85c5002a1c743b287530d8607dc01083cb07920f1c05a85c50e3a1d943a9834922b6240a1a4c7650b8a139430c86230bd240b20fbc0b50b8a00542c180210b1e4b845944021a5e6005600a802103ee4b0c1a49225258607dc1c780c50c021bcc1c280b50ed648848be836286934b0c1a443638d722ccc1b143498042005491a81f7818a02d496181f70692481457785070e821c4c99b43498ed61c7c55787130e7e0d2428386f3266e0df458243498da22b4438f871307620df409188ef157d07de05a92c3018a328c8ce876b0e3e2abc55981f724b101fe8668ea500fe0f247fc41f78e260ec41be812311562f7c42c888908d63fd415290cd24220e8a03fd0cd1d4a) (ReplayFast.packedGroup 6 0x31428afc6791e0545762e584a49313273c1c289889b1345746c484911ab94576249848d1ab5456e3b18bc688df032c2378e6ea277051c099513987c240e2898c71b0e3e07ec121512fa27633d2896c1ad0a8e04ca895c4b5227144a62f490cca237012c2154833891a39bc34b8471906620742384f8d90323c6e42e86cc9cdf12347374ded860a09fc7994d879cd635063c180669a77032c2708f1b1e2134be26288ca94b70ecc8c94a35946a37b41488d3a946b0a141438d4094230e8c0e4839e8213255c52d81091469259e0e585a50301251e4a381df03ae28424a3c96703ba251a0e9cd8703a634ba24fc49f0b463e32882c1dd1d35440635b90b2a16f18bc85b866ca1fb10647f35075874e0d141de9074a1f31cfc82350e58e1619b286ec4d90c190d3e282834ea18f14142b78528a18b1eec0c650c18a0e041c29450bf8b8a3da285cc72d03ed3dbe1d38f6e91e311ac478859aa16f1d8c94286b708921b8a859c76b24712a5e38990c08fbb0b5c1538a970fb9429e12e82a0a13b1f9c71646459a9a19146ab509b9de610c27f5c5170b6d3d16012851d1fd63d142d75099a51642e2849c02902f60e82049c2ef01ae024a848c22b05d5420e2f78756913f1c4433e889e925f0d541ab8047125d247e3a886e285bb0b7448f864aa0e30e341c28992a0df110c917501f9d8204c27ffc5ab1cb13fc61978f4e89473d0c0334045894601127dec62721053a7e2fb90cc995332a42bf89d89c6715e42be89f695df297c0848a3893c715e42be89fa93c304f4011826a90cf0824433432b86561b923a4c7490e9e48e24e8c57d13c5271627e86ec81a703640698464925f0ad415d824091b71b1471990b090df0cb41784855862a24ba428c71d1f79109618990c484234b3410888db084a27e431b86a71fb60e144c8871f0e1a0fd438f835506ae011c0fe872b91d600a22c8c71d06da0dc40e68a9122f204fa212ce7f084a25f45c5906e884b1a547ff89f5058e16441dc83ab12a610944dc45919ffe27d480f89fb0d061c4c92d920f105626421c3c3c724c50dd67f5912f0b5d08461ba856b0422264473a89fd10560e1a16bc3ab05ad08462b582110d8225f47ff89f504260e1c9664375a2b627f473f915b13fa0e2c4b382110d823ffc46d859104ba0d541ba837106da08c40e68f3d027d16468ad9070870f0e2c4b38fff13ea407c4fd868304221acc4fc88db0e321c9439189a713c239fc1bac25d0e9e0d541ab822104620dc407889d115dd08469668fff13ea271410889d50802407c4fd8683070e27841ba8723076f24ec8c84387870e27e431b930e870f3ffc4fa89c5042227543a587570b9e17bc43789ec86eb15ac5428e9513f90d061188354842327143a583870a061c2c28785110b2226441db821113f21ad43ac875703a217ec26786ad1cfa0f1c1ba42119ffe27d431489ed0e82278480f89fb0e261d643ab81d10b9e17ec7f884d110aa19d443983410422269c12e8966876f16444c883870a2227b43a0850f13c2271438585030e963ffc4fa8713076e27e431487590eae07442e785fb1fe2134442a92890682269a2c8c3870a22143c3a588db06ae046c08c8e311ffe27d438583b713f218a44a989ed13c2140c38987590eae07442e78e370bf613449448675134e08043958851074626e21dbc7590eae07442fd84d1099e19d410086ac870f1d3c80f89fb1ffe27d446d83870b2227f420f83b7132244b45a1c11306ad0ede20f840f0d060fec3a783b70e1a15ac2c2862513c2191c391928a876f0fec38988db168624cc38689530c6e0edc49089f88b231d2c74f43878e9e4a5c3a885350a7616444fe8387022639fe1c28990870f1d4429d88db13fa4244014811b0076011c4c8838b070e39fc4b350918c724c12843c6370e1941f60208098a03f3a9486681d111b6407c4b3907d04ba0f3433984d1112a02fa83ece7520e327f41be89a6a03f39d480f437586ea269a7ffce7513fa3ffc837c38b12cd3aae35f8eaaa0cb1afc11c90fa9fff3ffc81189909fff39d47ff504d845e40ee35f8658a03f0e2c4fe5013a36a00a2807c47d22d12f1e2fc875a96cf072c5b34b43804644b2190ca8306422d0a57dcafb17060a9c5e3500b8ea2068a800c68314dd3fe638e85bb0ea537de3a882ec96f317246fb403980722de2170c2e1066d21be28386290802191c235886e9fe314248484fe98c6e30327f3c6bd0cbd3f5e07980f50b613f3e2e4853a97870d7c5e14fc392b60df44a54fb9999628242b88cb497870c0c1284ae9898645b256ec5c70a792b6e30c80e30c3919fe6ab8d4f1ab2130c0f983e1178519ee33f867b15be2ba433b8ae28cff19fc7dc8add0cfa2b6a7dcc6790d062b8233fc6810d0e1a24679467b8cf633e433f8cf48cf719ec3428cfc9ebf00b47af4fb1851e01a2699c02d1e21056e0a4815702b634ca7d6d07305793e460e4839d1f853e3626790c69eff41cc73e4f5f850201827acc3e5097610c27a4c58d227d0e661a283989e8b072c0be4d2d839e050a0e9c15303a6361c6964c7998f204ac5f647d79aaa351c6a48d4f0fae354211ec03d048608f435f86569e6b29a40ef895683c3033c0f04f2984020c3c1314f2399ae00f40578ec89e43037479a41a1a5b607040d04b5181ee2d4278ac0db03d93c3e26683ef088d)) (q (ReplayFast.packedGroup 6 0x138441a887d0d263f1433091ad089a1912910c05701b6070c18980bf09920a5c89192751e41486e2278d5c82a3151c0a88132a42b0f4c6a9521388a6357a908c6651ac909d60668d4b04ea03446ae809d0182015c3e382511aa20d7c6aa90b5099235947c28d58a41f0f5c6a5400f837201441b390e31dea1fc475a800f04a5438e004800b21c5482618985d71a9d4816179830b061a353c6aa81f906ce480612987a311513c9636b8f24863312fc18c51fb835a06bc89dcd4706d23552699c44b1abd15668c18d5c85fb0374695802d01c2352c0728d5d018202bc0d6814705fa353c69984b3096a15646ad8d5904ca09ac787826d06b614fc0308ec1227534ce0708d4b01ba34ac0a381ad00ee013c0608d330efe21ac8fcc3011ac9156668184b3096a12dc6ad8d591ac2156478742fd835a0bf475c51f1828e04f46a351ef8cc6358a8f0cd5f1d2a05743988970a3b7157c6b051d58972357281ac39d03a240d28e9c695058900460088013025e1e8c1264aff902e20647358ebd025e003c1264831906a20c476d8afe8f37015c3cd51cd87aa355264ecfd919393d0e14884311e8601a217fc07705fe3bd28e5c3d51a9540fe78c903ea34b40e46b24f0980323b2256ac45308b646946ac47d3835206b40d58d471a92155407b813e8f83073c09f42a98cce358a10dc02d1fc907c60fd8d4d239208046b18203089a196c3228a8b1e62355c01b845108a635440f88f09058e086c3e087d315aa070c0df8d550552352256acd5d1abe352c3028ad50bd6186a784c1fb040235348e48d630406113432d86451e122a2e6a88d4d1aa60ba41648a8aa393080c1008d51041203746a982e9059211346b1865b0c8a2a2e1418a8aa387352c8d9c3db1aa546b60fd829504c946a617d8d64a34f0f1c78351a59ac6127c6ae51a1898635928cfc3d31aa91a2e0658064893f01c46af84591aae0f846b281d50da6354c72a868b1a9901c6038849e8d170a1c8cc449f885a15ac26a845c80e300fc34583e51ab615ac25a842d1aca07543318d530e62467c21a853f0a8e150c6a38d61038201c409f849f1d2a0a5c07c85370ce63ee28cfc6d30cc6036c40c887f1f8a09b4764468b9aca198c81c86d3103221fc7e2873104da09f4143868b1a9e3534321919d83f63e628cdc0d10db213828ccc6630c8a40e492a868ca32b0a44033481f87ca231440f8ef32071464e1f283e31ab211346ab5187899a19ca881c07722053e166b186d51f5a19a4261845b1abe1cc4348887b10223b2c7c24fad84f2358a2ebc2750dae0c1433484c30bae19a42618ef31d6a3e1621880131d8d3aee068830504ee2ba2693c0cd03620b022d4c5a91aa21f1c3e888030d961a5434b8d5b0b56320a2d4c4d103a2015c6818311208a0e7406d85a91a9606b46a38eb71fa216940418fac893b026c33282790f8e1f4440188810d2a1a5c6ad849d190532fe6ae890b88a235623f4c6d50cca09e417b805303e2002c009800503f2354418882bf058a0b1c1ce83251a921fa47798781207201946ac8d2b1216358426281b71c89242e02e831109a2074465f90451aba036c25c890b0356352a440cf85098612e42628d591aba358402e888103f235441888fdf22e9220636a866504f20bdc1268d270fa222043488ecb0efe20361c68fb085831b54332827905ee391403b8075001635446a4880d049a0e7418882c70fa20b0440186950d95391617b80531d761e5c72281f103f221741638d510d9640cc73e869522c537b63328ebf1bd9127613c81a9014a050c26a849d2096352c0d581b123251276266805d0daa199413c82f7208a35443e387d11d96200c3bf86cb0d2a486424e8d571fba349e2288d2a82871b5433280a503520bdc6ae81d51ab2017426683ef230e46546aa8143208a35443e387d11072200c69386cb09161a542425195837a06d48c9cd610b5635228c3c3ef099a1b54644848909161a5426f8f8510ba20da0a1cd5d03aa356418a8665014a06a417b8d03230e35240d981b71a8e35842af85a70b463c3c0a1835b0e1a094431b87d107ee20e42458d26a30f09242d58d610362461c6a5518b90061b328c3c0db05420d5c8dc81f6a30b357433082f71d7e3ccc8c1c4b91ac93afe000800b1d7d45fe03c84b31e653f364f3813e9f1b01a46954f2b9a8e413c79547e59ac60756146866305f61b5c25a81d51f1a10c20eac6d705f6198c25a81d51f1a10d20eac6d705f6198c25a81d50baf224436641d587c2355c0098007001a1b5c17d80d10fca0c941d882c70cc612d402a8d011a0a1e0475a887d00ca093434686911a56353c321803f22fe35341648d511cf61a547e6880310121e6441884e103aa175c2b990a2a2ff0a547a947e58cc60bec36b84b50fca20243664f1b9aa60bec36b84b504da03446b18f1b22fb20643c29039000e019278dc6631e3545d61ed8d4aa2df09f46b1516d8da61b546ae8d53061a22ea8b4c66907c2130c21b40838106069a374c763017e433426586e898a30ccc37680df0545254e39f8c5092a325444a9857912b5459e1aa835722cb011c08f511f871a27fa4c4c98907060e345cb4ca78afa15fc65350918d760cbc84845598ab23a8269bd11f04d134c66988d37029a3662698c15d1a61447e88f82a29c7f25e471f416f8b7e05ba628c7410e86) (ReplayFast.packedGroup 6 0x25860598d4f04fe359404f80a70166353c0d484c51eaa35840e781d11e56355243ec0a70166353c33384c104a235840e781d11a8e04ce1b38d5481df0b1424483911f3d02ce05980ef1a9601c40e090b51a5503be0778abb02ae02ce099879d016635548e581c101a207c2254c0cd01920e966a580711a5502ce07781cd1a8e02cc6b24269835207340e481d11a8e03ac8858d60826703bc3bf8269026634aa134cd6301de21f41348d5305263ebc6a6426981923ec20f8c1c1037e351c7668d48829f01c48e1413380e22eec6a540ef92c221f46a38d65026609a40774133829e35641d28132829f01c46a5887d017607c48d9413395c60d6c0388d4b1aca351c0d484c3029e0a1c6a980cd05f604cc254414f815a3c22077cd4710fa06a4695919901de031c66b8d5f15aa053c735878300d12f8e0a68d2a874b351c03881491a9503be6a581c31aaa07146b081bf1a9202e41d2826504c619841ad8d651d9a131418387a501de21740648be2874b352c0e18d55037e352443e8201074a354266bcd651a56051c063887d03523d541348cd70002000c0168bcd1a9a0bec18091cd1aa643546a84cd7828e21f413480c70352335c030800920f1335e8cc804f10fa06a406382691e2e3b3c6a483070392355256acd5f0a8a4692099c87d015a2b546af85471d92356401e803f08a235346ae81331ac92b562298d590a9235840e88ad51aa92b8e05680b921ad21f605c921310fa335c571487da426485443e8d46a42b488c90a9212a44709b405c826303f62b8a90ad21504be049c6b1828724430a346a95215817246b4571cae31a99484e6b182911a5525860e681c112c146966b081d1234946ce14391b2a34b07144b0d1cd1a950e961d28960a333055c6a581c1216b05346a34f55898612e490d8d5897c72f8c6a948818a9210d2059c26d1102070c6a580b3028e2aee5dd8d2a910335544408aba9b0f1a346a54d2f8efe1e743104abb9a5605346958d55060e47346a581bf038a35246b084c5157600b46a6829301de03246a94abb837e03ac1368d870c4102ce0e48d4900ea2eec69580b3157634bc85a4bbb852e46ca55dc1d11ac213140e48d4900ea03ac0d480b91a56031c0598abb17763562059c0b31ac509a61ad80ad0172098c794826903f635446a6807706023b746978f551a553b761b08d54895312a476e8077001a354421b866120f542d60fd8d4c916b11246ab468d87ae354a077c0ef00ea06a41b08bcc816702ec05680b9016634ac04e8301060e0bec6a88d551aa6080485a81cd039207446a58d471a9203ac6b0814721aa3534016828900c23c5c3bf878506b61e7443f826b116a443433085451ab2357c22586450d1a113c3698d5ca1ab3abc1e2905a977701d45dd878f0a8a00bc6af844b1aad127602e80bf208a0c4c1868d511a9e354c03b81f92422032424e90d49feb0c1425886cc8947198c25184349a5f070c0e88d4b1a5e35827aac2571e113c8669d8d5523f23544053809d05e6039479888bb098e35646b28d5b0cc60f947768d2b1e423ca4757826d04363532790c3691a8e05347a14eed84020a5c794887d050d34ee1838d6499a7133c6b0428781ba0a5c18582651d92358c01e803f262600fc01e86451a9a351c0388d4b052e0524143896890fb01c4426cd4b10130da48e646c981c23d5224cc4b5005a1a2c3c388390f0a21fc3bf88091022032c6b286d30cc640e426f868d1dda0f8424c882511061b2436683011fe910261b4919e8267052c3028d57006e04cc6ac84b9081234ac69d880f8da6358a204c0cf097246cc6ab8209052e0c2c79086d109c220d4407887d109a356c8c984091ac5213626681f104ca358c33086450d1904ce2a38cd3102e206c735884d0f0e1a2c69580711a9606b4302814b02660df42c04efb852e1f963f28d52994701c48ba4ae3850e358a56ac071239509d66ad80db87ca10c2068c3611a8d01c613a815100e203446ac80db1ac60a5414b8d532332355a038cd6301b62b546af873101a235640388d5d08ae3e2c3228e9515be4c4c571887b8cc6359206dc26d1ac63e2c1438d4c81a305440688d5501b621ec6b081c509a23cc490a4881852e485243dc5cf02a203443af440b88a635620a8c15104eb11646af8d6308ae11346ae80711ab105466b18d4f1aca1994182815104da328c56a8d5f08160a646a987310d2221ec76588091786093413a8d550fd21a544404ca39aae358c6a7866502a209b436986d51aba354c14c8d4d219e1f4440d84511ab20f848d241519a9e358c06d8d6502a2354c72a8ec91a9a00fc13986451df61b4c33f849f88a235720a8c1511ab2358c36a82791f161134205cd4d0c8a3bea0a8cd6304f22b546af80711aba115c6ab83e10cce0bdc06d8ec91f1600ac6a6864503e6102a068c15101b63b2418981c301b6015c13682971aa6358c06880bf1ab2015c6b2849f0cc61b546ae8fdf08b6131c6b08d5f1ab61cc42a18ca324aa1a420a8c03d007e355c0a8826d052e354c6b180d11ab246661f08d650daa46620a8cd630626006413183691a8e0d6c132866100ae036c0e180bf096200fc6ab80d11ab2127c1f08d5d08623f7c40b845b1ac239ac6af81bb02a1034602b80db03860c4c05f84c91aba359436984d11ac212c49108d53051a034490987310bfe))) (q (q (ReplayFast.packedGroup 6 0x163e0e1836901f2340c3868139004a19ac22384d10ebd070e07c80231a0609ac0e18d59043719ac38641c3804609ac6b2866104c603dc6a480a3085a163c0e18d2b103e1eac0db8d61099e132c6ad8d5d04363c6a40fc4c301d2008c0658d5d098e132c6ad8d611ac60f942cc8431103e204c6a887ad103a430c239839123a51eae0e18d2b1aca130c136866100ea1dca0e1c42d00e2070c8e1458f80463594131801d016602fc2c78d2b1df6037c6ae458f803a02cc05f80c1004609ac6b284c304c609b433080f71a9201d40518773003a02cc05f81b7035635846a5904b20ba3c6a051c0a31ac90b866ae904b01ca037c6a58d531a56051c7d840a7994634aa051c0a31ab21eac63780a7013a0bcc011830706020bec6aa8d511aa6163c6ad83e504360da46a382e104ca0a5c6958d63029a198c7a142e19fb6097435782e08437356413582631d5e198413681c31a9a086c695458f81461eac63782f30046163c864826a8b1f1eac1808d510d460bec6a983071aaa028c637809d05e6008c681835b06d21c346a380fb1a9219b4132907704da0a5c6a68d2b005a053478b40a39aca0c1c6aa889f05e602cc17d8d531176357446e8d5b099a007482f87ab06023544351813318de029c051809d01d2340c1ad83690e1a351c0e9851f025a32243d3880f0916163a46ec7ab18de028c04e82f301d2008c23488dd06b634ec6aa83691a82351c6b2830105f635446a98e7d20b61ad46a68fdb04ca0a1c1368d2b029a00b478e812c9bdb0e746a44d41878e237623487ab18de0bcc0128017003a008c0598d0304d6098c31b8fdb04da359446e86b31ac60c1c17d8d551aa645b445d8eaf052e1c346ae8d4d1a5638c4016846f0856355a3d5cc6f05e603a400e802301663594183830105f635546a88d531e0e39ec1ce839105be35246a68d4104c609b419682971ac602fc6958f21005a357424c868b1ab21dfc26884cd0f5635848618d5a9a8331bc6b283011aa23c1c18383c71aa9335e07b8369074131be6a78c19860a3592238c15d1abd0e9625c84d51ab636241d2869707c611c25ddc665060a09fc12687d110063fd2571c6971aa12b5618285490cd248024b0c4b90986357445d8d589217352c0d6812d06b6227e1ab8e75165121f60dc80510196051c44f88bf0efe1e043ce812d001221f245fc0cb1e21227e0dc805101960004001812d1db621f66b2885f89720c1c77a484f84ee31ba418cd5923de35641f084b508623bcc41a880f11911efe6ab8d5907c212d402a80cb0166133c6b287bf1a96306402b80dd0f363cc479b830d1a9e35446aa8669035e426c17f47bf9ab212d406580b300e203846958f311a9e19a418281f08b031b5c6b2442fa336358a205c6051ac6460c8cd43a5819613546ad8d8909661372155c0cb1a9e35640f98ec70fa220e40388d4b101e44aa134c0c702b23c420f0c7d11d96206c3bf8431000e019a0e1c2970ce507066b184991a9906a618082aa82a312e40a8413381660bcc17d813282a306b402880cb0c0a1b4c41884e082671e6c6a940cf9d7a17b2066cee31aad02ce0668d5d016612dc8d240b3819a35740d480cf1a9605446aa81cd039207446a380eb1ac205240598d5f0a8a04bc3d3885f0bb502ce0598d2b0266102a0a8c0cf2395052e0a58d5e8167033c6a580cd1aba032c0598d4f02a201d400080091a92071c0e48d471aaa051c8a78fca82a303346ae80cb03c202cc6a781a91ac609fc79983031aaa07340e48ad51a8e3524034877f0f3a3e0a067c0cd1aba032c0598d4f035205440e081c31a56351c8dd8d548197032c06783a483c302cc6a792111ac504ce0668d5d0166353c25a81331a8e07340e08d551a960c0c06781e11a560aa43b7824f84fe358a0f8c27b0edd07860668d5d096a04cc6a381c71a9201d40d480b31a9e014c0e08d4b019e07346aa83030152216c77a8ef3039e35841278d5f0a86176a099c0cd1aba12d40598d4f00a606a40998d5f03c2352c06781f10a9235840e881cb1aaa3524075830306ce01d477a8bcd1de6051c695824f88b2358c7ba8d5683e3093c0668d5d03c2352c0f88d5503a2358430184b5035210d47d98816849f02cc1548d4e83e303346ae81e11a9612d406780b31a9e0c0c154800e83c303346ae84b50166353c0a881bf038a070c6958d491ac235540658549117d04ce0668d5d096a02cc6a785470266352c0a881bf038634ac6a48d55019622fa099c547019a357425a80b31a9e014c0d48d05019e18140a581330f4e3b6c40d8839109e1efc217843520ce44ac2c081e1001a0ecc77a82f7113d03360598d4f1ac609f40664133829602cc6a7912d04d204ca066c87d1ac607c469580b31a9e03346a381cd1aaa242c5e140cd83e234ac43e80cd1aa6358c0598d4f06ca39546a681f31216093a43ec7d11036358c0f88d2b0166353c22d845108ae357c6ac8d570cce3f8c2a1854712c23582066cd6303e234ac0388d4b0166353c0d4827905ee033422d845108ae357c6ac8d570cce0f84775887d09821f446b0881b039e10cc2a38d469217199c4854961839e351a0f8cd630166353c13f8961018e352c0e081bf0386351c6a48d5506ce46640f88f0d1cd600146a04ad5838607346a581471a8d25860598d4f12c206a46b2827f060a37b255dd0730589) (ReplayFast.packedGroup 6 0x14fc1b080db1a8e06e405180e91ec60c7a18cc4cd0583036c6a381b9014603a40128367055b076c3fe83c283b73b6c75a81351eee17b20b3c0db1a8e06e41dd82a501d205840b381690b2e0ab40ed8d4f0582356c64186951f5a1f5a160c0e901b6351c0dc816702d2028c03b8597055a076c6a7836703f2014401282c1088e14fc3f888a908da3bfa160c66106323592156c4d1099a35842cc8d5a83b701dc05180db1a8e06e402882a502c2076c836885d1aca07c4330866b2086358c6ad86d50d2e1b2a0f8c0db1a8e06e405180e9004a111c29f83610fe1076e2588d65098a12fc6b08d5b1ce232da0b3c0db1a8e06e403b805101461ebc3d887810152359425c8d5d089211446ab8d2b02873f746b140db9aca036c0b38d53061a0c241858d551aa2353c0a187c903b619841af85ec83b7050c3e480db02ce354c1858d4f061a35541848d5103b635641af88bc83b7036c0b38d5301ee0c3405e8025088e39c43af414381ee352406d81671aa60c346aa83091aa20e4c1858d4f03f2050c05e80a301d2009476b87ad055a05a434a86970b2e12246ad416781b6059c6a781c38626467a0b3cfad0286036c07b8d4900ea028c0b38d61098a31bc25491031aa20c448938d54836b175c7c28d5c82cf059c25c8f55098623746ae8d5f1ab2198422484511aae34ac6b186d51fba1e1443f8fc482cf12a40a181671aaa06d46958071241d06d60a180f71a9201d405180db017a00940da8d590cd2449a0dac55f088e1984799416789520b046b1414381b602f405780f71a92028c00e809b014a06ac0da8d4b1aaa01c482f83131aca34ac6a98d4f04ee050c5748d58828702cc077c49d1ac5036e00e80b30386353c06d80bf0182076c6b281f11ab603bc6a580e30d92354c0b381431ac5059e00e80b301b602fc0778d4b209635943648d530dae12e40ed80c102ce35540e18d4f01ee352403a84711c8903be0f88d5b1aca070c07788dd1c521f62077c0f71a9206ac23881f11ab635940ed801d0166036c05f80c10386353c0298075014603a4012802301521e5c3d8885d22061b3c6a8869501dd11c66b281c318de353a0f8cd6503b6007405980db017e03040e18d4f01ee352405184bf03e2356433484711a9606ac775447181820f4e0388ae91a5507c66b284bf03b6007405980db017e03040b38d550386353c02980f71a9203e405180251a0607c422386610e1a18dc6b1916d17c21b340d588911a963ad4364824d0fd2354a0f8cd65097e007405980db017e03040e18d4f00a603dc6a48075014614fc7388d61036e1664054885b0bb9076e06d81c31a9e07a46b140db8386353c8b781c31a9e076c06d8d510962014c07b8d4900ea028c0f88d5909a213346b08d5b1aca06dc2cc8fed0d2e1e643bf882307a507c60e18d4f03b6036c6a88d6503f212c407b8d4901463b1c33487d12206206c0db84711ac20f942678d5a83b7070c07b80f90196357426584c70b6e076c69580c9018e354c6a584e91f81076e6a480cb1aba131c6ad84cb1ac216642648d6500e2067c33980711a96353c0658d5d099235643348a6303b613a466840db8962070c6a780f71a92028c06d81b7035635846a584d100e235946ac8d2b0cd207c206dc4b10162070c6a7805301ee352403a80a30f2e3bd475e8ef31aca036c26684cf1ab219a423880131d8e09b47d68d53219a0cf2238c4b10861036e07b8d4900ea028c25881c31a9e014c05487b11aca3bd477980e90046356c23882c50722430c06d44719ab6359425880750146014c3cc88231dea1e04779869507a6166406dcd6109a2356433480da87a712c423983e507c635646ab844d089634ac6b1847104fe01a20f4c0b304f209fc6a9879b1a55059e07b8d49036a0eec0e18d4f014603a400e8023016635941e980c1019602fc6ae84c90996131c6ac8d611ab619a42cc81671126208476888c50d2a43446a84167819635742658d61098e356c2cc809f0f62216c0b385d9030e17f40ed81e91a950f4e6b280f71a9206d40e18d4f00a601d4051858f11ba1e5c0548ef51d7a216c77983d30a7e176c6ac8669086e004c3ca45db8a7e03dc6a481b5003a02cc2af85571ac2357c46185db0b2e16646ae8d5b09c632221e9c0f71a9201d405181b50386353c02988dd0f2e21746078d6107a631be3328d6287a7028c768869507a5303e0e18d4f00a603dc6a48075014606d446e8ef51de61e5c75e80251f563564334835f04a73e2412948dd81ee131426184bf1ac235646ad8e711e1d0f4e07b8d490776070c6a7802321a235441af83d28b1f359407b8d49036a0eec0e18d4f00a601d407c80a301d200940118d030e1a18dc8688d5103f20e4c2c782ad0d2e356c3ec80a90f6205a42cb8e610ebd1f66012801d016612c425c848509c635722c7c075014603a43ec8ed70f621e440b484c3097e165c6ac8c831ab50f4e2f687cd0ffe303a0e1c0b31a06070c1b48d550b1e09741e983d51aa6207e8908d4a8b1f070c1b4801d0166163c06080cb017e3574265875e8b1f03dc6a481c306d235542c78d59004609946b28055036a01d4051801d0166130c05487b110b61eac6ae881f017e227e82580e52385207e6ae84c3036a03a46808d05098e132c6ad8d610b32059c46185d90a86296a3d5c4c304da3bec69591ef0ee5)) (q (ReplayFast.packedGroup 6 0x35640548d4f0cd2036c6a381b301d202cc184830d1aa235540fc920507260d9c56a853f0a8e22f40a18d611abe1f2406587ad1aba44540b44151819235640548d4f0cd2036c6a3815106ca04ba0a8c0db1a8e02a46a78365028703246ac84c301b6351c0d980a300ea01443cc881b0f2e3af40548d4f0cd2094a097c0c91ab2036c6a380e9003a02cc06080cb017e357426584c71ac239b46ad40a98192356406d8d4701d2007401180b3025e02a406080cb095235746a9830b1e623d2c13584c71aca35841ad8d5b1ac6198c73640a982a2036c6a380a9061e0c4c1858d511aaa354c1b081428153359403a80db1a8e06cc051805102c204bc0a880a91cd603246ac80e9004602cc135826506b61eac3f88c9701fa357429f85471ac2147c6af84cb0c2217ea0a8c0c9234235620a5c61303d9050e0648d5901b6351c03a81b301d2028c3f885471abe15246b080510f221eb40b2818707ae3d846a5412f82c2032406d866d0e1603f2064c143019203446aa40c981b6351c028812f1a0603240a58d4f03e235240d980a300ea05443cb885d1ac6359433080b322da1b320a8c1510192052c6a7825b003a02cc06080cb017e0ab62648d5c83e303ec10d41db81b60d946a341518286036c6a3815103b5059e18683111aa635442548277220505460a1835b00463c1479482631aa6354418984a902ce35520a5c0db1a8e0d940a1412f825e34ac6b2845123a904be06d8d4702960534097414b8962050c1ad80230166052c0578d63051e09fc6a98f311a9d052e136826302a104be097809f00d104be2ac84b101d2029406d8d470efe1e74097853f0192050c059844f1abe358c2a28d61019a354c147814b09f617ec4a08e95042215b42b989de82971dfc765809f0962050c00e80b3017e052c6a78313195635546a88167877a059a0a5c0c90cc2050c06d8d47003a02cc1b387c71aaa41146a840cd81b6351c00e80b30815032606d8d4701d200940f884470a7e052c6ae844f08a234ac82780c9014a027c0978ec10199032601281f1029635742288d2b0892355c017844f01b6413c6b184470a7e351c074801d01660b2c6b081bb025e0ab473580c101921e0c05f8d5300ce0c2c13f8d4e8597052c6ae81f10286036c6a3801d01660b2c6a9840b9f2e03946aa8f3106ce353a165c1f1029635742288d2b1ac6036c6a380b309520a3c15681ad0372352c6aa904b093a35920a5c02503e2111c28d814306b6036c6a380a3003a340c2058d610aa6052c695904f08e206b40dc81b31a9635546a4905f1aa61c3481a862505963542274c02f019611bc26f8d5b09161b9a165cd2b1abe032c26a8d011a0a358c2338fb10db20a3c1fd87850fd621fc19282cb05921fbc43987310c961a4a238c14b1a56032c8c182ac82a3093c6a7414b804a07c4223840b1ac2154c6af853f01b6351c05180710296352c6b181511ac9102e065802503e2111c28d80db1a8e173c0dd84b7055a34ac2298562855b00940f884470a7e036c6a380a301d2102c09782ad1029102e06d90b483e3050c1ad80db1a8e008c05e826b03b70d946a7414381b6351c02880a301d2050c25884d1099a13246b08d5b1aba35940dd807901961e643f888390a8a357c2258d571ac61b4c737414381b607c47358783081634ac2388d4f03b6354c160904f0896050c6ab42c189523ec46b140cd889e112406641db8166076c18582c088e3102c69581f11cd61e0c3d28ebd014611cc2388d53013e076a205c1f10f4e20e4038845108a6352c6ae8d5f0816354c8c181da88e3028c1278470819b413c066447188e20192239c277109e11c6002824a83e3036c6a380b308e2355423980a5037606b40ed8d611a96354c0388d2b03e2353c13b858f09d2412c077c0ef1ac9163e06d8d4701d214fc2a9904f026113a60ed8d5301460094223866104a235943e886d7231507c604d831303e111ce06d8d4701d204b40a58be288e3036c6a380a301d200940dc831f025a14fc2238661029634ac827844b089e355c6ae8d63230600bc06581db0632354c6a786d9051e33b419188e904ba244a18cc27f1d7e389a0a5c07108a6052c6a541db81b6351c02880a301d2009418c830b061a0c246b28d4f1aaa35440dc807703b63bd40658d5d089e358c33285ed1d7a11443d28d2b209e3f2a236c7a30bd90c6606d8d47014603a400e80b3017e1e6c06080e11a56352c0a381ad025a2f34156ce6b000231b20f8c01d016602fc06d8d4701d200940118d03037606b40d98d611a9635240388fe11a56086c132844704da14fc2a9904f203e01a20b3c07701b6351c05180e9016606e40b38d5303e2353c18582ad1e621e6c0708d2b1a96051c0688bcd058325846b240d181b60342156c1671aa607c46a7830b01b6351c0dc807700a2028c01184b109a2133405487971ac2356c6b287ff10ba1a5c84b835b0d9e198413541f181b6351c0dc807700a2028c1b382c1096213440548d611aca1ffc84b416781b6351c0dc8051014603a401281671a9e0d9c15684b109a241b46b083191ac9059e0b38d4901f6036c6a381b900a2008c681821b03e202f425884d104d641b46b08d6506b60c66400909683e3340c0b38d4901f6086c18c8d5b00ee07c425f8d648633059c6a480fb01b6351c0128d03099a0c646a7821b088e) (q (ReplayFast.packedGroup 6 0x353a068c817103639ac3c3910d00064652033cd2b0952354c0658d5d013e0034059830b061235946a78d510cca09fc3e387d11036019c6ac903920ce07841f0853f1aae04fc22a904e80cf34ac2548d530616353c13f8d650cca0c246a887c70f9a216c3ff830d1aaa019c007c00d016604fc09e853f0abe0d6c6b0909711861f2c1c88597001d019e6a384a91aa60c2c6a7827f1aca19941848d510f8e3b2c3bf87cd1cd60c346aa814d0c42000c03340cd9a56031c6a580cd1a9e032c6ae809f04da02cc6b2866517863b2c3bf86171abe057403381e1005e22d46ac40cf816603040658d5d0952354c6b288bb017e3564263903907ca356a066c4a91aa6032c6ae80c104da02cc1858293052e3cc445d8d4d1a56131c6b28d59005a031c6ad8d4b07ca40e440d878700ce057430b8d5e81930c2c13183691a8e05340648d5904ca198405983e1005e35944b0843110361e1c03382911ac50326185826306d2351c132835b0cc2016c00680b31a063edc10d8d651ac60a1c4b0916d1a5622ec014814d0522357401580cb117e3c5c3c287871a9221fc41c8fc509be357c245844b1aae362426685ad090502a61868e8880c71ad4178400f830a3522006c0c91ab246846b2800d1ac2003c068812f015235240648d5901b6351c00b801d019a354c7ad8d5d019e09b40318d4b177a34ac051c0dd1d91018e067826d001e00346b0801d019a354c09780631a9e028c0648d590cd201c482e80e11a56133c5a5833d20ce09c46ad86d11032353442e82df15c61b2a067c00f001a35840648d5900c6353c33480d1025e036c6a380a3028606b41e98d4a819b03246ac80631a9e19a40068d61001e034409780db1a8e028c00e8fad028606b46a580711fbe34ac75d8d5c801f04bc0318d4f0192356406d8d470146052c0668d650cd2003c6aa830d0622354c6a88fad24121f1c6ae87d1103641a48b48d5b1ca2355a066c0bd025e018c6a7800d1ac203246ac80db1a8e03a404d80cb095235746a980cd061204d46b28d510f4a19a4067414b9aca052c0548d49001a35842d58d5b0b2e04bc0318d4f0192356406d8d47014619a40078f391aaa1a5c1888d50829702f4097800d1ac2036c6a380e90136032c2548d5d1aa6033418481351aca35443cf881d029504be0318d4f001a35840648d5901b6351c059853f0a8e357c09780cb095203446ae8d53017a184406683090bf635946a886690bda43d40a5412f8192356406d8d4700c6353c051812f035a352c0388d2b1aca09ec574412f81b6351c0318d4f06ca35940318d4f0192356406d8d4700a2028c334812f1dea3bcc75a8252825f03246ac80631a9e19a40068d6101523524012807700f20cc46a88d5b099e16ac24486a30ce9018e031830b1aa60c4c6aa812f241d052e0548d49019235642cb85ab118a356a097c063061e354403b80a30616354c25480db1a8e01441898d5503721e644118d65017a00346b080a91a9203246ac812f0a7e151c6af861302ca39646ad8597118904be0388d2b00c60c2c6a984a901b6351c1898d5503720c3c6a88077015e00346b080a301d202cc40a81298296413a031cd650252018c0068d6101a203246ac80db1a8e03a401181511a5604bc3308435102e206c735878702ce098c1ad814d0261059e06d8d4704da0534034412f82a234ac0648d59004609941368f1b20ee0702094c063001a358406880a91a9203246ac80db1a8e028c011853f0a8e357c09781291aca054469581471a96184c0b28d5b00f223343d5866104c904be031812f1a5635940a8c0c91ab2036c0118d63050e07546a9412f8192356406d8d470a8e357c29f8063001a358406880a301d2008c0a8812f035a352c0b380b1001a358430980b303d9059e0648d591aca007482e87e482cb133c7ff4151801a35840548d49004a02cc03c80011ab63c4426785ab09061e1c2fd848b10723cba097c051179a1e643c7835b1036001c1358661115d018e0068d6101a202a46a480c91ab2036c6a38051014600740598d5d1fbe132c6a580bf035a037c695814700c614fc2a38d5f0c2217ec2d58d5b00f221ac3bf82e11ac5018e0648d590146018a068c01d0166030406580bf09963572006c0c91ab2036c6a380230a9205446a7800d062603441ad826304da359409784a91aa63abc14b8d4d1ac634ac016814d094504be0548d49001a03441ad802302a2353c189826b206e354403b8d650cc2098c06d8d47037603246ac854900a2028c074801d102a1e643d5881b1aba12f46ad81491a7e352a068c1511a9e003418980db1a8e06ec0648d590a9202a46a480fb014603a468180d10fe201dc03c8d511ab60e7478386a30e190346064812f1ab100360a88d4f019235646aa80d1001a12a46a9830b025f35948f7812e801b35540648d5901d2036c6a380d1192e1e9c40d8edb02a2353c0dd854900a2028c01187f105fe00346a88437061e19841b7826a82a3076c0a88d53019235646b2866902ca036c6a381bb0a92028c074812f21c61fc20b2c0c91ab2036c6a380e906120c346a88d5506ce11b464b41519aca12a406d8d47037603246ac8549014619a47d681439fde3b5421b40a99aca02a46a780db1a8e06cc0648d59014619a4261815102ca354c25481b5028634ac1b381671aa905960a880bd0192) (ReplayFast.packedGroup 6 0x340598011019e206475e8f870279014e0298d6480e3476c6a3405380a6358c02b800d013e198433286631a9e356483d8d5108a2357406584b90da601c46a6803d03f600a41ef83e707de355c4198d5a80e3358c04f86631ab219946a7866100a601c405791c904c901c66b18053013e19843318d5908a2357436984b9019619946a7907b1aa20c040388d4b016611342298d571abe181427083a5106e13343f58f311aa60a0c099c2c90649027e6b1809f0266357422b814f1a9e06a46a682730cfd06a60998d5d013e35642618d6300a6115c6ab83e10862206475e814f1a9e037c02b80b31f0a354c0d48d5104fa1f1a0d4cf3706120b7c2758338829f06a4198809f1ab2130c02981331aba115c6ab83e10862206c06f805500e2352c059907b1aa20c040f491fb0f3212a46a98f31061641dc2758265029e089c19c41e980a641ec6a88d6322ae099c6a982e91a9a0a0c1648a8c8353027c02b800d0ce606a401e81fb0052078631c866c8353027c3398d590986358c02981331aba115c6ab83e108623bcc06f805500e2352c02b80b31a9a4c4c0a78eed1e5232ac6a984eb09521b5414188e923f60bec77a414f9ac6014c0998d5d08ae19146a6809f1ab2130c6ab83e10862204c76b80df0166354454581f51e620c2c26384eb1ab60ce416381a8826704cc6af809f1ab2358c0ea8d530da6032c0388d4b08b2355c0e088311de6358441a87bf029d04ce0f48331013e35646b186d30196130c02a80711a9644ac41a88391de610c421a83e50a7e150c2a38d5b1ac2351c0f084cf02661e620f4c09f1ab2358c0ea8d5301ba1b4c06584c300e2352c05986731e6207a46ab84591abe44ac41a8ef3086210d41f2854319a6356a0f4c09f1ab219cc6b180b303aa354c06e8f310da6032c0388d4b038220c47798d61106a133c0a7ce6f1ab5027e04f8441013e358c2648d5d0da601c46a584d11ac2180c0a78ce908a6186a0a7c09f1ac613246ae86d3029e07c40388d4b09a2358430184cd03d209443a886bb0d6e1ae435781a716b6338c63e8ce714d20ee410786291b120b72128c6e30ece0e2c67541f180e2352c2688d6109923574301805308822b8456b81e9a3561dac48f414f813e13246ae8d630da6014c18a8323029e1104570414f862a13246ae80bd1ac609e46a78441014d027e6b1809f2442027c05980dd1e6245bc6a7409f8166027c6a78ca31aa60374798409f80e2352c04f8d61029e3554346809f1ac201c46a581b1098a04cc02b80b301ba3cdc6a891030196127a0a7c4c51ac601c46a580b31a4e354c186879a813f358c09980711a9602cc04f80a5035e06ac6aa8d4922da16a204fc14f0266015c05980dd1e6e1e6c6a8830d1aaa0d7c3e387cd0ffe1f2440e800d01661f2c1e18d49072206142cb85ab1ab612fc8c988c680a7014c0658d5d08a2328c6a980b300e2352c04f879b061a473204fcd5904da328c6a982991a9a0a5c6a78d6300a6032c6ae8d650cca433c3e8881b013e131c13a40539946354c14b8d4f183235946b180b31946354c0f4879b09620a5c6a780530532353413680711a9619948678eb503e23bd40d88d6109961f4c2688d5d0556357a0f8cd631a9e199403c8331230e356a0f4cca31aa60a5c6a7826d1ac601c46a582f3061a0c246b28d551aa219940d791030972130c65f41e19a9602cc0d881ab1ac235242678c9d0b5617ea0e0c4b51ee5029e6a986d9095213346b28d5b014e07ec1008d4d1aa20a0c3ea40a7899a356c2688d611aca12a4006826b04ca09b40ed81c1014d076e0dd81bd22750706027807905f612c47928ced20a600ac1f38e68836b05446b084b7019641dc6a6802d02d213346b28d5b1ac60a24369806508de1e1c6ab883909c217fc699415189a205a40da8d5f09a2016c02780b31aa60704223855f1a8e413c160878103b602fc0a88d6283b7032c189830f1aaa35446b281b900ee217a0e0c0cb07be0f9c1f78d571ab612cc0e0826d20f635446b286d7106507061f38d57005e0fbc6ad858108dd06d6268844b0aa6355c787802f1ab6358c0b48d53051e1b64237416981663cc40b3c0e11a96055c83b8d4d005a03846a580e51aba0304006816722ae38ac1368d5100c2359417e8787101e351c41c88c91f4a35820b3cd6301c2352c0b388091a8d059e06090771a9a0a24034877f0f3a03846a5835b05fa3b346a88d4907aa41ec1008d55065a40ca0a8cd53051e017c2b580af015600346818d3707b6352c07191e10546095481f8466829700b4060826900ca352c14080e11aa504be13b82f70952003405987811d6a01a4239904f06b604f206dc4d504ee12a48c240d19a8e06e4795409d8c62197204dc15d00d1001602c805f0952354c0658d5d013e027405980671176033c6b28d591032198c75e887f013603446af82910e62128c347802b000a00b4321824d1a9a353c0fd82931f3103460638d4b019635740598616813700340598f8e802312a46a980cb1aba02cc02f80671176356404f809d1a8e42d400885491ac23d2c02d82911a9e199c1b281e104a1004685a8d470952354c0658d5d0166017c03388bb1ab2027c04d809d01a235847a584cb00b6353c0f4866700222bfc21840d1a16a351c2548d5301963574059805f00ce22ec6ac809f01a2033c440805b0cce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184825800e802735540298d2b000e351c0a680531a5600240038d470372001406083610135002e0038d471aaa06e400280c10156014c695800d06b6002c6a7801300ee01e40048d511ab6080402c8d571aee35340388d5d209603946a58d53028e026a038c00d00ee354410080791ab600140558d771a9a01d46a4800900020d6c0038d47037203040298d2b09aa01c46a980e70136413c04f877f0f3a0c7c29f844b1ab2325c6b0861302c9027e0298d2b0502019600280c100c9026e0968ec11ebd01c60038d47000a014c69580e102ce352c12e8147050a234202cc013001200041ad80071a8e06e400280c100a634ac02c8d5301c2352c0a390791e2101660098009000e351c0dc800500b2412c907405986b6001c6a380531a5601643ce814d025901660298d2b0efe0a2c0664013802600146ae904b01ca361a009c0071a8e06e40298d2b06b6004c7728d52802700140298d2b000e351c1ad80e110fa352a005c00704920daa003c00500a634ac00380e11a96055c0388d4f183201c46a780131d9601641ad809f04da3cec6a88005000e026c05280e11a9603040298d2b009e092c005886b06da06ac6f6409f80e2353c0298d2b04f6027a052c005000e03946ae80a5096a12dc8ed8d58813f01c46a7805906b6004c76587fb000a001c0708d4b1e76354404d8391013e35540d783030785027e0528005000e03846a5839d06ae067c0fb8589128d026e0388d4f00263b2c02c835b1e76354400280070182014c695905b1a9a3064789407180b2001400380e1109901a62a8846480b302cc006813c8027001400380e11a96029406080531a5600340598d030efe004c6a780691abe154475080711e0a47c402c4071800a001c0708d4b002620246a74069800a014c69580070026353c3bf80e11a960304055800d1a0605640a58ee31a9a355c02ec1fb207d004e3bf80531a5609ec002800701c2352c06080531a56055c0344007814a001c6ac855f1ac2155c6af80531a56354c02e8d4f025e20d40098d5d096e17fc21740139aa600140719174800f354c02e8d4f05ee014c6958277014a14fc003877f10223b2c154824d002610ca003c00d016604f40298d2b1aa601746a78277014a14fc00280c106b6001c6b085550135001e17b80531a5609dc00284c100e206c46a5904b0d1611cc0038fb50fa101c600280c1014d01766a980b3001a102409e405984da01a2002c00d0166027c6ac80cf000a13446b081bb1a8e04fc067809f1ab200142688d610376031c6a34005819e014c69580b300e2351c0dd81ad1ac2352c094809f1ab2014c69580591a9e033c0388d4703723554059805d208a3544002877f1d963352038c071014b0034059813e800b014c695800500b2353c13b84a900d1026e04d8d5e80e301c46aa80a5013e35640298d2b000a01646a78277016603ba063c0c71aba029404f8d5900b2353c00280531a56155c2af8d5f1ac217fc0978835085d01c6067809f1ab206e40de8070819f029400280591a9e0bdc0298d2b04ee12a402780cf1dea359406886611d7d034602c8d4f18de0cc2067c0531a56001402c8d4f04ee031c6ae8781019a355c04f8d59089604ba066c02f0d15032e0d68d4a818f359404f8d59014a001402c8d4f05ee014c695844f025e358c44886d50cca1b32052c09f1ab2017400280591a9e0bdc0298d2b04ee12a405984b1018e0294068904f1aaa41146a891831aba35942248d57005e01843bf8d631d9619943e340a5813e35640528d61096e486a052c09f1ab2154c90d80531a56029404f8d59000a01646a784b31ab6036c78740c7813e356400680b3027e157c6b084c51ac9029e1548142813f001402c8d4f05ee014c695827709522ba46b240678b4a05fa02cc0590386001202cc05b000a014c69580b300b2357476f8d5b013e35641458066813f01646ae805b01663d32033cd6307ca001425480531a56359433186d522fa40e443f881b0d221e1c406405980b6001418a80b31ac602fc03380a700b23562033cd6300ce11046ac4067800a01660ea8d6480230bd409940059aa600146b1400fa3e2352a002c0531a560014330800f1a9e05a4008887b1ab100460298d2b036a0ab2007d211000b001402d805906e2001402d80531a56353c02c8d47029a0d9446a400580a634ac1488d6500a634ac05980050022353c3398305013e3cdc05f8d5100ce0c343e38d550f9a3b2c3ff885b0efe01a40078d47209e06e41b38f550631004600280531a5600340598f31096211046ac80cb1aba131c2658f211ab635840638eaf1a9a053c09e8010818f014c6958079061602cc681825d03b61dcc063881e8197014c695800d1a06032c0a78d4d03f640fc6ab81c1005e206c3c3868a800b014c69580b3019e353c0b4830b20ee3534002814f1ab222ec0da8d5c800b014c695800d0166340c008800513c204fc0ae83691abe35542a880cd03533a84132414f80a634ac0168fe51ab6131c24c8d5c819f35940298d2b01660c1404f8f37017e3544033830d0f8e35543e68ecb0ffe216c3bf80cf1ab2130c3b740cf80a634ac0348065005e003c6ab844b209d027e18280531a5602cc05e84b1013e1dbc6ac88bb09a213346ae8d611ab61b4c8bf8bbb036e06f40fc8d491aaa35441ce905b03e6353204fc0531a56) (ReplayFast.packedGroup 6 0xaae216845c8553077c2bd8608852f1c543814293a5520f1c8ec429182c61c22147c22f21f9031e38a80c68517041c3be428987661fba143c4010a0a041c8554285a3ca2f3a141c51125023e02140c2511c560e7a13fc2951e4509f623e874b0d5109ee2fa82770b6609e60e4875e84ef1d343ab42758be205ba139cfdb0d5a1ad472142718c6e18ec162426f89f21652134c47d06ea147c08f80490082300a131c5c70a69096e2b280f10041094e0ba916283530dbc1b8831303510946189826a849f058c1d681d7077a3a6c3d98398849b04ac686409d8d620272124c5ef0a2e233a0acc56d21cd05460ac8150841f13ec31142018aaa34b20fec6270e4e1c120fcc5630ac204e482b41f587620e9c50c41f18e2a345a0f4c17d0306072c2d74005897e00120edc0190046047a0eac3131f39070e24984911c1d070608a810f1629042608481c1020e042c4ca41c193b204145cf41bd8e8635ea0ddc4af0b7a122425341b9808e010c0d241b7854e4c020dac7ef0df6191a0d8c0f523e906be71d898482d30eb43808e9a82cf03cc0bf41659bbe12446b9415d8a3e1474726415b8ed640120acc27d1469054651a827b04de34f20a7c6b3105d052e01391250585051e2bc8f02828744e426187768267008c00b8240825f1ad415a82ee8253136436d40f78d721dac71e40c9822a0322077c6bb045a49f2075c11506b1039607b836e81b71d8c19540d197424a1c48790ad1145033e2008646819b0d541b78237027200a2065c6f90dea1c0a064c23706b1031e0838702816717e447740ab804a006c08e40a796d62d7c26c8b3481174474045857d0afe3242052ce33195102862e889c0800f001c6c18d79059235f204fc2951f15022e88e808b1985026e27681ee811744742bd8c9a80f301e44fe89df0ada27aa03cc079150a275203cc579231101d605c826480e3341c68491c680cb19dc31386db113a191a031c05b00b901860ad8d3080b30ee416d40538e3e1d4a027c41715b9012e1d88bae805f005c08780d4805b046c9408358805711f4355401381560ddc0718d77095500463a6874b094a3cfc256400f8e821c54300400d8d822442005c6c50c561f72004c6bf045e43ea003c0071bfa0b446f9400785aa0b346f8400587c64122001c08b120d00060038d4700263b74009835b001e353c00580071a8e014c69580091a96051c00080050182003405980031d5e353401691f900c235443bf82010f3a0044075890a8007000c0004013801e353c0038d4700a634ac0048d4b028e000400280c1001a02cc0098d5305ea0be46a88d551ac608047d880110efe3c9c6a440138002004c8fc8d508027004c6aa800f1a9e002c0038d4700a634ac0048d4b028e0014060800d016608040088d491e2e00ac0168d4d05260b7c66e40139a760002008c39d20c240cc0c285bf0105003e60c80008017014c9094009800200140708003a352354a000c001000a460c44f8d5c8003001405580531a560034681800b001e353c000826d05160a146a98d4d03f601740648d568003001c6a380531a5605340038d470006032c001809b0f0a1fac3bf8811000e351c0d98d490016003c6a780010026354c002904b001235640178d4d00223544100839d2066018c7834011800a03042c08010805f001482580af0156014c695800d1a0607ec02e8d57038219841328f1b1ac90026002904b000e351c0dd8d61036635240298d2b1a0605447f0821a8007002c0078d4f0002004c6a980071a8e001406080531a56013c767802b000600bc0168bcd1aae35341ad80788003001c6a38005018202bc0298d2b016601dc03a80a1000200246a88d4900c20e743bf879d1ef604b2007c0071a8e45bc0078d4d03e6012c3bf8ecb06ca092a025c00f1a9a014c695802d22de0192007c0531a56001c6a3814d00b2354c8b7800b000e351c00280531a5601c400781ad1a96412c04d87871072012c6ac8ebb1ac9012e00280071a8e06b46a5904b037635840d98d4922de02ac0298d2b001a340c7f0804b1aae1604274404b80960f9c749409b800a03040298f8c801f45bc007800480e3001c6a380050182014c695807700ea02846a88d4922221f3a02cc0071a8e001406080531a5603846a581ad1d71004e0038d47000a03846a581ad001f03040298d2b009e3aca005c0071a8e001406080531a5635540dc800f1aa603846a581470016353c12790f08017001c6a380531a5600140078d5301c2352c0a3800b1aaa03047578d4d005a004c4658061001234ba009c0531a563abc6a6802d000a001c6a380e11a96051c0728d5d03720304027826d1e52354417f8781117d003e00580531a56003c140827700b235340fd8d4e801f001406080531a56013c0038d471aaa06e40098ef51d6a21ac3bf800f1a9e0d9c239400f8016001c6a38d550372014c695804f000a0304009886b0efe003c6ab8071005600b46a6807983f6001405780ab00a634ac006826b0cc200a458583e71ab635645128d6280e3001c6a38d550372014c695804f000a03040098ee6801f014c695802f001d004e0058d55000e351c00280ab00a634ac006807700f200040048d511ab6004c6a681fd1aee355c02c800f0efe1e740a6862080b3001405780531a5609b413b82631a9d003e00280c100a634ac00680b3019a)) (q (ReplayFast.packedGroup 6 0x12ec7ac88171de639ac41a812d0292379c6ec919b1bd5014670983db1bc5001601e829503f644c4133827f1d9202bc8d684531caa0154093836f0abe3d4c7b6800505da43248d34005807a0a540fd913100ba099c777827f1d9202bc8d6809f08a6395402a81270abe3d4c1638661018202c41ad8f6d08b6015c3a582e30d821ad439b807320162fa4014848501d2044c2ca853f00a2001403b879f0f4e1e2c40d81311c12361470e80c31c2d04c6261843480ef22a42748134800b12e40028435102e2064735885d115204d403b81ad1b7d001600287a7115204c40a48dc0800b208c40180771afe37ec7018e070926001203bc4b905f61b5c366405180a206cc09a87a71db6206c247858f086a383403b8dfe891f38847f18e1884e31b5436b8de484cf07ec14a827104ce2afc02a812706dd122e235927081031c4c38a8cb0806700cc259848f09ba1e34040442f8d763d1a1fac58d0b8214f21efce310a75022e992901280f3022c03c427180ba0a540fd8357013d090e1b185fa847b1c340f0c51f0a3a00a20d5cc2d077a31aa02ac055007a0a5476480af235a017489881fb00ae027c1ab80f10ada085401440559cea015204fc03d048618bc11e408387ea38ea02ac05500e709fc01e82951d9202bc8d6805706de01cc3178b1501e64672039c03d052a3b2413f80ad013e017489881fb00ae08f4386835701f638c425f811f0a3a066404192a7030901560a18055007a0a5476480af235a01740fd913d1ea6090c163835703c200f414a8ec9015e46b406f80c101623db472a809f226207ec25f86371b5e36d46d38d6d1b36363c6dd8db304e200cc0d584b905f61e2202ac03d052a3b2405791ad01be03040588f6d1caa027c02e81fb00ae050c89e866d00aa3d4c121919d0c6e18e458a82c704e2043c03942718916359c2428dab092635a20a1c03d052a3b2405791ad00ba44c40fd866b087a08f425f835680e700f414a8ec9015e46b406f80c101623db472a809f00ba44f43368f530c6e18e402a80730d8206ea039c271064612140a185fd128e01cc4e381d714a501ce342868707bd01566b5807300a9050e19182710b1e137441a8ef302861b644e681d714ad050e6d48da32272368202acd971b6e36946d88d8d1b5a0bec02a81ab0285026e360809a84e310bc6c98d951b3a12d417d828d0fd9017601e82951d9202bc8d6856104fe00f414a8ec9015e46b47b68e55226207ec02b805d11d603cc3178f530486044c7ae86c105da4aa4138459b87b637722c9c56f0af22b1a2c7c4b5097212cc70f458189721b5c270456188b2113414a803d227a15843368f530ea21b0438586390a6e10aa2b6c0f11dc204fa2b0c561052a07ec01e8f988ac344f4317844d0cad157e89e862f1f6e12fa0e2c623038a18622acc5331cbd114627c845c8847108c8e78a1514560ad41be92a708a1108e51585590c6218f4383855f142a0ad4508839f11ce1ad447186a908460f243b091b9017e1d4c2d1911309064554043812e8abf285451582b514220e7c31e87070d6a238c354842307921d848dc80bf0ea6168c1968483010e13222acca2b183e28522a4c3af076628b22a3c38507ad1516507838317a1150e71a8cef199e15b465d44e9835a370a26fc6b50c7e0acc35344d1836636740d58d90836706cc0d68dc8899701bc15144c9856a3c7a263c22b06b11316721824706d9078e2b781e2891b123434c44c18e3a3e6a25fc05700761caa01fc03f085512f61b48250896f12dc25e89b10ade268a25ec5710afa301225bc9a117de15dc5fe44b18a22147c08f42f58e1a0d5c07a903e80ef01dc17a8ef489571d8c37244a98a26145455590088947100491480ce893f178c8a443e18a2a0f8224ec2b30c7e081a24cc729214912460ec857b0f6d11ce38981bc88e31c4c490446f8a0e1df2236c4d90dc1115e014863f22f10116117832f253a3fec02282f088ab04e407e4437a28a10da189c36f06260dc2228d2511451113e10f822d0051111e56d81e70c39042e1c6898a820b042c5778107020a2e92085c9df12b6042c4cd4437970e0e0c4df4433965a2efa218c3bd073110be2178dd50daa379a217c6d90da63762216ce8502f9102e677857b197510268658409071a28e2204c38321950f9e0ef81d714910f9628b85ef22963f442b143e1811a047217cc2f914d6075c4fc43df99de077453e43d7871a26621eac16111c90f4e83883c3940a0e0c5e241e983d216d2139c63704e50ede23c8f44874b071430a43938b72178218fc023063d007e321801e802b190c00a4317862e3a9202dc05b19550e462c2892a86eb1d94484436b8b761c3a1b3c6b11f45071e0e38eb6808b03640224361876222821afc7150ee90ce63a086f086531aec19442cf8e7e0b3a195c3b11ff90c7e00b886486331cfc2c94317a1c22b92187c0171e790c1638f870c8607240c1bc43018ec64bba17fc5f524a5072e0238e9281070e7405680af166e2db4079808280cf072c079819900cd0bf686681d51d490be60ef895885e71d0c7b742e9880215e41db42e18c0e166c26a846922b90b7e18b86c70db90b6e2f785bb229a486438742859cea0a1216ac31509aa1b820acc62702b219dc8b580ce859b1aec42842cb8d6e2712164c72122bd0b062f990cc855b13f42338f7908c9) (ReplayFast.packedGroup 6 0xda433845df8bbe49323c7c78f0f111e767db84628f33044c014478f8cfa1e3c88f40c78a0a031a3c7c6890f1e0974838862d17160a7c1b8830f15e91e5e2bb856f13ad1e5612e879186da0dc40e6878b827e03c41ab46c9878e43fa018c7890d9200c4838867d06ae0d5430b89c3223d1e1e38e92811da51c061c28ba8806300c43c443bf878e1c041494031877e00c2369c55d0e190efe1df86c98d121e3a1dfc6c9077e19f488f46c98cfa0e1c3c3469b82721882316c21d04ba01bc1b68371079a3ea2018c7890d1200c43c743c1871a2552018c03120e20efe12e837117160db41e683cf043a1b244e1830f0c410b6639f8c5c843b11048f640318f1219f434487310f161c448a18ce312720cc453791470e7e0eb445688ab11061f843c3838503ba296c5c586d90da6135c26d8b611ede0a9c16b83bf07820b6434d8797006218b43e2821c8f171e24344878b0f1f0e344b4478b8f161e223c6ca9115e91e2e33e848b223d1e261c68a028f0f0e145e0478583621c323c1c7510a691e0628c86908eff08c473983570eef03cc08f477588f60042145c57d05151dce1d58bae8edf120435247678d7243da39bc74b0d4d17b62e185ec8bb3172c2ec44cda19213347ed472ba0e60b0a387c1dd0dcf01f403840338ec61abc0198ea48b4343343738ea4872b058c2848394814311ac050418f831e16821cacafd211100ce019839485ff1d9417f85e3088d1c2628786908e0b17043b2851112823aa42f18fc68e03137492146f18c4a08f2374d17303d11b9e0e892c507a11b76193832d017d1b6e2fb80be8da32cdc0c285eb229112e625c81a4829b35140a68db88d9f2cdc5e3818485ab0b548764363879a0d8a123c2470ebd06865a881a08d9b2ce40d046cb84aa00a2364c29d0f360a7a2dbc6c10b6d1b1e0ed835880ff43342f5807e8d33035c04b41b380fa35d2074c1b301d10f7e0d983de8d2f06cc8cb423d836608f20f0c1b303c1022e0d9808a88af06cc22b41cb8366072a254c1b309510bd60d982f4889f06cc2274695836649120aec1b302b903360d980cc836306cc0d8469383662c52348c1b3165507060d981c083f306cc0fc41af836606ba001c1b300051a3e0d9903e8d1b06cc374468b8366424a33fc1b3121d19a60d98b7881a306cc068466783662a72332c1b31615198e0d989628cbb06cc4694645836624ca03fc1b300fd13960d984e48c7f06cc43044e38366138a310c1b3155518760d990ac8c3706cc5f4460f8366183a30cc1b32059185e0d98f7c8c2b06cc72640bf836602fa308c1b31c7100a60d980288c1306cc71846078d760c5a07bc71f01ed1816357831682b71714496815b0029180e1e38fa68c0318f499245ff878e17f695485f196a20dba2f6c6c100a5147e15a827c82fb07240be851f085906562f18ea9032a16ca2f0c2a7231d176e34184010bb60c422eec40105d2176e37b86f92142191a188d26523210b1616283110eb11766047886d034a11a495845d78afa031a1ccc16321821fcc1cc405580aa4252177c6c1011e0bba2dbc77b10aa1b72268c2a7112d122e12e8e2880ab015443c4033862232840198f7e872b3e842688c0c86bf18a423585070802122c873835f10820e548fe45af83661abc3b186e309921d5c7cb8ea48b5706cc3ac8f970ead16a6282927a8b4f008c46b4273a19238a46448272806700cc3ab45a5a58e3f6a2cdc6b308fa1aa2015c8cf201e1c2c2de847d00563e442d9458f836607846f780288b03157c3864561870a0a122afc1b31ecd14fe2f1903c89d306cc54444e18b7a3d0226ec1b304422aac31e823c89a318f459d44c98d5e12aa261c12b1a1d12ee31b91610d4d12e65b981a6896b0ecc38442638826098a0c0c39d030112ce0d9811512bd124e07083090679123e12f866e891b03c409f44539a6a055c6cd4149829a052469c44358dea1bf43be44318a0a0a5a1c4c6b909810d6e28380c6864b17047b442fb82323f3a171c5bb12690a563628b8c851b08cc8a9427f8e821fba138c08f0d820bc20d9ce75126e06ca133c3a70861070e07f90c6836706cc1be838d11a906ce48a837b11c106b68a883dc83131aec02941658b8218620a1c6c50db504d60a7870b119d04c631386770c8d04b6288893c81d3078415d83a281871c4c8e240c181f6035204fc6c5091a1b6a03bc63503f61962039c3cf22b50076012801d06ae3df41aa405d83a21d5a02bc5c31ec901563f182d680a31af487d40338b4e133c57b4005807a0a5476480df000a01740a1845c800b116c72a8323007a0a540fd913100ba099c777827f1d9202bc8d6809f08a6395402a81270abe3d4c1638661018202c41ad8ee11eda116c02b80050bfa026c039807700a219b431c8b150382121407480c3026200cc0d681350f4e052409641358972206c41c84e10da6382c7ac8e108067374c6b880331ba104c617d86d70b0220d441b8edb0fd60c941ed828d07123b346e340c381860f6c6ed827102ca37941468ab4818737546e58e051b0205240e18189129d01de02b8637099208f403b84be80a30154093826703f60a5402e803d1d9202bc8d6827f000a01cc8988eef08a639542af8f531eda026c2fe80b106b6116c02b805080ef21845f440518cc2049c33684d10c722c5424280e900a201dc2cd8e0c80ef))) (q (q (ReplayFast.packedGroup 6 0x1a3609c80768d0f1c6c0d446818c6a09941b644f7987615cc61f44e79e6a075c0ee89f687fb48dc17643c18c2a18cc32e407786e20dbc03b8abe806313dc27380be803300c43408019068f1dac89484f9030e1a5419142d39d0623aa0c3c3cf0bd61d6a0bec79713a2324a086c3b10766288204bc895012d026604c8c950aee276204cc57d0ade279201ac40103e1006601a87f7006a006433c87dc806b026400c803525e641c433c87d8806b026401882470d021cb40be83c125a604340c380350ac1061e1d383af1701043638f801d06aa16542748af504421a3c7db80ed800a118a01ac6870c561cfc018809907824b4c0be82d30e42061c388868d070a2ea45ce88fb11f22e3c5c08505071a0a5c84088a5006a0ff4076834702190f060be8031048e1f94901873f02fa00c434080991d3e01cc34a83850fa20ec41d383c117161fac58f43c18ec62be41e08b808fa31c443f7838d13ae264c38f801d263e13a428387db128627ba343c17d0032447a0bec031048e1a0400c867902fa1fb434692d30fa21a1c6648cb3190e318c28284010e8642023e8c3b1074e0ebc5908b8b17051a1e343868d959e00c20bec679013200c41238681003205f4052868d0d0e32cc643838508020a143f5835718c603fc5d6468d9d3e01cc1d883a7075e1a345c587eb16411a363b18b83251e302409d87d08d0f1cfc00c86790e221fbc4398385071a27644e48995105645021e0c6bb0fa23024346409981320f043fb44c99e1e4a921e0c09907821cc404c8031048e480c39f81dd00621d8c38884c882fb1ae406d876300e63a7c34a91a3017d026600c86790fba19e400c87d3013216640be87d68b3315fc2b989e482fb077401882470ec6006438892d3159e05f44a984c9a51a1a1a0bec71d0b761eac1fb8fd102fa0dba123c6af0fe502660f587d30cf21a0400c803100e63a7c2c28f930d2a132416d84870132255c79a8a5514c629d42bf88008133006433c8f9300621a0474f80730d2a13242c282db0e3a1fec0bf8711070a1cc40ee85851f263a7c039869509920b6c9548953090e143c3b18de11bae371452d868709aa173c2cc87d1043607e41238bb516a602641108b5c900311ac6f047d38cf200c434080190e5a02940f588010b2a0e149498b8b25a607d43eb86790e220774690838d13b21f4c4f2480180620064340867900e63a7c34a84c9070a4a4c3ffc71f0ffb1fec8b3468d89fa1a323fdce8323691fce3b18ea50f661b8a3f8cfb708c11fb62b9857919291f9665387e48fd71c7c1aa8357171608c41108617016a18f404547e993ea1f962bc89d68c8b103c32247dd871a27da3ecc38525251f5e1c689568fab0e145d547d38a0a4c82343c3b321451a0600c868100321a1a3e8c6bb0f9b183c37646878cf21a1c1c6896a8d030e3434047b1804e006c12042d98e860b62340c9690d0227fa383ceef08c1186e63884cf091d09d628b8274891f14442dd81e983d203cc2da40198f620064383811b02261a4c08c871d0c36123c3cc47b3879e0f3409d47ab8e3a1444386470786ae1ec22aac79906ad14e60b189968437107c10d846686531c74130c6090e19086e01d8538839f0014230413b89d613f405f40a3887a148410d406b8e9a129201fcab90ae62af200cc7ab0062006405e80b109d60c8c8918316803300fc396806b0b2a1ecc12f82610f5600c409d80a303ee0ca400c413b8f6609843e8803109fa155405f81cf06dd01ae221866d02761f443d580310e161c1c31c83230f6201ac0e8835506ae183c09981ca80d704ec3e8806b06dd04ee3d982610fa200c427e80bf027607441b747b38fa200fc0188e29151e3a940e88317159e17ec337875109e60fda2aac1d1097f0f3405f406b888604e42aa92170d25006638f80310cda0c8c21e80191fd2416c1ac88eb097e00a40248466803300c43d583230cda10f4035871f003200a4475835680d71c7c19a806b0052090447583588653028c3368323087a0ca44978fe886531c7c38683290f661f32194c3a1073e03ec73d852102f2183a00cc019065101ae38f8019002e01ac233868f00920d62051c66b08ca485c0518322865308dc1ac804106511f4686680308f9f0ec458e47cd86ae23ac8b347cb8036186a3a4c3572362459a1e2c7cb078a1d223e5c37316a20e8201fc0310f5642cc35d87b1007e0d5c3e2c97706a900fe01890b309f21eac01f83230d762d3c3d887498f160dc2279cb5106e100fe27c84430b0e119422e8749242e13cc01f8f5d0f0114de38586390a6e1e6608d87988f7f021405f41f5876607d23d9c3c50c1e02d20d3c4b3034d1e7e1d9879e8f631eac85c47af89660d5a279c76b0d7213cc37147ad839614ea3d5c79100611e9e3d3898b0aee2e623d3c56f0afa2632217c32f085d1e962e286190f411e8e44a80be8f0f14443c347919d4a0f3444a821d219a3a940e880be80631e4401886830cf21e923cfc10701951e4601886870d061e8c3c880310f3e1a6e12e8e4b06e21a6c1b44791806219e434187a50f2200c434186870f451e461c6838504ba00c434187911331060e07981828f4b0e3450347a3871a25ba3b9c7430ee51e7e34185468f1f1e3c660857713f51e3e2bf857313d10da612e862d053d00c63c4867d223e00c43c784430b0e3e9c2f391df0ace) (ReplayFast.packedGroup 6 0xfc31a46538032305433c8c128c6b00641be838d1d0d132635c84ef1f26171c20b84c9105917ae119916301e60d622abcc150af22fda212c37d18290cd665387e884eb0724034c12506ad00fe034803f25e6106211fc35502a308843d740d784ae434a054c2750a2e1ce494f403f80d2006431a84f90b8a42dc18b8ea5219a154c2f5837513a614fc3a7832301520c343d083d1066a1e6c2b58557002a035c11f8fd923d6397c2128151007d194600c89028c6b01a400c80b50b5618d228cc0250a320082327c37d0c3918d603480b500320bf433786f303820d5a30ec3b1074e2c0a2adc3af07622bb2034c01900d2156c98682331205156e03480190ab6433475281d1112a16ac604835506ae02fc73982c102cd16ae8668ea503a20bf41e88673061a393c5bd45678b0a15962218b0d22c62ce42b28e370acd164e1aa900d073d156e034835506ae04cc02386931ea619ba2abc35506ae04cc75780470d2619ba091c35506ae04cc8b24069870a00648c68069070a0a141be80190e222bac091886900321cc486685530b9e2dfc5ba44419d4a43340e890e50a1e144422085fa8aa73a9486681d109f201fc72e45278e861cfc63144ff8e461c9460040458ec61aec02243fd87fa0baa266c48f128112961be89ae89071c74384441980321052035c37d00d50e2e38d86bd1ed50c861d383b116490c16024811e80a308cc02842358dfa149a111c3b924cd01de1d383b1163d01ae1c689a880d30064379403f86fa2a6a00cc019007e01ac20e80690c6a01dc11182350fae202203bc019007e1074034863500d64c4c4044069803201ac034807681bb07ec13240698e5a0064034803f060a03740fb4305883a4c4c32d865f0e161d44340853a81bb08a411d87d6807f00fc00c902301b90bd63a1873f164506ee730875681bb03740dd880882bb04dc1b740f98eca061c3d6912909fe02fa06ec0dd007e006412e862f0e362a444e187ec81bb0da401fc1bb007e01de1c6838b0b2500fe00c871b21720d54317803f04520bd201fc0190c5e00fc3b281870e3601a485c836306aa1844960815d0f1a18bc3f281ce807f00fc85c872d00d2006438d80dd04520c1403b874b0eb22afc3c6407780321c6c85c872d00d200fc06e83050e1a08ec114879701f201da182c23b0c66194c2ca8f711d92037c0589180807f42e400c92c1007e1ac47ed915306ce1334041815d0832120a01fd0b9003241940dd92c10a0601a401f871106aa08240ae830507760f1c4a986890fde4c7c38887470fc6201c190838b07b62a0c55082d71581112e475811e86430f741c58321063a2b0a182d2c7003242e49608355047608a41828796865315ac231430581f20dba0ddc01900d71adc03540dd86aa42e2035c7630dc616ac372406980320e14035850f01ba01a43e98557083a16147c98c070c6a1a1c16d8e770cb20f1c0dd862509490376287871b0c5e4a5c8da8305065101ae00c871b00d2112c111806b0ca646d430e406b803201a42258223046a01ac38d8139005219fc992406b803201a42258223046a1c6c0358651011501ae03580190aae037403487d3070a112c1198687078e08bc32c86570c4a129423481bb0bde09dc40841bb850a200433e8b9108d62ed2035c0190aae037403487d3070a112c1198687078e0f3c1e6822f0cb21af496884e301a21c2c3128633037612943ab846900d512961428711122e2bec33e83d68897006403490230032155c03487d31df2154c2ad83cd079e0f1c25286bf01a22ddc09c82eb08960cb436d44a5870a155c06e801900d21f4c77c8285094a1cfc2a9842107f61c6c388810b0cb24204281870d0c9e19fc09c844b0b9e17bc460926710d2263c1548bb28ab7155c00c80691df2154c210855b06dd196697a867d251d155e00c80690ec601cc74f87ad0d2a0b2c05f40dd80321fdc034c3850032196403480dd0aae0f043f5868c8d130ec41d38a7f0d122c922abc65900d20e141aa80dd97921f72034c65900321adc3b180731d3e1eb409d80bf0dda037403480190d6e1eb432c876300e604ec3768e9f017e03742ab465980321c6c396862f088646d486c825f0c3a4c4c32e81f6889719640688e5b089646ba2adc71b0272034433f874b0e1a156c3ad45f780da0a7a252c0a50cfa200a0ddc5ef0bee39840dd84a522ba202c4b380fc8aa71a1c1e783cd1fce197c3a587570bee02fc03782a320d6154c230468786de04e496380d08aa7154c2334069884201dc38d81390cfe1c342ae80688aaf43a423384610e16155c34344ff8d2a13fc7fd47ad879a3a92194c32926261eb4409825d1c95204e31793130cae3aac3d648118bde3f4a406c41d101918d61198634901f182429a480d8b1a23cc3c185130a2a1fb22efcfc92432177a404c38507ae19f4949480393c632b42bf89dc90032e54142846b17711f4e38d86b122a60d9c3e992870d1d1fde317906e8fdb08d411180288fd7194432e47e5887a2b323eeca930cfa2a523c1c65b0cbe1c2c3c146358cb60d6431986350f311a06385871b035203c409f80b9039a1a022c9c96b0cfa25ba280c0af017a140201fce350d12164c01f41cf839e196a3ebc60925811eb638d86570ea21eb2194c62f08520ca2085c38502151f4e38d863123691f4615f830906451e5e30e867f0cad)) (q (ReplayFast.packedGroup 6 0x2c3a125cbeb160a0a545f341c387620d640e18b0884332e2c20a41f3807e0a241be841504ae1e440f984ff0e6622cc39f8711071a4cec4ba4217846643f20f9c4ff069609b439682c7045610bc19790910b2a38ac6fa8df91c2a07cc17b824b0f921f0c10c8217080a42623c8c37d05122ab23bfc30b04d517ae2f580d08ce70ecc1d88a1c89531adc72942898ce613fc01f873311660df44b2873f082a4bcc2ee871105110bee25482fa85fb490417e42cd8ec60b322eec72d071a3f0a2acc801142907262bc85dc830307240c043eb87d615623b4c76321051bbe39f8284876f16f41db43a581c60e9218fc025063d061e3b2818681031c4404042918e860a42366c73f0f7106d638981b482d31d0c0b44013810a004a134c5bd04d1032e37780ca835f1c7c0d742838e3a0a0a0fec71303f9026604c8fb88cc7198c1aa46979d3a1b32339c05d08291986905895503be299a17ec9491465017602e872d04ae2e2c33986610ad60bf40fa8697076238fa34bc11922110bf62b5869b0d2e1cb417e46978d361c7c287892516723d42330c6731716017401f8697016a0c1497986608dcb08cc80446979716095c02e869b0c3519ce77c82568cc3193c1aa8209046601dc84a871910ee1be499a464f87620e9c58d45a987622cf22d0c37d071a26721e2c3b3074e253212bc05d17160f1412b8b8b016a168212bc05d1716095c1e2c1f50c9e09741ab836d06e2043c579430587620e9c591425780ba2e2c12b87eb0ad60d541ab8221046218243cc840f2049095e02e83c517160c1402885a9003e095a2d4cb8b0b4301741e2861a860b2e2c02e83c50cc20c141d89023002a1da2182c05d007e16842d4810d0c5e08cc34b932706b217ac18245a98c860ec41d98a1f226a16a450e43c584ba0f12330d2f300ba2e2c30dc3b107660df450b45ab87620ecc50d45a187620ecc51145978b2e15bc2be89b48b2f26cc2bb8c3a8acf0ecc1d38a448acb1b04043886e890b16f43bf40bb891e121405d81250c3514de193829c88573c64145c049085501765c5902300ba1e4414544498a2a144c31083588883204c47943e38e5a1b9202ec05d0aa60a2a02ec28b08821cb402e82fd016a00fc40a83170d72208217ec0b50ad6159403c405d84da198401f872d0a6e1d8c75290cd1062168417e882300ba19cc1e885f30b2a165c6fc8e01087a2dec7128acf0f8e121422487c91c46386c40e83e322ed14de396883100f111062b3828b007e11042d580b5102a202a220c71f0ad6110418b92970e1a1d4429b4567851620c405a856690630bf4547428b851620be12e836d06e2073434d878a85170a2c252481f8a2e1a4240dc25d06e21c7c09c82150c410fc608984e885170fc43ca828a901315ac311807887e31a6c145c28b1036202438f80b5071e17143b283751ed23be459986c308ea186427280bf00de3a0404281711fb20704386852107e20fac23048098516206c40f8808904739ec161863b0cdd202601f872d104614fc4a9880890471cb403c85951a52208a40fc82f12a600fc1be88311e061be440f48319df21962417c5bf0efd0a2e40d870305151e4e1e583c9017d1dfe22185170f251c0e3bf835487cf3c0c37c8725103d0a2e1f3881b007e1cb4145870309da170c7dd880990121b94781428b807e1d0c37a86fd0e7e2934620828b13791c0e01f872d10423be4372c37d096d175e1be86e487cf206c01f871107ce223c45885d70e0620b61be86588e071c4444788b1007e1ccc72486f90e4a082455690a90e05208e388888f11621cb403c88090e65175e19a85d70e65208638887ef10e6223c45887330dee1be439285d7155a033c381899f020e28ea2ebc7250df22fd44d485d7147d207e1aa8357041203fc724829717e9206e38f881986aa0d5c11082310226205e3048690902b07ac39f82f91a45119e2c684ed082e404422e846719061de42534813883e103c3cc86091e910bd63a1873f05ea342c526807d1869202e78188098e461c941c689a287cf07ac3a1873f1a460f9c4de40c18ea21c3447580c0839f18440e74801816a156a3f5c3b110b11fa6632867918bd1f961d789ca84af0df41d88b0e840f095c1034419874e0ecc525406b816a01da01fc4190032240c8118019007e1a0c03547dd95922cc232bc5c90cad1a5e11486c6832b0dd40ca433f834a229c34b42e585ca0cfa266c6930f5500fe01f80190949096e28785850886096c1ab43938b1a2fec80885110726133420784848f2f1e5c33e90008faf178c1b542078562081a0f1c1e3193215f44f4479b89b2296a32cc6590af215fc4d046e58f361b945f9479b8af215cc5f741f18e7e07c23c9c5ef0f26406a3cbca770cf229c23a7c019184219e461247098af215bc5d3468988861e4c7f544fd83ba4372275c4eb09fa143c34446bd8b0a248a1efc11d0052103c1ef4651865e1af2157c7631fe100fe01f865082db0e841cf816d055e02fa01fc03f17161062379c5f90ead1b962b78bfe81df022407746bd8d763f522d9c17916ce16ca344c5850d123a92199c33300de1a3669b82a08d1302fc7d485f90ac500fe01f865120461062343c3330595134e1d883a7164111fe2f9847f0872134a32fc6f90e4a1c848f48be724da307227fc72109fd19664d3857d17e5195e08c88fc807f) (q (ReplayFast.packedGroup 6 0x130697983550412129438f860100f2392426042fb8462088417d840f0ccd05b6009816c81d305d4074870c861f186c1878355046212941dd83a106ae0e7c15d877706aa08242608e490ad62384407874d00cf019c3ae441382361e643598412861f186c1aa8209098212941be85dd071a0c3c4d3897503ba2e8c45f44c1871a1302015c02b0eaa138247cc37b130523de0eb81df14d923be846852d080231ea3b5c3b11689098e28782630f3243ba0e2c76b09f216342e081c4840b0e8c1028167a2c60afc0b348e98abe1eaa15fc0b9057e284246bc1c307f604c2251c40123c6033a205c40b094521960258b3e86b721941ad8b648c770ec4983454d91ae1532103c63b040d239e65c8b45188a441c5fe44198832293a472c6372082390c33748e386421a0c03b48e1881e1e6246ecc6b14fa30b45078cbb073233822b3ca05196233646308b8914e5106681785670831235e1d98a7a91ab171c7a048c987622322469c459053d079e1bd8c26838b07140f3862291a3046c220480f8236203a29dc6eb0051080659c820118e11126224853a919f3c0c45189ce919b31841538b62918f231c61c468d9f6e39a421344cb919a12e204ac0bf0d2a132a01cc2e5012a00e434648cd812a02b60568184860b0c1465d8431199d232e1bd8c2a890305d42df851d090216d2464c3a7164d231e5f68b35220e32323e7c47119f51aae65c87cf18891a36057868c8b1706148f34305874e31aa0a5c23f0c7a052c355406b80d6193c182858b04ad231615c86aa91870ec41d98a2685d732bc65d84d918e9024e04982ea916b1fbc903854c8eff423466c429f85461dfc14f454d997232342a68ccc91331a0c0e446738d661a922d5c5b9243d043644c810d0b56176c339430f916a13020a0c30f028122fe4028b9283df13b435981ee917b348c78148bb86f630b245ac683094911063048440915f189c3ba48a983ba27f2453c13b0dc5228e1bd8bec8acf176c2b348a1913a296244fc0151101227661c8bed049e31ea135c0af04d51dd6389920c898328141be89a88827104c3ba84c0912b2ce476283a091270e34448c37b14852206506895b13d627cc4df8a05139e0e544c1487fa4f20a5a0acc9eb13fa277c5028a09139e0564507485f96d6217c507487d8e821d0c629487b8fbe33921f3c3e71c921d0421a8c9e8a871d043a18c4e87734b3c73d82a0806b150c65d8cf9191e00d45b583b914f90a1e5b48a7b19ee333465c8287191921e665d8a0f14fa33843db8c6a90bf323c65d8a7d19f20a1c66747bf8132217a16ec07d05b910e620684e308ba3c3c21c87bf094d1aae23d86aa90d721ac677486f8b0a103c21d84628d5b18f4356485990b23232435ccaf18fe33942ef8cea8ce31f7c502443d887a3c64076867090cb282465a857b19d5102e2058a0e86b729e45048cb519b60ee41ad44a3991e33e467e84a31975088e647822319f221862008cba90bf336c8468cb490bb1034271846090b729f465d8ce118d6283c2488cee844729f465d822319c1216665c8cfb0bbe33da1bfc67d0d0627fc1bf8c1c8efb13fc92c877d0a0a23dc5a3485586aa08943d7466b8e3e112c3e4866a9047208c8bc44a189420bb435191fe8f0318dc0abd1b50f0200a20a6cd4502ae05345fc8de890a302d415d839e909f18bc340484da266114e2af86a68397011c731870d039618cc12041498292114a41cc4ff1e0520de012801b023d20d67ca835890670d648b180490eed20c638f823c904718e431d8554904304ac611481d993604ac5fe48159d2e34b48a44813854e1b32400c9eb1986076453047cf854e2d123e4c35506ae011c72b466b8cd60dc23e3c4db0ee10e661d683988f87041c2efc6770947189c251449f8b0e177a1f4c3c7093d0d2e288834b07d216d23dcc0cb1e0513d6758809109ea188a3c8c7230ae63c0a32fc65f1e051d9e5ea8bd917b607245e94735a4ba2fd238cc4d91c5d1c2645888b310e206d236dc56f062119962de8810882b0fec20a46598c9e15e430ec3a70f9d17e62ac8f028bd718bc11e43d596fe0f5460b44938e122e642b98b9a855b02c415643a3874628440b344158412070a1a5c511156631c200ac015150d0c0e3b285c1009e4044751841709da144c0b281c50c461cd473084a6802b0df400a83030cb21cb477c84b686070d2c396841520460c0a1a5c37d071a00fc4d4834b082a252c1d989f086974bcc20a42f7875e0ec44b942d587660ebc51942d3931615e44c84015802a240a163c62f22f10a56138849305dd0a2608b81110cfd08668768665001900561be801512c9070e16a8270802b105402e837d002a1cfc01f82950766177200ac41520460df4144821903861054163805d0e7e00fc00a861d052900567f9803f002a308458783b107cd0a261be8415058e0b4c144861d00ba1cfc01f82948513105416382d300ba1cfc1be803f002a0a2458783b105290b4e38f892c858f105402e837d007e086405a861d0e7e0a56781838d0e4226aa144c6b7250e17aa136c2d3023d095e1d383b11631092e3b1876683131d8c0c441f38bf21b6a0e1ca8703e61e4401f841504ae13fc39988b70ef60df410c81c3042e092c41587188497308458782951839070e01f84ff0e6622dc3bd88b1107a1cfc388824b24ca223c1d881c30466) (ReplayFast.packedGroup 6 0x4e42b1836f0bce1d5400740ed8e5a040c03b8355044208c4025820900321c143f5817d115e0262025c56b0a7e01e42f7851703f1003e3968711100625e419a831d071a254402588050eb21d5c1dd85cf07ba07744ea89ed1372058c007404b837a012c3a089b6819715ac07640778206032c03b81e984ba017431b859080ef032c081871f00ee0d5c19583f080ef040c06592f300321c7c1f18355041208840f4807687df0a9c49341e98b7614443d583ef244e07a21f7c7ab05c63a0c34743e382060f8c11880cb0e3e2d0c19043e78c9221d445b83310e650f961988f0287c7040c06583bf8e3e0d6408d81130643157c386859104aa1822065c10306aa032c12e837106da073440d878a8197040c065835504421c7c19087af06574b0c95483c70c0217c2190c32b02060d54104801900ef0c8403b85431e061c8488f432186421bdc37a872109a61dd2190c73320fe22c443883208657040c065835504420d5c08a810f0e3e0c1c1be833106550df65aa922712850cc63908723071a2792195c20900321ccc458888506560e34501911f137625fc0db8a0086571ccc45888710de21922190c32100ee1f7c269430786aa1c7c26e410d8e3e11f4339870b1d863f44086836e8197040c38f80cb04ba0dc402e836d039a18dc33a86d31f99032e08180cb036b0a4c954817b22cd032e08180cb03ea006438881b5116242f4399911f0dee1bd437c877504120d6407f838d052e276216cc1431d4e401a065c0cb0bde0d5c8b38fd702cb1d3484140cb82ca040c29f80ca84ef0d5438f83be84af0974714805c836b21c441e888f0df61d0c2a1864913021d720b2c1f5020600643888165116242f439985270dee1fbc3a388730fc60d54104864918b633cc5b084d119e1059600c871110e2223c37d87430e7e0b643248c41041242a421a40cb83ea00643888165217a1ccc37b86f50e461fbc6628c9510e619244c080ca82cb07d400c8711116222e444788690e861bd40b2832b0b32173c09a41658e2222c444781650dea1d0c3338c5e82cb1c44458888f0e8622e4434801902ca10d407f835904122e8c6198c5509fa292a0b2cc3f148e13f4617410d9efe166a081c71f002a0434979823f0c020f8c00a871f02ca043411f860106aa186c27f92f30442040c11885ab06ae03fc104876909ee129439988b107ce1d140da8871205619341be8be7080221920dac5a908de13c2086c35504420d5c08188d1021a09dc081410d86aa0884081835711a205941aa8221002a040c11885ab06ae03fc10487690e3e043441b863d09ee0f9c252416582061d9400a871f05d2059426081b525e6095c77883e284af1c7c12b84f70f6a197a0dac5c50bc61ce411f80270036163a0b2c01502060ba43b284f7036a15ac29f83070f6a160c25285dd0e220df41c685a1134a25d44d181bd02c60c74284889b096a1b842e784d502c90c1e08181b504ef3be41f141b582060054174878f09ee07d477c883882070054396830f036a040c0a5861d04ee20b41f242778c6e09dc11f8675004e0fbc3568e7d0b49040e00a872d061e040c174c6370cde09de31b8e4309761a9c0ea92c682070054396830f036a09dc174882d03ea00542ab824909ee1c4444787ef1e062014431883f0df21c8439291e921020cc45208425162224346128c1d181642341ff840514b62dfc0ee863b1c92040c26b84db0baa2e4c183820b0ee1155e27b81f5107113de27b837d184219f460e44f78d0619e41be8c2485d307d400a87430dea1ed43f4824905d219b4195c73320fe1c2410483fb1cf2300c79f804106b10ba627b856f0af2312213bc0150e5a0c3c0fa81b50e22175c13b82e90fde1d1c43987bd0c6a1cbc398837d0e6a155c3b386270ca6033c5f88bf3147a2c1c0b1832a8ca72f7c0a38be48c6b1cb4329865e85d31d043a186f50a8630f43f48c3105d2313213bc2770ad60f961f286350cbd0f963a1871884ef17bc13b83e48baf07d427f872d0e221c643a1888f1162175c399865399021e5c388837d0ca61e6c3a747198fd20df43b341b5a5e60054396830f0e32239438c80150e5a0c3c0da81f51f2618d43da87dd10711fa68a387e88f6b1d043a1837d17ad1c6600a872d061e1ed412d8711094a177431a85a1037a226c1be838d134e25d438c899e8f6b0054396830f036a09cc00a872d061e1ed43eec37d071a269c2b989a28f6b07d431a880b0f1f1d0c2d0459998aa2dfc52541b5a5e60054396830f114e0054396830f03ea0f540da856b0f1e1f745fd83fb0b421d0c061859908490f5631b87aa836b0054396830f03ea14442dd871109fe177431a8733116222e445988710f6a21a445f81bd036a0fec22480ff06fa0f545ec47058e821d0c4db8577188d0bfe2e082ff0e0922fe38888b1111e1d0c33648a78b7616141f2477d8b1a1c123b4c0150e5a1c7c260830e80671d8c3b480328ebb1d0437e85291879193e3b1803380661d5a12bc765002a0c8403b864f0982095c2ed8ef10fd51876471861d00ee193c0e482568cdb0df45ed4667986e315c62187e905d116ae2f185b90b56163a31ec6371df246da260c6b31ed50c3e18783cb9d4a0f2c1e486af0ec6229a1bfc13b08b90c3e38f830f25e60d5c11f80ff0902180403c84c10c3612941bf83b10ef9186e31e8fb70cd9))))) (q (q (q (ReplayFast.packedGroup 6 0x3c15690230096041c07f81db031e08ac052418f8a8607d4440816f114207f420092790a5621143de889103ae0642083c00f20460ab402584c7020e06ac04b8286820f07f444081f50102254c25288c1031e075c08387bb248d0ab619281c5855a01bc0e243259716012c811871f0d860c9214cc33f213a22b2025ce7506ae155c146854d17160564025835482b303fc5c5800f0a4e0d5411884b10eee1f2475481eb00f216540ac88f7057a018418e82991bad155e2a683570226046c474435f897611bc448835f11450b765078983139e28144ad831d05b915365c5871f06ae03fc2a6864f051a39d45c581f5001e21f404085430a4e23043f7884310e61efc41587de8a9b0d5c38f811302360c841ab811b02261c7c2a68e950a5e16022a6c35717160d54110800f01fe05bc83e81f511a207ac25a846e8a87331c50285670ae232c2293c481141d0fc600783f107f611221f9ca0519b2318465883e30a0e0fca27fc165243d081610290bb09fb076c0b343278e6e2ac2111c32704462daa0bfc2bf016a39cc3fd817e874b21f404088c911821d1c42187f911ce23bc3bf419f8ec6067c25c87570ea20e9437144f984f2077c675887b19dd09e65078671141104962f7914b04f20492193c86b01020af4130832689ef32c46428cc7140a33dc67a8cd908d6422c315884110762224745869d24d24baa130c74104c2336c33b8cd889b71c5426d89de89e3103450244ef97ba308c58b8c11211230aa0fec87d17fa329464d8cb51962311447388f5068a1fe40fe44db8e2a329465c881d18ea11ac68844d78c9641543138cfa87e30adc1f88e6689a7283c4e78a0913be177c502425184a21d62268c8f714c229b4532857523a113265a68b5916be4ba48e844bb91f22c5a25ac8a103d622441afc8f70dcd0a1e2d7889f0b5e063c53d835f14bd063e46181d7096a0a1c6528b4518ea311447a846b02c601f40c7435f90fa12d45218a7914b229cc5308a5114ca1ca42b8835e896b041c000816f00fa2272156c1c50b1a0ab2252ca2714f629e418c8a72890329f40eb885e88f729e433b8a7288df260c4e7895b0e1e27f2212c821198d0fc612183bf856e19dc613837b1411027e96c808110b20fc431483a7111e1fbc45683bf113620fc441912f11de027c63a440d9962331c63092790ae20fce1d3829687df28146588cc719ee15c41f743f198ce30e42ef8c4487df32c466c8cf5211a414498043e3996215ec67243dd8e7e349468e8d1b0dae33fa050cc8519b2331c67b80a119c90efe06187ce86c31d0c39f8c68814f2da405390f916bd0d262a6862901020cfc44788ad08e2226c441912f013e296463a879f119d0cfe1d983a714a10cd63b19004864f0ec415942bd966a2d945a285df16c50ace3a39047100e1f8c1b080a6853f260c59a8a27168a38fc3e18b6284c31d0437d86fd18f633642518ca4849b07ac3898cc70cc228141268c22849f40545af42439176283a05ec2bd1cfa02e405e82430ebd06ae0d5819b11b907a63a387e30ff2409c5938e2d162d05be5938983162e289c1278b58801f2e2c00740f784561594047827105de0c9c15980f7096611ec206886c81ef172c19f9118819700a40d880f10ac5029641a803b053d01de2fa816e801f408c007405d9e32443a007c00f00ee181402e407780ee003c969800f014a07a407b800f014a1c7c0658357021e13a435c84ef081a1f6c8ae40cb81ee032c3ff40f7801e02940f4800f014a1cb413080f700f1098600780a50d7242cc052800f09de1ae403b80190e5a1654694826106ae043c274840d08ba3c3c8ae426183ea0f920f1c6251db1029603b800f0f5a029474f80730f45029603b80cb014a1c7c137825503c609841aa41e380ee032c05292f303ea00641aa8f2d05ea0f92052c3550442082406580770032003c38f81e3066a0d5c1be80ff00d617141a0406b92a601ac32c80a480d701ac187c30f1e050cd6065871f0ffa078a052c0a5115e0cd21a0c4f91f750c3e37b87210eea447a0f1c07706aa08c411080cb001e1cb438f81e306ae043c137842b02fb1a34002817d08c1078e06583550462078a137caf51d061e32131c641236d07a697984c882fb09bc23141038abe1dbc01440cb801e1abc3f98077801e1cb400a86af00ee42cc1874077801e00541aa8acf00961c7c327404b8ec61c7c802804b1f42168c3ab404b8d5e036c82c400f8206003c0f48103001e4bcc03b856b00321c7c025858322f218941aa8209044208c4131817d05b61fec32082770d1e3edc0fa895301961dd41b6866107761e24388888f100a2e4c74c404b8206003c03b871f00960d54110826184620984741864107da0fcc0658af484af044c08d871f00523c64407404b8206003c0258221046205f638f8321004a1552025c103077e003e0818257001e040c9618341001e01dc081872d06920d54104822102fa012c4a9810300ee0d5411082090ad6006438f823f01163edc31291df0bce19643ba83348693003c0f1c71f04da0d5a0bec72d0b2e0d240be835d07de078a0eec3cd1df9018e320823c801f01dc081871f001e0d541ab82210462018a076c481047d018e1e392a906da0dbc07980631a863edc065400f8e3e0d540768601047e07d4396810300ee0884118804b0ad61c7c04586210e16) (ReplayFast.packedGroup 6 0x3b41e5803901020d5c07f835504120d7425b819b07620984455887506f609e201cc4d306f6167c6118bed184e177c6164035971639d401a8021001e1c7c464803903ba408c1ab92f306aa10ac08a810f04120884131809700e63a7c11f813b017e10ec8b8403986aa08c4007823301962324104803504c601640108763210600e411f802508761b3c28c819f0ad603fc1d240cb80b2195c010405986aa08cc1048059001e00d41b088c900420adc38992f300f2056202cc03500421c7c2e290bf00b2408c1ab92f306aa10ac3618115021e08841a0809782fa09ba02cc71f004242fc01a800f06aa088411982310d860d5c08c810f1df203fc104853f00b215ac215868d08a101660fe92790a52210441d88750fce018404b88c6806b008401a871f06aa18040a8403580421c7c01a87630d5e437c5c5864e806b2e2c14680350042003c1ab835501fe045408782091cea0c1c464808110fa22ac02c8875225e09e420682ad20550166040887d050e13c201ad2f3004300841aa8231006a08cc1ab871f00b2032c13685ef04621c7c27f84dc819739d402c802117160d54118835701961ddc73940cb80420f2c010803506aa08c411085ab00b2003c0108355046602045c588c306ae03fc796859503d601e40c8848110d623dc69082b280b300d41aa82210e3e16ec2aa8e7500b21f6c408405980420d5c5c583550462044c13b82210aaa00d406582bf00b223845fd80cf07920ccc09d847f017d033e1aa822117160e7c3e8845b07710166065805900420d5c5c583550462044c13b82210aaa00d4119871f0d863fe406787550dd60daa067c355171639cc0b0800f1e5a0d5c44a88c3046603fc0c888f7049a07ac1108593073e140496783dd1182431444940cb86aa0d5c118811311d200d202cc35504620884220403580420d541108357046200d40d88b8b02ce0e8c07f8f2d0466003c38f86010e1a155434f87771df20e842e683350ea61d843aa88c3019606442b588f7044500d673a803500b217343a8802106aa2e2c1ab82330412003c149808111860e8c15280ff2166149c13088ab0b3e1f8443f889706b900d602c80211716003c461835707460a941aa822102ce03fc11982090e3e0cd406d80350e82098467040358102033c45588c1006a44bc43a88430fbe0b4206dc71f00420d541108b8b06ae059c02c83a304623da434f844a80b3003c0108b8b06aa08cc1ab83a3054a088407f82310882230c796819103d6082414982810282093447b80590e82343c68c83651821016647b84d109920dec02c8bec819f02041438c8514e601645b1404b883a1e0a019cc6714f205a466d402197161c7c02580cf0066036c3fe804b019e3a7c2c1835720fa07ac01081dd00e61a5405f84eb00de039a010c3570096044c2878585004210ec27440db9d3e1d8c119891b09521adc5b7804907da314406d928703e63a9405f80cb079e234a067ce75019e07d40078125204620ac1314125801e033c1b0832503ea012c28788a7204616140b78713111e20141ab80ff20fa046c0c888f7024a07740b2802703f207cc037886e82cb0d5c08987990c4209541b683bb24560a72092c1f506c205bc38988ad11061f9c463837b09dd033e1468e75064a003c19c835720fa03fc0fa804b0322033c0b28124819f020443e885b07e60d6c44788c111560a7c33b86271136210c43a8e2f057a0bac2bd80cf18fd0af647782bd05d638ba19cc04b0e3e143c1ab811302361602192c04b0b06179c2c3835722ce1f2407a856285a3331c658902919c90ab68978c810cee2182143c8c11156210c43a864b0dfe189c2958cb484c702041b088ad1156220c43a81b309ae44bc3ef8cff191e450465d41b399ee33e467a80a5260105be0fa8c8519ee31845398cd9014a058c235833882b322d445687e7118e100447340a799ee3184611907516c502964668cf6812f100426b4061984633dc630910716c5012e73a83570e3e012c0528097020e076c5c5907d01fe14fc0f581f5001e06442ca80a70ec6408c137826d002e00ec0c784bd00c1029e052804b012e14fc38f8357020e165403c800f01fe2e2c83e81f5032207ac2628159046623dc68f8dcf1aea373416880a6820f02ec375848e812f39d41ab804b001e05bc04b80790b2a06cc083822b0ca106ce2ca8079001e0d8407f8243020e436c26982b7077e0d22083c1eb01fe07d483e81910976224445188f70365025e1ab80a502de07ac00780ff0b76041c0c4809703ea0d7a0c8c1eb08dd041e025800f06ae05bc8118b8b03d60d8407f81f520fa11bc08388a282df0d5c052804b0b72178c7eb816f106e13a20b7c7650725029673a835700961c7c05281db106e397c38690230c810296007804b02de2e2c1ab907d01fe029438f811302362bd412a868d0f3218243758f1907f218cc0508763031e1ecc230800506a9063e1b787c10eb5028644081f503d6254c47b80a10e2622b426884c9110601c403e8c8f191630e40db8c8c82df063c052804b1cea003c8118b8b01fe07d483e816f096a22020c7c0a5009639d426381eb001e12ec48d8881112223dc451807d06b23cb45a08d6f06f630ac1538bdc820f0adc38984bb03ea090c1df831d1fee0dec26c8c1a814b39d4156902300961c7c052826f04aa0d5c41b8262814b)) (q (ReplayFast.packedGroup 6 0x296008805f0eca17b44728466812f23241b087470ff201840a082a702b1018e00886930e3e205c386822101ad017e5c5805e80c32a044d6405f8022154c1ba800f0e3e2324174853f090e017c85f86c304664c4c3728359102a0fec07f84db00c5017e007801120460ba444f814106f605bc4498b1717da308c6158395180900ce8668ea503aa19ba010c8cb1419004673a8010803f1d043a189b6802300cc0088b8b0e3e007c195823e803f00cc008835504622e2c1e392a901ca09da008cb8b004200cc38f80110ec61ae43a985bd0712104400f84fd06ad007e01983cb00232e2c010801f002200cc48c85cb0e3e1acc26086010056188430b88fe80570d64075810f09660aec229401f9716408c0088033003e00ac010871f0ff63be402f82210c4205fc3ed866480bf1c7c1ac86c7106e025c27e402b801e0044010824900561d040b7402b80221c7c811801f06aa082400780210982092404088c30fde21cc41f827906ae03fc2cf837b02de423c60d401f827600465c580330056408c00780110042007c15b402b971600ac0088703006500ae00788c30022408c01980210056105c06580ff112a09340248355041239cc0b088c10fde1eec43984f904f20634449404983d61cfc5068ccd18560be4261402b802200cc010812504420d5c3cc816708f21f5a008c03300420044015822b011e04ba015c03300221c7c01084c10056165481180810b961a5c1c7804904620d5c08786170abe231421c4049805601e42ca800f0e3e0d6407580ff021e157c074805f006a1dac57892790a5220ec42383b1162e2d341278982806b01e4460887f10962ff44ef8c9b195e4054652402b85f64022008cb8b001e408c461871f004200cc26080110b2a01e41ab80ff112a20dc0ed802b00be0d541048034805716f423e84e104fa00ac2d982b90d16138c0248e7880bf1d0468a8c11197a04ac4f940118e3e008401988d5082e032c00882b50a3e0e8a008c71f11aa046c2098011057611f41d140558e2a344c40e89de80672e2c00780f706c201540108033049605a438f88c900c207741ab902306aa1fec07f8115010208241108ef90f5e1a3c0d887ef1f6e02cc43987a904f213e4271885d08ba017c002856b06e2049c0af406186aa05a40738081004200cc12580f7001e23241b082090fde22b44398883028209e41bd8b17184e30b40db8c2a80ab2e2c07b80210066092c0b4800f06ae408c1aa80ff0412015438f803300c20d5c087811506aa088434680f7204609bc00281690a7e1654347846281331654231405580aa02044648361014a052c1b087ef10fe21cc3ef8098814b33e405283ee80c3003c07b80210066092c0b4835701ce167c0a0806101fe23241b0817d0a7e090c03c80db097505f62cf9279052e12dc04c8345093105be608837b13e5052e0cd830480c301843fa81b280ab311402a8cb481ef00cc010871f098203dc0a54169a5e600ca0b2c6eb095900ce0198acf0041056e0408361188a2ff4355829880672e2c01941598736054643e83810532058c521414197ba0dec4df413d8e86215a02acb45196232ec65c831d0cee0152086ca5f14c240a45364091988a312c8148c5880c721f43f78747107e1fe447392790a5500ce010803301ce018c04882490ffd024603180e70066003c1aa82091df20242031c13b006700cc0fa8021001e1c7c1aa8209044208cc1188141027a04341db8062827b020443e8543007604f473282792056319c53c8cb519b602645c4414180420d5411882210e3e105c0658113028214ec008414186aa00cc01084170196044c57a80050e3e08c4110868d03ba063c1e7885d0051032e2e38448807729f40cd8a0f03ae21e2019c021001e1c7c0738033028200ec10482211df2032c048c08103ea21f442d815106b6282c3f7403b8066008401d85bd229617bc13a875e8077050400780e700663be404081f510fa016442d835b0fde22ac439877b02a219dc87983fb06b2076c0488837004238bc26a84a7007612bc3a586b3037500ee0ed874d04a21bcc3ac883507a20c3401d829a82a328141f18566828300cc09dcf93004100ce00781f5004204ec12184bb0066165403c814106ae03fc0ed8e9d04d20b0c06d86ab13be20746cf4141801e04ec073803300f207d443e814104120d6407f887f0b3d00ce09d80e703ea00841aa8209044200cc1db8799025900ce01085c7001e0adc3898243077e21f43ba83f10c4e03fc27380328277003c07381f50eca04ec1aa820920420506040887d0a8606ac73287df03ce09e209ec54308f619dc6338cb519b602645c48a0881231de494a8041053609ac048413b8042049411880ed8b1a03b4027412580420d6408d80ed8eca170c20b858d060613d40f740e7842e008206dc3610e2a22b444184311996312c0db8ccc819f29ec6348cdf19722e2450640cb84920edc04bc5171f7d016671f8039962e2c9c5138b4513062d641de8398804339d40104035810221fc4558cb51962064c65d4021804200d41ab810f06aa08c41108b8b047e1c7c1c7832b027a00e40d886011f6e02d42f385688073003c01a8b8b06aa08cc1ab80ff04420084979871f0072179473980b504a6066485f84f70d86056c2b587a08073008401a871f171608fc1aa832b06ae003c11980ff25e6) (q (ReplayFast.packedGroup 6 0x7602387ad0ec6003c38f811307122bd40c7801d01ba07ec1e78107219a1f2c73485fb0b8244040c48240803b046c08987630e3e1abc2af80530a621c32003c3570022003c38f8007003a0d54023811f089619ac3e480f50c4a18dc317836f06e203ac1e783cd000a009c3608f6b0b2a00b62718464804f082441b911b0652026429f903d004e254c04080ff005a13c401d80cf012239943429094805b03fc01f802d0eea1ee44eb402d829a184c0a4402788320cfa00ec01106ae001c0ed800f003a099455f80b9091a0dba00ec357001e004438f801d01ea03c40d4401d95ea0042003c71f06ae00743e58007005a0d5200ec35702260044007871f004e036c00e402786ae044c008800f0e3e14bc00ec35515ea06a406e80b90919001e38f801106ae001c3e5801d0e161e6412f878c803b001c1ab811b022606ba003c0e500220074074800f066e0d5c08d81130e3e19ec06d80eb1d4641f405080a5004e1cac00340db8236144c29980a8814b41f405080a501b503961ab81130e3e03943e580e681cb0d5c089871f01ca1c3428980e78c2a0d52072c01101ce0d5a00ec357023603b4072871f003a170429f8273128903961ab81130e3e00743e5853f25820fac30a9312803b003c1ab811b01d21d942e0801d0022061c22385e9022604fc29f871f084e03941f5846281cb004400780e481d30d5c08d81130e3e14bc0749297102d03a61ab852f01d2046c1aa80eb801e1c7c7c040a1a0fa07d407f858105ea041c1f280a081d3004438f83570a5e1c34073c00f0d01039638f81a8814f3dc401ec03d014d036e0038027804e2dc206bc70b001e1c7c3c6831304c901767ae805c81ab0f3c09b837281973db472a82ec816f14048df40a99ee2029e007871f1d9202c406f891c814b390c7bf870d20e60dcc05e86a31fa21d643a685b4812f003c091409195ce2adc56f8ac515962a64873407f857202fa033c067074101a67318fbe80c7089411b86b5020501860dc80d4805f16fc0b9802e80bf2a9c5508aa51546226454f405980860b9202ac0d500864022028d0c9007e216c02880550d0a284c5628ad912e215ec56c897115a607643db405594e6339466c8cb109222812028caa918d61a1463040498b1a0c0a020c50d0ed900e63088622806b10047de402d844a1552013c0270afe15cc4bd402792fa15dc5a4401d9dde083c764401b82662132008c00f06f2240c007c011105e39d438f8011001e085400e823f0035007638f8011001e08542f7801d22963fac831874d1c81007600785170bde004459c8f008037003c1ab8b8b00361c7c0088215040a18dc47584e8801f004400d871f06ae003c0e08115071e007487f81750b7e03a411e83c90442081c05a84750329007638f801106ae003c0e0870d021e046402e85211716009c00d801d0169009e008871f0c35007638f801b00221bac013838f00fe1d9485f8b3306aa08cc30d91630d86065c27284a6801f2e2c1ab801d005a076c00d800f046608c401c877722c5003e00788c306ae0074016853f0b2a3a7403c805503b603fc00d8035007201248b181610e8e23043de8843021a06340eb88a88073003c461801106ae0074016853f00f216540f581db1d3a03fc38f863710621c340a780410a06064447b8d211b322074212926d18f100d600d8011051a20cc989402d802200b408984cc803b0d5c008801b0e3e007441b81db1cbe1c3431b8b8b02cd007638f88190021006e73a801d00361a6c00840338236120a00ec0110036007428b85ef00660d5c01a8485106e408c2218689051615a489b84612192487201ac823002100ce2f78011047e1114054401d97160072010c87d07e5007600d80110e3e007410a823e803b00cc007801d11920d5c07f887d00b2076c0c181eb006a0b0c811808102b61d1c45688c10ff23a2c421814100420a9c0b7815104ce36f4283859d1eae4232019cef90035007600d825b0021006e73a801b0f2a004200dc011003a1c7c019823f004e006c31c823c80672e2c008801d0072433401982c1062e17d438586390ea243ac03485b48073003c01c80510b3e1c5425d81eb00f2165419f803506c200843f7883f00be03fc0ed809108620b0c15388011b9d017e00780510b3e1c5425d8243067e00d41b088ab0fc2008448d82b70c52050415386cd127e02dc36a82d680a34bcc5c5800f067e00748118039056e16ec02880210c520184171812d00be0d2c13a8ea480c31c7c00e851100a21cac089811b00c5017e0f59023001e2504171812d040211641fd81d306b2082416e4051803a0f54008403585d2004200ec01100a200d412e837115ea00743e44035801e00d45c588c8806b003c01c80510b3e1c5443e91f300690146008805104ba2d0c57a4051a5e6003c01c805120462e2c43e8021067e0adc38988ad1d161d1c3fc84bb02820a9c0b7910702a2306c7858c0480a300445c582e8807300443ca853f0022017c028803925e6020400787650bda23941b088c90aa6170c46080a71086167c03092790c52025c0528b1713623014153823f2116009407f8c2d03d21b4495740a58e8e1fe488383450a962d3204bc00f028100e602f80110eca17b4472800f00a20294040853f11920d843a387f90072239c04b814102de0d144d88a43096e2e2201cc35d0071) (ReplayFast.packedGroup 6 0x368a9803e800f454c00a40058b7216c2001c71f0022001400d8007001a4aa4953817100060324158869302ae17fa001d2a902e24a9c36483c7016a21442d2875f0eb2020c35084cf16761d3400181a702da00aa006c0050042172c125801b001e1c7c013808f0026043c08a8691005a0a5413882ef001a068c184833d103e02b2016c10f0e3e0894259868f010621b2006c08f0b960a5413882ef03460c248df90ed001a16b41f5401380420014013808f0d8200442e580070e3e0d644989031034a08940df81ed015e004c0708b5701f642bc02e8aba804f0014008801b0e3e009c10a8032804f006c0088005005a0d5c0878115004e097c57a402d800a008400d800f0e3e00b40878119022a1a442d3835523ba0902016c011000a00842e58007001e0d640d0802d026612e403a8043079e3d4c1b9402d8042477400d4021800a006c010802d0e3e085442a402d8042001c00d800506aa0894016859506ae0704259871f087900b6979800480430014016802f0042001400d871f11b2207a010c005002200b4017801b001e00ec1aa8357022a008201dd2c10a3a198a016c0110e3e006c0168215000a00ce1ab81c10966097c985402d800a4bcc00d800f0e3e0d5c08781150d22169c2908fb706aa44f41204007802200143b28007078e4aa43018171031d001e002800706ea00441b181870c3218fc308861e800f001c1ba801106c6061c002800f005a0d5409980330a7e0612019ce81017d00b638f90bf0b8a003c1aa803b0f6204cc01986c3219a274c2f185210da206e407540078036001438f90bf0b8a004495092f30c5e1afc1c580c106aa08a432a80070bd61e141b1818715ea18bc05181ce80370044007806106aa001438f801b06ae043c016822509661a3c375886c805b00f41aa8357000a045408780530036172c008800f1ea603ac1b68af5079e145c0c2802d1eda3c540d1402d8022014c1aa800506ae0454075810f001e3d4c57a83710aba15441b683cd079e00b400d403d86aa0d5c0028115021e014c00d8011001e1d942f6804680433d4c57a401b80360d540088005001e00843b187ad01ba0d5c087836d15ea0f3c74f803d044a0624162819d0c1e37da01ec71f06ae001408c801100a610ac1aa800f00421eb406e836d079e043c57a8371022a03ac2a8855d06fd008600d8355000a003c38f805300c60d5c08c842b00aa089401087510e9a06741628df7019602dc3f884b2804300440028355001e014c1ab871f00aa089400d8021096614741be81a900ee1232010c00506ae0464031801b12a60d5402a82250e3e014c008842b022a03fc007867b041212cc01e8fb70e1606a40e38069016601ac7b6805908c615ac0108461061e140406e88ed074e017a035c10f001e162c0d180e30e0d01a62ca856d08c5015638f8053000a0d5c08c842b022a03fc031800f0cf6006c1aa820900aa01ac0344075830a4b6a034c8c904c5018e029801b06aa0044002800f0e3e1d942e290bf0d8608941738063021e3be457a8abf031d018e2e281a50a7e1b4401280fb00d1014e1aa8011000a0d5c08782290472003c38f83c103962bd403a848d01ad001e003805280370044007801b00c34a9c83d8051878e0db200dc00506aa0144007871f06ae043c08a80610b961acc00d8225011e2154347816480c300141ab81150232043c008835500a200ec38f842b00c2018c02ac355001e1ec4075851700a901861aa8061044a00141ab81150232043c00880510076157c01e40618e3e0044002835500a20d5c08c842b022a043c007803b0f6244cc1208f5301d601540ff836d06e20c9c22983cf079a2cdc7d4895d0aba034c2318f152015017638f85cb0d6600ec007805d2062023c25c81a502d603ec0f6870d06ee038407184a1001901762e586b3026612e4021801a80ab0d542ca80a6807b0d5438f808b0b2a0174054803d0f39014e03084b90086132a028c71f254208e41148631047a197405e8c728077003c38f90bf09821ad4358813300760454023cf531df22bd201dc5c500c214fc3684033801e04cc2e28119050612e436880548043008404f840a804f07840d740078cfe08f2002c00500224aa4003835701e6009c01981b4804f4a9c95483c7001e41ec1b991d7003b17bc4144005803a00143038052800b009c38f8011000e007412f805306aa08dc3c08357000a082401d800f008e0204225811f0cd61f2431291af16fa3be42e785ef0ad607ac028895302920f1410887750cc2428a023c25f0e3e011a029c007003a009c1ab803b001e1f12023c2150f3100ee38f862f058e112c11d8354804f00443a48007003a0d5401382250e3e08542aa401d800e0044007803b003a0d540fd8ead008e025c1ab88370199011e1e0813906dd0076007803b20f6001c8bc820304ca2afc057830b0eb21d2c3a68047003a3e4c1fe401d800e45e4101800f003a3d4c08d88fc803b001c8bc86330f320072023c00722f2080c0078abf0eb21d341ac858504ad00ee1ab800700221c7c0138355008e089411c836d06e20f3409c87c922f2157c3208fb71e32143c2c281f908c6117406f81f2804f0d5c0038011001e1c7c1aa837102721f2428781ca803b0e44003c0110bfe0d5c008800f0e3e001c1aa8047003a047c22587c901ea213c07586070351)))) (q (q (ReplayFast.packedGroup 6 0x1ccc45888b30e2609fc3b9898f0d92261a006c011001900c628d8454804b39e4142400d801a3be4012400d804a1cb40fb800d04ba270c837837102721a4c22785f6801b00bc00c872d0fb2003408581c90af22624018854701120132018c031004901363968409003242f44588871004a07dc3ef8473041210dc2b2829325520f1c953831b02f2016c1b6400d8fb200bc012872d03ee16147c9804f001a0134197808104aa3bda027c72d004a3e4c4c485850a1e07dc00c8409003a082410f822d205607e443b85cf10d2013c2a386bb065e01763d6876309d61bb2027c4d91851009639681f7004a008c12e805d085e151c027810b00a6019c2e285db131213b4046808f04320dc45a880f10349019e02780530e5a07dc012801900da1cb41d98408809f1cb40fb802300ba1634027804d0101013e012805d0e5a07dc4e1802304ba1634027801d045a113c304837101e244fa012c33100ba1cb400c80250216014c1888067131100963ec802500ba163439681f7009a010e0118080804b01742e0872d03ee189c027801d0412087c11683df004a0064396804300f5017602e872d03ee09744e1821d0c5a0da4853844f01aa1b72036ce4704120da202ec02f00321cb40fb805d021607244c482af00ea1cb42ca8d290662021c0f5840902423c0c6f4818b1b15017603a872d03ee017419782af0fb2006403a90bd116221c4313872d03ee191c1f383fb04120a74151801d04aa01b4334845b064501763ec8019217a22dc3bd88b110e2189c39681f70e26151c3ef864704120fec04b86c10b8e070c16c84090ac206f402e8436812f003400e40318d8201cc3d68e9f0ec600c43e6409184b214da046c08d0836026a045c743228902262bc90bd116222dc438893b0ef6105481540878e5a00cc08585470fb2014c18887330c4e0f9c4c488b1116e0824438877b11ad020e87684d507b21b82033c03300321d9408580530e6622c449d83fb0136021c02c4065870a124a006c00f00321cb42a387d91312189c390802f09b201942b585850e660f9c45888b70412209c3bd800d02861582032c04d001e020412a821f093a1584362806500ce008a026c089045a01b420f81170099008e011825515e90206322866880ff02fc1e7815c80f728ac3ba8743086d01d61c292f680d723cc1fa870b0a2a144c08b86cb0b21013e2c6800f082e3a8c02783e1013501a6169857d0afe2e6a033c3fb22b1018e03190a480bf11f43598e791806036409a827b0d5217cc03f405d8d660ad40978087073e1e4c23b86a8803b0d540039071003a01741aa854880bb0d5400e805f003228ac1d783b3084628dc314805d14621c8c033806905aa15cc84c8733080622c445c8853110a21a495492a702c20a94785869d080e0bf43064069818a28aa02ec01d075e0ecc211805f1456285400c800700d20b5402e850f22f2161495492a700c20b6c8eb82b1081e3d443204069803a017c3018a2a80cf1c8c36d401d86aa0074396898880c70d343ba401d86aa007200fc50f22f2078c29a401d803e07ac02f80190e5a10240fb8385005e0bf40e4810b06d21f64390801d25ee22f200ec385071a00643888585003a263c3a087471f7a1ef41fd892300c203fc8829144803f007c02f80110a7e160c39684090e220e341c2898d131e142481e85cf002a03144c34059830e1d5c3ac85e9097d007e02f80190e5a1c44008810b03ee0e3402c805306d214fc30187d9003e00d2030c3c7257e248c3a6806680bf240c396800f1651017651781c9145901662008012808f170438e800f11e614f428a8427023a01b422f403b8b760d2a015c571018d00860758ed2802b0eb4148400d8d6a11b426c831505e2137c03d80892006126c304846907f61a947e781110abd001e006800700221cb495d81f6801b003400a80210056196a017c38525f1008620e800d80221cb4010800d180e07da006c00d0042027400380110e22042c3ec929d0afa4b0c02a855b115622241c2828512e60f5c0db8986801b008400380110e5a07dc60380110fb21c84006809d258601542ad8f028043001c008872d00421afc017856b03ee1084068903b044e1c2c029813916fa07e41b7843f089a074436e82a2805f008435f83fb002a0044006872d03ee042c3ec915301a21c8418f8733002622c441e852d222e0d44935402187f600448a9802f0ab2008401d810a804300440068020805f00440178ef900a500be1fd8011001a00bc2ad8020805f454c96180068043004c0854015800e0044006872d0e2200840fb8409002a01643ec8721217a22c401781bd003a011c8a2402f805e3c0c1498a2a80b31c6c04e863108520c8428a870c80ab0e145c24047878e16ec3d585f107ed007600e88a680870f1c345829280431cb400880070086454c023802103ed011e35f92a9052605ec06881f680431afc60384210042024a009c711002622c439986f52595004e41e80128087010c008804700a70e143d340478022042c8a98a15001a00fa021d15300222854006810b1df200ec01fc03d0e7e297421a403d9e061ee43908108807715e42be8e7e80731cfc2b040338e461c843ea402f870a2eda016c58d007100ae38582891f9d009e00d82e280433c1c1138ee906d9006e05580ba802b15ac0254013846a223a008c72d0005) (ReplayFast.packedGroup 6 0x7e011871b06ce18c41fd8421083a08f403c806b24ce2c4a00ec0810bfe006e362862b102610da00bc0051cea0f0a008c01113ce1fb2007c25d0c5e1e32006ce750005001673a80031cea07dc0078005001a40741d392d3086d0036002800f1cea0e9c21b80c5001a003c73a800525360e9c21b801d0102005c00783a7070e10da00bc00d001e0e9c21b929b0a8a473c01f80690d8a4a9c1529301110e22141fd889b0106010a002ce75002e3be40028347002d0016006800f000a01ac00b8545003600dc034801f01021b1439f8713059e11c454b8035210a01b41fd84691312135402b401f801a003c012801b006e01a42a2800500d6005c3b280590a7e2c4c3a087270a0a1c4c061803500c60fec4c4899b03de00ac0428408803700340078025002e190c011848b1386061c1c3837506c618b41b48611017e429c19d80e1065a187c1228489094e006a002c0170b0617fc00b8005003e1eb489481c50b1a1e9200fc00d001e009400b80050efa2c4c2a281870eca00dc21b8059003e02c405785090eca1704007840902c616343088447008e173c1fd859d092e04c200fc0af0b8207940164005801a003c012801704ba122c002800d002e0d8c1ba81870092006e0078b130a12020421b87131312006c29c840880372c4c23584370c7e178403640058a22178c2798004802f003400780170036007c2ff8433078e0084040873f1d4a00a2010c3c7001a003c03580370c4e0074752806d0a8a01a401087410dfa2c4c3648249020a128c4c4402180d6189c38980c3006a1dd41fd89890426017c359917b00422c4a00fc00d001e009c040801f086e1d0c00d806b002e00a43b187ad00e63a7c34a80bf1e9e01bc4c48867054500a6389888f113622b444188ab006e151403480c306321b1446d806d0b6e2622013c01f001a003c21b801b002e10cc123874300d600dc31387130a8a01a406180350eea1d1c44783fb131208243de889b0d660924589802122f61494109910500da070c204402180d6141c389888f1136218c4568e8b0fde20fc01a8989018610141ff83fb0c4e1dd4294804f01fe041448289011336176417082df03be040403685d50ba6411c10587c6803f003400784370e86006c00b8037086601e42ca800d001e01ac01285050e4e189c38987ef00b610c484088491336054c0a283fb208e153c26a82aa8037007c969801f0e3a190c00d850f00e61eb474f80bf0d2a1614275806f00ba0a8c10d86bb0041006e00f8acf001a003c00b801f0f5a009421987130c862624123808106c222b4745801b213e2c4a00dc71d001e14440148027003600ec01e8177085900a61608511001e0b3403b8787012900965d8838313d5007e012801f0b0a01841e38051081e107c1b78255027200a200fc025001a003c00b80690a8a10cc7c98585131213640078713086e1d0c3f78ff710e60f6c74885cf0eae1d3400f40258bfe009201bca0907062f2a012c00d001e005c03485450a4610cc38984370e861fbc456888f10e6220c431804117962ec44cd80c3205615d40ef83fb006e411c86e8e8d080e13544c48b1321620092020c7130e8622b43f38383202e27ac46f8a090c4e030c393804d09b20102034c54500d219dc1c18a08802f25b41c3825d00f6005c1b68011039a0eec006800f09160d8438988ad111e1f9c4318071177e2e944cd9309055102068fb828480f70e1c006800f0a8a0974389801700f216541b683bb00f62efc21b8ba51762266c0ef87430862411c17981550db218b46a2407b84ba0db400881cd077600340078713086e1d0c45687e7091601c200bc00d001e008c12e87130e3a005c304908706da00441b083bb039a22b43a387e7100e01c45df899b03be18b40d6407184ba003c21b838306860e5c50682a71306087431686dd054101b64c183831601005e12e801715e901ae49489de80d32f4433b8bca80cf019c58083ab170d019e1da83a9164d018e3138062808319dc31387270eea00dc106834d214a142c020405b8a0a4984218404f8eea0d4c14b404d8e2623043ba8ff710d20d341ed860b114a15048234043875e0f645df846d172d00fe1d78bca807b16ec28882c10dd100761e39018802309741b8400d8022007477c800c802b26247c9810a801b003401e8a15003a0e141c6898d0e4600fc029872d003a003401e8a15070a0e344c68723007e15ac204871305fe40f44c785cf0a1200541498986807f006478187410e86263c1f48986807b007401f8ef9001a0e141c682f700a600f201fc01d0b0600341c2838d05ee007439681f7007a15ac035841f008500f64c6872300323c0c3a185ff130d0076017872d009e07ac0068a15009a07dc00c8385071a0bf400e810b00d20724723898904120da401e803f0e8209244c7401d870a0e344b9872d08122854321871d0a1e3e4c00e89891e5a01f4038802101fe107c35e404f8e5a07dc0068019070a0e3417b805b131e1d0402780691c8e0b2410483690fb1013e006838d05ee01342e4804e80b700341c2838d05ee1cb40fb801900b601a472382090d920da404582c90fb1016e2df800d071a0bdc026804f8032456447e83fb081e107c088847108ae1582026c00d003201340f58a1500ea0e141c682fd131a1c8c45e404d870a0e3400682f712e601d400c898d0e46)) (q (ReplayFast.packedGroup 5 0x1c3e9880d180e034424f8121084204e4018836f0302024a007c001051e002600580070b120052003c0010012001c00f80098002002c00286bf001208bc007873b0fa6301c06885450866004c4c4808107f6107421084d90c561b145688017063e2c4c24a846b0dbe209200bd1cf01260a943664005800a0f4c39d800a800f08bc003400b8016000435d832f0955001e87e800680170004005873d002e1c6c11786bf101a0a3c6038c77000e0fec012806b0a0a42fc03580810e7e2b4408291cf2381005e005873d002b00141e940138fb200da005c0010026002c11780090d7e39d40078007180e31dc068841d209a0c7c3128aaf131200942a28433006e020458986c50ba223c2009c001001e002c11786bf000e301c63b80d107f610740908013239e020403c806b020a07c2009d04d0e1608bc0488c07084231dc35f871b1d2a116404991bd157617f466b839d01f9003e000828f0017001473a83d28003002c77c8001002a002c00290710e5a07dc00c8017101a003c08585ff0762004c1f283fb06ce015200bc72d03ee20340294015870a2cba000c00100161cf40fb400180023be40054001802a002c07c80152576005c00580150e7a2b4494d80250a8a01b401b806b0a0a00044cd85710bfe007421b813d06cd000600580150e7a009400b806b006e1c9c036854515a24a6c3b2838b000217142ff84370e86007402c86b109f60794404834e800326240368409024204140004017802a203400540158016001439e83c2801f1c6c007400180fa00043bc86991e5a0a8a005c00b002339d40fb400b801600bc00580110f5a1d8c00a8e9f00e61a5405f82cb003d005600887630f5a006c008800b000a091c3f28701003200e43c840118016006473a8017004200443e992c30ab2015438885470fb21584390888f0d8a051c44d81290029005e0058021002239d400580210066006400b802300ca00642ca8d291e0617fc2ad40238066107403a83670dde17e2010c00b003f00148384017870a002a008c71b138647743178011000d002e73a8433001639d40028017178a1adc06887ad0ec60c04343807e802f002c3d68763002e006e35b868701a20c0403f40179cea005a005c00b003e39d40028bc50fee2f2c3e9828517a22c0496189db260222343f1801b15a2225c2c282090095007e0058e750e2e005c3e987f72586006e73a80670a8a01b401b801b0101005e0028e8e8017005c38d800f1cea005c010929b17a22c045e5831d1762266c00f857503be0a142ff89db170e4c04005888b041221a487e90dd172d008600b871b001e39d400b929b0e2e15140368037003a) (q (ReplayFast.packedGroup 1 0x2c00480ef000a08bc8268c070cfe0a8c22c844d16f900260008007008a0012003c00100121c6c00780070d7e42fa007c00f0002002435f822f0016) (ReplayFast.packedGroup 0 0x39d40018b29001a00440008007065e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33026 : (runProg 6 (evenMask 217) (s33026,get4 s33026 0) p33026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h76 h89 h94 h96 h100 h116 h119 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33026 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3611,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4890 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5476,Z1729,Z1729⟩,⟨Z2461,(R Z7683 u116 116),Z2461,Z2461⟩⟩,⟨⟨Z270,Z3800,Z270,Z270⟩,⟨Z982,Z5062,Z982,Z982⟩,⟨Z1914,Z5738,Z1914,Z1914⟩,Z2675⟩,⟨⟨Z444,Z4305,Z444,Z444⟩,⟨(R u7 Z1145 7),Z5206,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2080,Z6029,Z2080,Z2080⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z649 u69 69),(R Z4781 u76 76),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5334,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R Z2267 u36 36),Z6987,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z892,Z4931,Z892,Z892⟩,⟨(R u100 Z1754 100),Z5496,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2505,(R Z7826 u119 119),Z2505,Z2505⟩⟩,⟨⟨(R u7 Z308 7),Z3830,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5105,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1957,Z5763,Z1957,Z1957⟩,Z2755⟩,⟨⟨(R Z489 u76 76),Z4562,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u32 Z1200 32),Z5230,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2131,Z6335,Z2131,Z2131⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z701 u94 94),(R Z4803 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5378,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R Z2320 u46 46),Z7240,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z913,Z4961,Z913,Z913⟩,⟨(R u100 Z1797 100),Z5547,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2556⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨(R Z1073 u69 69),Z5153,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1995 7),Z5799,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R Z543 u76 76),Z4703,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u57 Z1239 57),Z5273,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2190,(R Z6816 u116 116),Z2190,Z2190⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z736 71),(R Z4849 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 Z1556 32),Z5403,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u126 Z2386 126),Z7300,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3488⟩⟩,⟨⟨⟨Z162,Z3758,Z162,Z162⟩,⟨Z961,Z5027,Z961,Z961⟩,⟨(R (R u100 Z1867 100) u116 116),Z5575,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2613⟩,⟨⟨(R u71 Z368 71),(R Z4042 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1106,Z5184,Z1106,Z1106⟩,⟨(R Z2055 u36 36),Z5835,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z599,(R Z4754 u76 76),Z599,Z599⟩,⟨(R u28 Z1347 28),Z5298,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2236 u123 123),Z6898,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z780,(R Z4869 u76 76),Z780,Z780⟩,⟨(R u1 Z1663 1),Z5455,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,Z7475,Z2429,Z2429⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z4896 u76 76),Z864,Z864⟩,⟨(R Z1735 u36 36),Z5482,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7713,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z290,Z3806,Z290,Z290⟩,⟨Z986,Z5066,Z986,Z986⟩,⟨(R Z1923 u69 69),Z5744,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2684⟩,⟨⟨Z456,Z4338,Z456,Z456⟩,⟨(R u71 Z1158 71),Z5213,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6043,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2952 121)⟩,⟨⟨Z654,(R Z4788 u76 76),Z654,Z654⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5363,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2274,Z7158,Z2274,Z2274⟩,Z3372⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3674,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z899,Z4937,Z899,Z899⟩,⟨Z1758,Z5503,Z1758,Z1758⟩,(R u57 Z2512 57)⟩,⟨⟨(R u7 Z317 7),Z3837,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1044,Z5113,Z1044,Z1044⟩,⟨Z1973,Z5769,Z1973,Z1973⟩,(R (R Z2769 u119 119) u125 125)⟩,⟨⟨Z500,Z4582,Z500,Z500⟩,⟨Z1212,Z5258,Z1212,Z1212⟩,⟨(R Z2159 u46 46),(R Z6695 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3033 57)⟩,⟨⟨Z705,(R Z4807 u76 76),Z705,Z705⟩,⟨(R u62 Z1507 62),Z5384,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2334,(R Z7247 u119 119),Z2334,Z2334⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z4972,Z917,Z917⟩,⟨(R u100 Z1845 100),Z5552,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2582 u54 54)⟩,⟨⟨(R u7 Z340 7),Z3878,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,Z5162,Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z5807,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2846 u63 63)⟩,⟨⟨(R u28 Z552 28),(R Z4735 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1256,Z5278,Z1256,Z1256⟩,⟨Z2207,Z6885,Z2207,Z2207⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z745 71),(R Z4854 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1594 127),Z5409,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2393 126),(R Z7306 u119 119),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3500⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3762,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z968,Z5037,Z968,Z968⟩,⟨Z1871,Z5582,Z1871,Z1871⟩,Z2632⟩,⟨⟨Z387,Z4179,Z387,Z387⟩,⟨(R Z1123 u94 94),Z5190,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2061 100),Z5844,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R Z2928 u119 119)⟩,⟨⟨Z625,(R Z4762 u76 76),Z625,Z625⟩,⟨Z1384,Z5308,Z1384,Z1384⟩,⟨(R Z2241 u123 123),Z6911,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z806 u76 76),(R Z4873 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1692 65),Z5460,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2435 127),(R Z7484 u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,Z4914,Z879,Z879⟩,⟨(R u100 Z1741 100),Z5486,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2485,(R Z7721 u116 116),Z2485,Z2485⟩⟩,⟨⟨(R Z294 u69 69),Z3821,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z990 28),Z5073,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1931,Z5754,Z1931,Z1931⟩,(R Z2691 u36 36)⟩,⟨⟨Z473,Z4354,Z473,Z473⟩,⟨(R u71 Z1169 71),Z5217,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6209,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z678 u46 46),(R Z4792 u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1447,Z5368,Z1447,Z1447⟩,⟨(R u100 Z2282 100),(R Z7187 u119 119),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,Z4943,Z904,Z904⟩,⟨(R Z1788 u36 36),Z5534,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2538 121)⟩,⟨⟨(R u71 Z322 71),Z3859,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,Z5141,Z1054,Z1054⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,(R u126 Z2803 126)⟩,⟨⟨Z517,Z4631,Z517,Z517⟩,⟨Z1224,Z5263,Z1224,Z1224⟩,⟨Z2169,Z6749,Z2169,Z2169⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z714 7),(R Z4811 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5388,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R Z2344 u125 125),Z7273,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z4977,Z942,Z942⟩,⟨(R u100 Z1851 100),Z5562,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2593⟩,⟨⟨(R u7 Z344 7),(R Z3979 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,Z5169,Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z5818,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2878⟩,⟨⟨(R u28 Z556 28),(R Z4741 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1300 28),Z5286,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2219,Z6889,Z2219,Z2219⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z751 71),(R Z4859 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1600 u96 96),Z5415,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2402,Z7436,Z2402,Z2402⟩,Z3506⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3776,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z973,Z5044,Z973,Z973⟩,⟨Z1894,Z5713,Z1894,Z1894⟩,(R (R Z2663 u116 116) u123 123)⟩,⟨⟨(R u65 Z415 65),Z4218,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1128 u94 94),Z5198,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2069 100),Z5853,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z2935 57)⟩,⟨⟨Z631,(R Z4766 u76 76),Z631,Z631⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z5318,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z2246,Z6935,Z2246,Z2246⟩,Z3319⟩,⟨⟨Z811,(R Z4880 u76 76),Z811,Z811⟩,⟨(R u65 Z1700 65),Z5465,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2440,(R Z7510 u116 116),Z2440,Z2440⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z4923,Z886,Z886⟩,⟨(R u100 Z1750 100),Z5491,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2501,(R Z7811 u119 119),Z2501,Z2501⟩⟩,⟨⟨(R Z298 u69 69),Z3825,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1008,Z5095,Z1008,Z1008⟩,⟨(R (R Z1949 u46 46) u54 54),Z5758,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2740 u54 54)⟩,⟨⟨Z485,Z4522,Z485,Z485⟩,⟨Z1194,Z5224,Z1194,Z1194⟩,⟨(R u121 Z2123 121),Z6299,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z685,(R Z4796 u76 76),Z685,Z685⟩,⟨Z1470,Z5373,Z1470,Z1470⟩,⟨Z2310,Z7198,Z2310,Z2310⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z4950,Z908,Z908⟩,⟨(R u100 Z1792 100),Z5540,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u71 Z330 71),Z3863,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1064,Z5148,Z1064,Z1064⟩,⟨(R u7 Z1987 7),Z5784,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2812 126)⟩,⟨⟨Z535,Z4673,Z535,Z535⟩,⟨Z1231,Z5269,Z1231,Z1231⟩,⟨Z2186,(R Z6791 u116 116),Z2186,Z2186⟩,(R (R Z3120 u92 92) u123 123)⟩,⟨⟨(R u7 Z722 7),(R Z4819 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1520 62),Z5394,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2377 126),(R Z7288 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3455⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,Z5010,Z948,Z948⟩,⟨(R u100 Z1859 100),Z5570,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2608 u116 116)⟩,⟨⟨(R u71 Z364 71),(R Z4018 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1100 u54 54),Z5176,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2044,Z5826,Z2044,Z2044⟩,Z2897⟩,⟨⟨Z564,(R Z4747 u76 76),Z564,Z564⟩,⟨(R (R Z1340 u92 92) u94 94),Z5290,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2226,Z6894,Z2226,Z2226⟩,(R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127)⟩,⟨⟨Z771,(R Z4863 u76 76),Z771,Z771⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5424,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R Z2425 u63 63),(R Z7443 u119 119),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3783,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z977,Z5049,Z977,Z977⟩,⟨Z1902,Z5723,Z1902,Z1902⟩,Z2668⟩,⟨⟨(R u65 Z428 65),Z4289,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1137 7),Z5202,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2073 100),Z5860,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2940 57)⟩,⟨⟨Z641,(R Z4774 u76 76),Z641,Z641⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5322,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2254,(R Z6957 u116 116),Z2254,Z2254⟩,Z3328⟩,⟨⟨(R u1 Z823 1),(R Z4885 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z5469,Z1706,Z1706⟩,⟨(R u127 Z2446 127),(R Z7628 u116 116),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z4891 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1731,Z5477,Z1731,Z1731⟩,⟨Z2463,Z7705,Z2463,Z2463⟩⟩,⟨⟨Z287,Z3801,Z287,Z287⟩,⟨Z983,Z5063,Z983,Z983⟩,⟨(R Z1919 u69 69),Z5740,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2677⟩,⟨⟨Z447,Z4306,Z447,Z447⟩,⟨(R u7 Z1146 7),Z5208,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z650 u69 69),(R Z4782 u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5335,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2269,(R Z6990 u116 116),Z2269,Z2269⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z4933,Z894,Z894⟩,⟨Z1755,Z5497,Z1755,Z1755⟩,⟨Z2506,(R Z7838 u116 116),Z2506,Z2506⟩⟩,⟨⟨(R u7 Z314 7),Z3831,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5108,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1963,Z5764,Z1963,Z1963⟩,Z2764⟩,⟨⟨(R Z490 u76 76),Z4571,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1201,Z5231,Z1201,Z1201⟩,⟨Z2136,(R Z6343 u116 116),Z2136,Z2136⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z702 u94 94),(R Z4804 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5379,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2323,Z7241,Z2323,Z2323⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z914,Z4964,Z914,Z914⟩,⟨(R u100 Z1799 100),Z5548,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2560⟩,⟨⟨(R u7 Z337 7),Z3875,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1074 u69 69),Z5154,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1996 7),Z5800,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2821⟩,⟨⟨(R Z544 u76 76),Z4714,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1242 57),Z5274,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z6837 u116 116),Z2194,Z2194⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z739 71),(R Z4851 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1579 u63 63),Z5404,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2388 126),Z7302,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3489⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3759,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z964,Z5031,Z964,Z964⟩,⟨(R (R u100 Z1868 100) u116 116),Z5577,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2619⟩,⟨⟨(R u71 Z369 71),Z4058,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1109,Z5185,Z1109,Z1109⟩,⟨(R u100 Z2057 100),Z5838,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R Z2925 u116 116) u119 119)⟩,⟨⟨Z609,(R Z4758 u76 76),Z609,Z609⟩,⟨(R u28 Z1348 28),Z5301,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R Z2238 u123 123),(R Z6899 u116 116),(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z788,(R Z4870 u76 76),Z788,Z788⟩,⟨(R u1 Z1666 1),Z5456,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2430 127),(R Z7478 u119 119),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z871,(R Z4898 u76 76),Z871,Z871⟩,⟨(R Z1736 u36 36),Z5483,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7716 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z291,Z3808,Z291,Z291⟩,⟨(R u28 Z987 28),Z5067,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1924,Z5745,Z1924,Z1924⟩,(R Z2687 u36 36)⟩,⟨⟨Z459,Z4342,Z459,Z459⟩,⟨(R u71 Z1161 71),Z5214,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R Z6095 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2961 121)⟩,⟨⟨Z664,(R Z4789 u76 76),Z664,Z664⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5364,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u100 Z2276 100),(R Z7168 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨Z901,Z4938,Z901,Z901⟩,⟨Z1763,Z5504,Z1763,Z1763⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z319 71),Z3840,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,Z5138,Z1046,Z1046⟩,⟨Z1974,Z5770,Z1974,Z1974⟩,(R Z2770 u125 125)⟩,⟨⟨Z503,Z4603,Z503,Z503⟩,⟨Z1215,Z5259,Z1215,Z1215⟩,⟨(R Z2161 u46 46),Z6713,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z707 7),(R Z4808 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1509 62),Z5385,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2336,Z7266,Z2336,Z2336⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z938,Z4973,Z938,Z938⟩,⟨(R u100 Z1846 100),Z5557,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R Z2585 u54 54)⟩,⟨⟨(R u7 Z341 7),Z3879,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1078,Z5163,Z1078,Z1078⟩,⟨(R u71 Z2012 71),Z5809,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2848⟩,⟨⟨Z553,(R Z4736 u76 76),Z553,Z553⟩,⟨Z1288,Z5282,Z1288,Z1288⟩,⟨Z2210,Z6886,Z2210,Z2210⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z746 71),(R Z4855 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1595 127),Z5410,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2394 126),Z7348,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3763,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z969,Z5038,Z969,Z969⟩,⟨Z1879,Z5584,Z1879,Z1879⟩,Z2655⟩,⟨⟨(R u1 Z389 1),Z4189,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1124 u94 94),Z5193,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2062 100),Z5845,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R Z2929 u116 116) u119 119)⟩,⟨⟨Z626,(R Z4763 u76 76),Z626,Z626⟩,⟨(R (R Z1388 u89 89) u92 92),Z5310,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2242,Z6912,Z2242,Z2242⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4874 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u65 Z1694 65),Z5461,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2437 127),(R (R Z7488 u116 116) u119 119),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z4919,Z882,Z882⟩,⟨Z1743,Z5488,Z1743,Z1743⟩,⟨Z2487,(R Z7722 u119 119),Z2487,Z2487⟩⟩,⟨⟨(R Z295 u69 69),Z3822,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z997,Z5083,Z997,Z997⟩,⟨Z1937,Z5755,Z1937,Z1937⟩,(R Z2692 u36 36)⟩,⟨⟨Z476,Z4359,Z476,Z476⟩,⟨(R u71 Z1172 71),Z5218,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z6217,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z679,(R Z4793 u76 76),Z679,Z679⟩,⟨Z1461,Z5369,Z1461,Z1461⟩,⟨(R u100 Z2285 100),Z7191,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z905,Z4945,Z905,Z905⟩,⟨(R Z1789 u36 36),Z5536,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 Z2541 121)⟩,⟨⟨(R u71 Z327 71),Z3860,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1056,Z5144,Z1056,Z1056⟩,⟨(R u7 Z1981 7),Z5779,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2806 126)⟩,⟨⟨Z518,Z4642,Z518,Z518⟩,⟨Z1227,Z5265,Z1227,Z1227⟩,⟨Z2171,Z6760,Z2171,Z2171⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z716 7),(R Z4816 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5390,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R Z2345 u125 125),(R Z7276 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5006,Z943,Z943⟩,⟨(R u100 Z1853 100),Z5564,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2596⟩,⟨⟨(R u71 Z361 71),(R Z3982 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1087,Z5170,Z1087,Z1087⟩,⟨(R Z2024 u119 119),Z5819,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2884⟩,⟨⟨(R u28 Z558 28),(R Z4744 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1302 28),Z5287,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2220,Z6890,Z2220,Z2220⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z758,(R Z4860 u76 76),Z758,Z758⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5420,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2403,Z7438,Z2403,Z2403⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3778,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z974,Z5045,Z974,Z974⟩,⟨Z1897,Z5714,Z1897,Z1897⟩,(R (R (R Z2664 u116 116) u119 119) u123 123)⟩,⟨⟨(R u65 Z418 65),Z4235,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,Z5199,Z1129,Z1129⟩,⟨Z2070,Z5854,Z2070,Z2070⟩,(R u57 Z2936 57)⟩,⟨⟨Z632,(R Z4768 u76 76),Z632,Z632⟩,⟨(R (R Z1393 u89 89) u123 123),Z5319,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2248,Z6941,Z2248,Z2248⟩,Z3322⟩,⟨⟨(R u1 Z814 1),(R Z4881 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z5466,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2441 127),(R Z7520 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,Z4926,Z887,Z887⟩,⟨(R u100 Z1751 100),Z5492,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2502,(R Z7813 u116 116),Z2502,Z2502⟩⟩,⟨⟨(R u7 Z304 7),Z3827,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1017 u92 92),Z5096,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5759,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2741 u54 54)⟩,⟨⟨Z486,Z4535,Z486,Z486⟩,⟨Z1195,Z5225,Z1195,Z1195⟩,⟨(R u121 Z2125 121),Z6307,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z689,(R Z4797 u76 76),Z689,Z689⟩,⟨Z1472,Z5375,Z1472,Z1472⟩,⟨(R Z2316 u46 46),(R Z7200 u116 116),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,Z4955,Z910,Z910⟩,⟨(R u100 Z1793 100),Z5542,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u71 Z331 71),Z3866,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1067,Z5149,Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z5786,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2813 126)⟩,⟨⟨Z538,Z4675,Z538,Z538⟩,⟨(R Z1232 u96 96),Z5270,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2187,Z6793,Z2187,Z2187⟩,(R (R (R Z3121 u92 92) u116 116) u123 123)⟩,⟨⟨(R u7 Z723 7),(R Z4820 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,Z5395,Z1553,Z1553⟩,⟨(R u126 Z2380 126),(R (R Z7292 u116 116) u119 119),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,Z5016,Z950,Z950⟩,⟨(R u100 Z1862 100),Z5572,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R Z2610 u116 116)⟩,⟨⟨(R u71 Z365 71),(R Z4022 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1101 u54 54),Z5178,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2050,Z5830,Z2050,Z2050⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u28 Z565 28),(R Z4749 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1341,Z5293,Z1341,Z1341⟩,⟨Z2228,Z6895,Z2228,Z2228⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z773,(R Z4864 u76 76),Z773,Z773⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5425,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2426 u63 63),Z7463,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3525⟩⟩,⟨⟨⟨Z247,Z3793,Z247,Z247⟩,⟨(R u28 Z978 28),Z5052,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1903,Z5730,Z1903,Z1903⟩,Z2670⟩,⟨⟨(R u65 Z431 65),Z4291,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),Z5203,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2074 100),Z5864,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2942 57)⟩,⟨⟨Z644,(R Z4775 u76 76),Z644,Z644⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5323,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2255,Z6978,Z2255,Z2255⟩,Z3335⟩,⟨⟨(R u65 Z840 65),(R Z4886 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5470,Z1712,Z1712⟩,⟨Z2449,Z7636,Z2449,Z2449⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z4892 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1732,Z5479,Z1732,Z1732⟩,⟨Z2472,Z7707,Z2472,Z2472⟩⟩,⟨⟨Z288,Z3803,Z288,Z288⟩,⟨(R u28 Z984 28),Z5064,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1920 u69 69),Z5741,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2679⟩,⟨⟨Z452,Z4307,Z452,Z452⟩,⟨(R u7 Z1148 7),Z5211,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6031,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z651 u69 69),(R Z4784 u76 76),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5336,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u100 Z2270 100),Z7017,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z4934,Z895,Z895⟩,⟨Z1756,Z5500,Z1756,Z1756⟩,⟨Z2507,(R (R Z7851 u116 116) u119 119),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z315 7),Z3833,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z5109,Z1023,Z1023⟩,⟨Z1971,Z5766,Z1971,Z1971⟩,(R (R Z2766 u119 119) u125 125)⟩,⟨⟨(R Z492 u76 76),Z4574,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1205,Z5232,Z1205,Z1205⟩,⟨Z2151,(R Z6347 u119 119),Z2151,Z2151⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z703 u94 94),(R Z4805 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5380,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2325,Z7243,Z2325,Z2325⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,Z4968,Z915,Z915⟩,⟨Z1805,Z5549,Z1805,Z1805⟩,Z2576⟩,⟨⟨(R u7 Z338 7),Z3876,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1075 u69 69),Z5155,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1997 7),Z5802,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2826⟩,⟨⟨(R u28 Z549 28),Z4722,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1248 57),Z5275,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R Z6879 u116 116),Z2196,Z2196⟩,(R u62 Z3183 62)⟩,⟨⟨(R u71 Z740 71),(R Z4852 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,Z5406,Z1591,Z1591⟩,⟨(R u126 Z2390 126),Z7303,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3495⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3760,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z966,Z5034,Z966,Z966⟩,⟨(R (R u100 Z1869 100) u116 116),Z5578,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2620⟩,⟨⟨(R u71 Z370 71),Z4103,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1114,Z5187,Z1114,Z1114⟩,⟨Z2058,Z5841,Z2058,Z2058⟩,(R (R Z2926 u116 116) u119 119)⟩,⟨⟨Z620,(R Z4760 u76 76),Z620,Z620⟩,⟨(R u28 Z1349 28),Z5305,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2239 u123 123),(R Z6900 u119 119),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z799,(R Z4871 u76 76),Z799,Z799⟩,⟨(R u1 Z1672 1),Z5457,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2431,(R Z7481 u116 116),Z2431,Z2431⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,(R Z4899 u76 76),Z873,Z873⟩,⟨(R u100 Z1739 100),Z5484,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7717 u119 119),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z292,Z3809,Z292,Z292⟩,⟨(R u28 Z988 28),Z5068,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1925,Z5748,Z1925,Z1925⟩,(R Z2689 u36 36)⟩,⟨⟨Z461,Z4349,Z461,Z461⟩,⟨(R u71 Z1163 71),Z5215,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),Z6173,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩,⟨⟨(R Z675 u46 46),(R Z4790 u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5366,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u100 Z2279 100),Z7183,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z902,Z4941,Z902,Z902⟩,⟨Z1765,Z5506,Z1765,Z1765⟩,(R u57 Z2525 57)⟩,⟨⟨(R u71 Z320 71),Z3841,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1049,Z5139,Z1049,Z1049⟩,⟨Z1975,Z5771,Z1975,Z1975⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨Z514,Z4610,Z514,Z514⟩,⟨Z1220,Z5260,Z1220,Z1220⟩,⟨(R Z2162 u46 46),Z6731,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3071⟩,⟨⟨(R u7 Z710 7),(R Z4809 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1510 62),Z5386,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2339,Z7267,Z2339,Z2339⟩,Z3443⟩⟩,⟨⟨⟨Z87,Z3729,Z87,Z87⟩,⟨Z940,Z4975,Z940,Z940⟩,⟨(R u100 Z1848 100),Z5559,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2586 u54 54)⟩,⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,Z5165,Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5812,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u28 Z554 28),(R Z4737 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1290 28),Z5283,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2212,Z6887,Z2212,Z2212⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z748 71),(R Z4856 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1597 127),Z5412,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2396,Z7407,Z2396,Z2396⟩,Z3503⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3764,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z970,Z5040,Z970,Z970⟩,⟨Z1885,Z5709,Z1885,Z1885⟩,(R (R (R Z2660 u116 116) u119 119) u123 123)⟩,⟨⟨(R u1 Z395 1),Z4191,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1126 u94 94),Z5194,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2067 100),Z5848,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z2930 u116 116)⟩,⟨⟨Z628,(R Z4764 u76 76),Z628,Z628⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z5316,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨Z2243,(R Z6915 u116 116),Z2243,Z2243⟩,Z3317⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4876 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u65 Z1695 65),Z5462,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,(R Z7499 u116 116),Z2438,Z2438⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4921,Z883,Z883⟩,⟨Z1744,Z5489,Z1744,Z1744⟩,⟨Z2489,(R Z7728 u116 116),Z2489,Z2489⟩⟩,⟨⟨(R Z296 u69 69),Z3823,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z999,Z5085,Z999,Z999⟩,⟨(R (R Z1945 u46 46) u54 54),Z5756,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2719⟩,⟨⟨Z483,Z4362,Z483,Z483⟩,⟨Z1182,Z5219,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6219,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z680,(R Z4794 u76 76),Z680,Z680⟩,⟨Z1464,Z5370,Z1464,Z1464⟩,⟨(R Z2291 u76 76),Z7195,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,Z4947,Z906,Z906⟩,⟨(R Z1790 u36 36),Z5538,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u71 Z328 71),Z3861,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1058,Z5145,Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z5781,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2807 126)⟩,⟨⟨Z519,Z4655,Z519,Z519⟩,⟨(R Z1229 u96 96),Z5266,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2183,(R Z6762 u116 116),Z2183,Z2183⟩,(R (R Z3118 u116 116) u123 123)⟩,⟨⟨(R u7 Z719 7),(R Z4817 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1518 62),Z5392,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2346 u125 125),(R Z7285 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3737,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z5007,Z945,Z945⟩,⟨(R u100 Z1855 100),Z5566,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2605⟩,⟨⟨(R u71 Z362 71),(R Z3990 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,Z5172,Z1088,Z1088⟩,⟨Z2030,Z5820,Z2030,Z2030⟩,Z2885⟩,⟨⟨(R u28 Z560 28),(R Z4745 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5288,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2222,Z6892,Z2222,Z2222⟩,(R u127 Z3247 127)⟩,⟨⟨(R u32 Z768 32),(R Z4861 u76 76),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5421,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2405,Z7439,Z2405,Z2405⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3780,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z975 28),Z5047,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1899,Z5715,Z1899,Z1899⟩,(R (R Z2665 u119 119) u123 123)⟩,⟨⟨(R u65 Z422 65),Z4246,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),Z5200,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z5855,Z2071,Z2071⟩,(R u57 Z2938 57)⟩,⟨⟨Z635,(R Z4769 u76 76),Z635,Z635⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5320,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2249,Z6942,Z2249,Z2249⟩,Z3323⟩,⟨⟨(R u1 Z817 1),(R Z4883 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5467,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2443 127),(R Z7562 u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z888,Z4927,Z888,Z888⟩,⟨(R u100 Z1752 100),Z5494,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2503,Z7818,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z305 7),Z3828,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5100,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1951,Z5761,Z1951,Z1951⟩,(R Z2744 u54 54)⟩,⟨⟨(R Z487 u76 76),Z4546,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u32 Z1197 32),Z5228,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2126 121),Z6331,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z696,(R Z4799 u76 76),Z696,Z696⟩,⟨Z1487,Z5376,Z1487,Z1487⟩,⟨(R Z2318 u46 46),(R Z7201 u119 119),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,Z4956,Z911,Z911⟩,⟨(R u100 Z1794 100),Z5543,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 Z332 71),Z3868,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1070 u69 69),Z5150,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1992 7),Z5794,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R Z540 u76 76),Z4695,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1233 u96 96),Z5271,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2188,(R Z6804 u116 116),Z2188,Z2188⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u7 Z725 7),(R Z4822 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 Z1554 32),Z5399,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2382 126),Z7295,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z5017,Z952,Z952⟩,⟨(R (R u100 Z1865 100) u116 116),Z5573,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2611⟩,⟨⟨(R u71 Z366 71),(R Z4031 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1102 u54 54),Z5180,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2052 u36 36),Z5832,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u28 Z566 28),(R Z4752 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1342 28),Z5294,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2230,Z6896,Z2230,Z2230⟩,(R u127 (R (R Z3261 u119 119) u125 125) 127)⟩,⟨⟨(R u32 Z774 32),(R Z4865 u76 76),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5429,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2427 u63 63),(R Z7473 u119 119),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3527⟩⟩,⟨⟨⟨Z267,Z3795,Z267,Z267⟩,⟨(R u28 Z979 28),Z5054,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1905,Z5733,Z1905,Z1905⟩,Z2671⟩,⟨⟨(R Z436 u89 89),Z4295,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1141 7),Z5204,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2075 100),Z5866,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z2943 57)⟩,⟨⟨(R Z646 u69 69),(R Z4777 u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5324,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2258,(R Z6980 u116 116),Z2258,Z2258⟩,Z3337⟩,⟨⟨(R u65 Z843 65),(R Z4887 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1717,Z5471,Z1717,Z1717⟩,⟨Z2454,(R Z7641 u116 116),Z2454,Z2454⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z859 u89 89),(R Z4895 u76 76),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1734 u36 36),Z5481,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7712,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z289,Z3805,Z289,Z289⟩,⟨(R u28 Z985 28),Z5065,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1921 u69 69),Z5743,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2681⟩,⟨⟨Z453,Z4330,Z453,Z453⟩,⟨(R u7 Z1149 7),Z5212,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6041,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2951 121)⟩,⟨⟨Z652,(R Z4785 u76 76),Z652,Z652⟩,⟨(R u28 Z1410 28),Z5338,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2273 100),Z7038,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z4935,Z897,Z897⟩,⟨Z1757,Z5501,Z1757,Z1757⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 Z316 7),Z3835,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1032,Z5112,Z1032,Z1032⟩,⟨Z1972,Z5768,Z1972,Z1972⟩,(R (R Z2767 u119 119) u125 125)⟩,⟨⟨Z493,Z4578,Z493,Z493⟩,⟨Z1209,Z5233,Z1209,Z1209⟩,⟨(R Z2157 u46 46),Z6509,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z704 u94 94),(R Z4806 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5383,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2332,(R Z7246 u116 116),Z2332,Z2332⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z916,Z4969,Z916,Z916⟩,⟨Z1817,Z5551,Z1817,Z1817⟩,(R Z2581 u54 54)⟩,⟨⟨(R u7 Z339 7),Z3877,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,Z5158,Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5805,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2832⟩,⟨⟨Z551,(R Z4733 u76 76),Z551,Z551⟩,⟨(R u57 Z1253 57),Z5277,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,Z6884,Z2198,Z2198⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u71 Z742 71),(R Z4853 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1592 127),Z5408,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2391 126),(R Z7305 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3761,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z967,Z5036,Z967,Z967⟩,⟨(R (R u100 Z1870 100) u116 116),Z5579,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2623⟩,⟨⟨Z386,Z4171,Z386,Z386⟩,⟨Z1121,Z5188,Z1121,Z1121⟩,⟨Z2059,Z5843,Z2059,Z2059⟩,(R (R Z2927 u116 116) u119 119)⟩,⟨⟨Z621,(R Z4761 u76 76),Z621,Z621⟩,⟨Z1358,Z5307,Z1358,Z1358⟩,⟨(R Z2240 u123 123),Z6909,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u126 Z3301 126)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4872 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1689 65),Z5459,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2433 127),(R Z7482 u119 119),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R Z4901 u76 76),Z877,Z877⟩,⟨(R u100 Z1740 100),Z5485,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2482,Z7718,Z2482,Z2482⟩⟩,⟨⟨Z293,Z3818,Z293,Z293⟩,⟨Z989,Z5069,Z989,Z989⟩,⟨Z1928,Z5750,Z1928,Z1928⟩,(R Z2690 u36 36)⟩,⟨⟨Z472,Z4351,Z472,Z472⟩,⟨(R u71 Z1167 71),Z5216,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z6175,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2965⟩,⟨⟨(R Z676 u46 46),(R Z4791 u76 76),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1414 28),Z5367,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2280,(R Z7186 u116 116),Z2280,Z2280⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z903,Z4942,Z903,Z903⟩,⟨(R Z1787 u36 36),Z5532,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2535 121)⟩,⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1051,Z5140,Z1051,Z1051⟩,⟨Z1976,Z5772,Z1976,Z1976⟩,(R u126 Z2800 126)⟩,⟨⟨Z515,Z4614,Z515,Z515⟩,⟨Z1221,Z5261,Z1221,Z1221⟩,⟨Z2166,Z6733,Z2166,Z2166⟩,(R u28 Z3081 28)⟩,⟨⟨(R u7 Z713 7),(R Z4810 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5387,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R Z2342 u125 125),(R Z7270 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3732,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z941,Z4976,Z941,Z941⟩,⟨(R u100 Z1849 100),Z5560,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2592⟩,⟨⟨(R u7 Z343 7),Z3955,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1081,Z5168,Z1081,Z1081⟩,⟨(R u71 Z2018 71),Z5814,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2851 u63 63)⟩,⟨⟨Z555,(R Z4740 u76 76),Z555,Z555⟩,⟨(R u28 Z1291 28),Z5285,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2213,Z6888,Z2213,Z2213⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z749 71),(R Z4857 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1598 127),Z5413,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2401,Z7430,Z2401,Z2401⟩,Z3505⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3775,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z972 28),Z5042,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1893,Z5710,Z1893,Z1893⟩,(R (R (R Z2661 u116 116) u119 119) u123 123)⟩,⟨⟨(R u1 Z398 1),Z4194,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1127 u94 94),Z5197,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2068 100),Z5850,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z2933 57)⟩,⟨⟨Z629,(R Z4765 u76 76),Z629,Z629⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z5317,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z2245,Z6934,Z2245,Z2245⟩,Z3318⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4877 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u65 Z1698 65),Z5464,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2439 127),Z7508,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,Z4922,Z885,Z885⟩,⟨(R u100 Z1749 100),Z5490,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2498,Z7798,Z2498,Z2498⟩⟩,⟨⟨(R Z297 u69 69),Z3824,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1002,Z5086,Z1002,Z1002⟩,⟨(R (R Z1948 u46 46) u54 54),Z5757,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2735⟩,⟨⟨Z484,Z4403,Z484,Z484⟩,⟨(R u32 Z1191 32),Z5220,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2121 121),Z6271,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z683,(R Z4795 u76 76),Z683,Z683⟩,⟨Z1469,Z5371,Z1469,Z1469⟩,⟨Z2295,Z7197,Z2295,Z2295⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,Z4948,Z907,Z907⟩,⟨Z1791,Z5539,Z1791,Z1791⟩,(R u121 Z2544 121)⟩,⟨⟨(R u71 Z329 71),Z3862,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1060,Z5146,Z1060,Z1060⟩,⟨(R u7 Z1986 7),Z5783,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2809 126)⟩,⟨⟨Z531,Z4666,Z531,Z531⟩,⟨(R Z1230 u96 96),Z5268,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2185,Z6789,Z2185,Z2185⟩,(R (R (R Z3119 u92 92) u116 116) u123 123)⟩,⟨⟨(R u7 Z720 7),(R Z4818 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1519 62),Z5393,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2347 u125 125),(R Z7286 u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3738,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z5009,Z947,Z947⟩,⟨(R u100 Z1857 100),Z5569,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2607 u116 116)⟩,⟨⟨(R u71 Z363 71),(R Z4014 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1098 u54 54),Z5173,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2038,Z5821,Z2038,Z2038⟩,Z2888⟩,⟨⟨(R u28 Z563 28),(R Z4746 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5289,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2224,Z6893,Z2224,Z2224⟩,(R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127)⟩,⟨⟨(R u32 Z770 32),(R Z4862 u76 76),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1614 32),Z5423,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2408,Z7440,Z2408,Z2408⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3782,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,Z5048,Z976,Z976⟩,⟨Z1900,Z5722,Z1900,Z1900⟩,Z2667⟩,⟨⟨(R u65 Z424 65),Z4254,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),Z5201,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,Z5858,Z2072,Z2072⟩,(R u57 Z2939 57)⟩,⟨⟨Z638,(R Z4773 u76 76),Z638,Z638⟩,⟨(R u28 Z1398 28),Z5321,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2252,Z6955,Z2252,Z2252⟩,Z3326⟩,⟨⟨(R u1 Z819 1),(R Z4884 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1704 65),Z5468,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2444 127),(R Z7586 u116 116),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z891,Z4928,Z891,Z891⟩,⟨(R u100 Z1753 100),Z5495,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2504,(R Z7822 u119 119),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z306 7),Z3829,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5104,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1955,Z5762,Z1955,Z1955⟩,Z2752⟩,⟨⟨(R Z488 u76 76),Z4558,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1198,Z5229,Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z6333,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z699 u94 94),(R Z4802 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5377,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R Z2319 u46 46),Z7234,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z912,Z4960,Z912,Z912⟩,⟨(R u100 Z1796 100),Z5544,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3873,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1072 u69 69),Z5152,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1993 7),Z5796,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R Z541 u76 76),Z4699,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1234 u96 96),Z5272,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2189,Z6807,Z2189,Z2189⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z733 71),(R Z4824 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 Z1555 32),Z5401,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u126 Z2384 126),Z7296,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3471⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,⟨Z958,Z5019,Z958,Z958⟩,⟨(R u100 Z1866 100),Z5574,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2612 u116 116)⟩,⟨⟨(R u71 Z367 71),(R Z4041 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1103,Z5181,Z1103,Z1103⟩,⟨(R Z2053 u36 36),Z5833,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z568,(R Z4753 u76 76),Z568,Z568⟩,⟨(R u28 Z1346 28),Z5296,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2233,Z6897,Z2233,Z2233⟩,(R u127 (R (R (R Z3263 u119 119) u123 123) u125 125) 127)⟩,⟨⟨(R u32 Z777 32),(R Z4866 u76 76),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1659,Z5454,Z1659,Z1659⟩,⟨Z2428,Z7474,Z2428,Z2428⟩,Z3528⟩⟩,⟨⟨⟨Z269,Z3799,Z269,Z269⟩,⟨Z980,Z5059,Z980,Z980⟩,⟨Z1908,Z5736,Z1908,Z1908⟩,Z2673⟩,⟨⟨Z440,Z4302,Z440,Z440⟩,⟨(R u7 Z1143 7),Z5205,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2076,Z5869,Z2076,Z2076⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z647 u69 69),(R Z4778 u76 76),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u28 Z1404 28),Z5325,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2261,Z6985,Z2261,Z2261⟩,Z3351⟩,⟨⟨(R u65 Z847 65),(R Z4889 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1720,Z5474,Z1720,Z1720⟩,⟨Z2459,(R Z7672 u119 119),Z2459,Z2459⟩,Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33026 ok33026)
