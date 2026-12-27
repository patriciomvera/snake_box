import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s21154 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9150639005135377612858) (lf 155659) (lf 155659)) (node (lf 7583834161) (lf 999907975236206612) (lf 7583834161) (lf 7583834161)) (lf 8120901717) (lf 3293521)) (node (node (lf 14026940557) (lf 1035951068054077536) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 7010555471708161441828) (lf 1515577) (lf 1515577)) (lf 15369789605) (lf 1053942377691824182)) (node (node (lf 4228112407) (lf 1130500274499485732) (lf 4228112407) (lf 4228112407)) (lf 55531042086981) (lf 7584211025) (lf 819740902544556060)) (node (node (lf 401447) (lf 693631310173995020) (lf 401447) (lf 401447)) (lf 6375989323) (lf 3350935) (lf 8634031088580233429044))) (node (node (node (lf 1597579) (lf 13691240524) (lf 1597579) (lf 1597579)) (node (lf 12550856883) (lf 7231871356900223533078) (lf 12550856883) (lf 12550856883)) (lf 14832804045) (lf 3457381)) (node (node (lf 3557007381) (lf 1130493675819008012) (lf 3557007381) (lf 3557007381)) (node (lf 1414164371814629402) (lf 7674674288259443916838) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16040911015) (lf 102263910432826)) (node (node (lf 15101075613) (lf 1130525563401519142) (lf 15101075613) (lf 15101075613)) (lf 56630687883331) (lf 2056403) (lf 1008892086894460956)) (node (node (lf 8633913991695816810634) (lf 6272568601973985820684) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 5839167571) (lf 3326231) (lf 98964503134260))) (node (node (node (lf 614411) (lf 1032282) (lf 614411) (lf 614411)) (node (lf 134152566751396) (lf 7674674279463350894614) (lf 134152566751396) (lf 134152566751396)) (lf 105785658228184424395685918) (lf 3252619)) (node (node (lf 729111) (lf 138001460477972) (lf 729111) (lf 729111)) (node (lf 96114251522628260181950494) (lf 7453367412465659838520) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1630363545429098538) (lf 136348770959450)) (node (node (lf 12013854883) (lf 1130517867491098672) (lf 12013854883) (lf 12013854883)) (lf 99740291233317385855918090) (lf 16712130743) (lf 11543461932)) (node (node (lf 792728653582860428) (lf 747680004065902612) (lf 792728653582860428) (lf 792728653582860428)) (lf 121510599237829) (lf 3375413) (lf 136351656640566))) (node (node (node (lf 7527046280383705464964) (lf 1008922873220038740) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 7010501423015074758682) (lf 101717107859607) (lf 101717107859607)) (lf 1013431976714764496) (lf 819754097556504628)) (node (node (lf 6862900449933387776138) (lf 1130534358420930582) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12953526449) (lf 62129856929895) (lf 136348771008632)) (node (node (lf 1026919682631049378) (lf 1130525565414785092) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 130305886871693) (lf 8523604031) (lf 8412535051706494795828)) (node (node (lf 11879702699) (lf 972867685371379732) (lf 11879702699) (lf 11879702699)) (lf 135804250415303) (lf 3350935) (lf 12482986042)))) (node (node (node (node (lf 548883) (lf 12885934144) (lf 548883) (lf 548883)) (node (lf 864788446912544912) (lf 999917870841004052) (lf 864788446912544912) (lf 864788446912544912)) (lf 136904298930391) (lf 3473749)) (node (node (lf 1204243) (lf 123153758945376) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 8191246171619522560036) (lf 8120639543) (lf 8120639543)) (lf 130307497435301) (lf 100064887291958)) (node (node (lf 1302679) (lf 1130514568150859812) (lf 1302679) (lf 1302679)) (lf 125907840311491) (lf 811059) (lf 10469900316)) (node (node (lf 466993) (lf 792710503452540940) (lf 466993) (lf 466993)) (lf 7449862223) (lf 3244301) (lf 963869282344288308))) (node (node (node (lf 7158066364012550996100) (lf 128657088397396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824083) (lf 8191102048734865047574) (lf 12550824083) (lf 12550824083)) (lf 1826911) (lf 3408231)) (node (node (lf 1237015) (lf 1130504670935449612) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 7305766428382346068006) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 127008828350631) (lf 14228217940)) (node (node (lf 123158188507292) (lf 1130507971483648042) (lf 123158188507292) (lf 123158188507292)) (lf 12027736550504854511682) (lf 1728691) (lf 6715425585324827770924)) (node (node (lf 26941055131685) (lf 7674521151578461880332) (lf 26941055131685) (lf 26941055131685)) (lf 14430150867) (lf 3244315) (lf 8633913996089433210934))) (node (node (node (lf 1663115) (lf 15033417824) (lf 1663115) (lf 1663115)) (node (lf 34638441930775) (lf 7969849206241004863510) (lf 34638441930775) (lf 34638441930775)) (lf 15034212510) (lf 3416479)) (node (node (lf 1261056277933637652) (lf 1130488178931875862) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 106115691372719) (lf 8781623064364780814404) (lf 106115691372719) (lf 106115691372719)) (lf 9224444023324234498250) (lf 1117018061242564708)) (node (node (lf 1351717) (lf 1130507972423172152) (lf 1351717) (lf 1351717)) (lf 112163810721930) (lf 16712130777) (lf 1026915279752085548)) (node (node (lf 1062946280693858444) (lf 855766396733407252) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1098999269653364932) (lf 3506485) (lf 963870384271835190))) (node (node (node (lf 1187979) (lf 116556689178708) (lf 1187979) (lf 1187979)) (node (lf 105015642841239) (lf 7010528444612839030810) (lf 105015642841239) (lf 105015642841239)) (lf 15772459235) (lf 963869285632622644)) (node (node (lf 837756402512576650) (lf 1130500273828397082) (lf 837756402512576650) (lf 837756402512576650)) (lf 5033730115) (lf 69826438324327) (lf 8412490002516081475612)) (node (node (lf 1368103) (lf 1130525565549002822) (lf 1368103) (lf 1368103)) (lf 130305886822541) (lf 1040481) (lf 8633913994989921583156)) (node (node (lf 11745452199) (lf 891803990382395412) (lf 11745452199) (lf 11745452199)) (lf 122609976533143) (lf 3227973) (lf 8634031091878768312378)))) (node (node (node (node (lf 1204357) (lf 1116998268758130752) (lf 1204357) (lf 1204357)) (node (lf 105564995944592) (lf 6493947550754970746902) (lf 105564995944592) (lf 105564995944592)) (lf 136354006221012) (lf 3424599)) (node (node (lf 3422773267) (lf 126452293828710) (lf 3422773267) (lf 3422773267)) (node (lf 136901614297269) (lf 8781415882289246978086) (lf 136901614297269) (lf 136901614297269)) (lf 13208400242012121219142) (lf 963872584167505978)) (node (node (lf 12819095707) (lf 1130500274633703462) (lf 12819095707) (lf 12819095707)) (lf 125907840311429) (lf 2007267) (lf 8486457122796149047324)) (node (node (lf 90067113590792198824411146) (lf 891789696731086860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1513271052884099148) (lf 3162383) (lf 1008905281033994292))) (node (node (node (lf 107763146522757) (lf 14362034262) (lf 107763146522757) (lf 107763146522757)) (node (lf 1387139475112869924) (lf 7969759134248457289750) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 69825498701911) (lf 3244399)) (node (node (lf 963857191810515078) (lf 1130534357749841932) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 7453277332776530870314) (lf 1564735) (lf 1564735)) (lf 16711999717) (lf 116557561413716)) (node (node (lf 2617548835) (lf 1130517867088445482) (lf 2617548835) (lf 2617548835)) (lf 126458200121478) (lf 2007253) (lf 810742499382820908)) (node (node (lf 1351104630041640972) (lf 6789149493632830849036) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14430134419) (lf 3227943) (lf 8265006136212335362102))) (node (node (node (lf 1207006483456303114) (lf 15435956326) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 65425170161703) (lf 7674728322658879438870) (lf 65425170161703) (lf 65425170161703)) (lf 53332690018385) (lf 1116978478823964700)) (node (node (lf 50031738724379) (lf 1130500273559961622) (lf 50031738724379) (lf 50031738724379)) (lf 864796144299262110) (lf 15906726117) (lf 126452293746699)) (node (node (lf 55528894341157) (lf 1130534360702631992) (lf 55528894341157) (lf 55528894341157)) (lf 1679437) (lf 2056427) (lf 1008900882047959084)) (node (node (lf 4228259887) (lf 999881586956746772) (lf 4228259887) (lf 4228259887)) (lf 52232775720983) (lf 3424567) (lf 1008906380545622070))) (node (node (node (lf 1302667) (lf 1035945570495938646) (lf 1302667) (lf 1302667)) (node (lf 135802505322647) (lf 6272640672762163413028) (lf 135802505322647) (lf 135802505322647)) (lf 15504007363) (lf 1053941278180196404)) (node (node (lf 156132597514252) (lf 1130512368456482842) (lf 156132597514252) (lf 156132597514252)) (lf 14161584323) (lf 110621361578709332299202606) (lf 8412526031313100505116)) (node (node (lf 819750800901554310) (lf 1130525565817438282) (lf 819750800901554310) (lf 819750800901554310)) (lf 8707854109071898132620) (lf 991297) (lf 112162266251316)) (node (node (lf 16040452263) (lf 972870983906312212) (lf 16040452263) (lf 16040452263)) (lf 9076770979996205891734) (lf 3293511) (lf 1053944574500356154)))) (node (node (node (node (lf 1335431) (lf 117661435084876) (lf 1335431) (lf 1335431)) (node (lf 12282405043) (lf 6493992586751244533782) (lf 12282405043) (lf 12282405043)) (lf 1558297154224275482) (lf 3318163)) (node (node (lf 14161207443) (lf 136347898544240) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 7010591501604692099110) (lf 136352328261814) (lf 136352328261814)) (lf 15504007367) (lf 1035930177937129530)) (node (node (lf 14966841503) (lf 1130512369261789222) (lf 14966841503) (lf 14966841503)) (lf 1026932878448541828) (lf 2023651) (lf 954848891365916700)) (node (node (lf 129205167038635) (lf 999876089398591500) (lf 129205167038635) (lf 129205167038635)) (lf 14027423888) (lf 3293455) (lf 1053941276368257076))) (node (node (node (lf 1138699) (lf 14362329174) (lf 1138699) (lf 1138699)) (node (lf 1387139475112755220) (lf 7453277321781414592534) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 69825364451415) (lf 3482023)) (node (node (lf 188437) (lf 137999849668628) (lf 188437) (lf 188437)) (node (lf 69823216705591) (lf 7969876242132420296752) (lf 69823216705591) (lf 69823216705591)) (lf 2031844) (lf 1053959969877868630)) (node (node (lf 11476967587) (lf 1130504673351368752) (lf 11476967587) (lf 11476967587)) (lf 58829979623499) (lf 7986798647) (lf 8633913990591875072044)) (node (node (lf 97318390243469) (lf 7674674273965792755724) (lf 97318390243469) (lf 97318390243469)) (lf 1531272257522515988) (lf 3195179) (lf 116560447045686))) (node (node (node (lf 95118293049477) (lf 16643981424) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957927) (lf 8781623039076013375510) (lf 101717107957927) (lf 101717107957927)) (lf 15101321425) (lf 1008900883859898412)) (node (node (lf 85232590957989897477251082) (lf 1130514567211335702) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 4362592305) (lf 15906676909) (lf 128651921178730)) (node (node (lf 125906229502117) (lf 1130517868430622782) (lf 125906229502117) (lf 125906229502117)) (lf 44535388872717) (lf 1941725) (lf 1053936879261270060)) (node (node (lf 7449468971) (lf 765702099425329172) (lf 7449468971) (lf 7449468971)) (lf 119311441748167) (lf 3211583) (lf 1053942376819408950))) (node (node (node (lf 1433759) (lf 128650377511002) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 7305658340891777351716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 195719848542244) (lf 864791188308672523)) (node (node (lf 1302559) (lf 1130525562596212762) (lf 1302559) (lf 1302559)) (lf 15235342531) (lf 131407344877742) (lf 9150395794262824747036)) (node (node (lf 8486322024707295297670) (lf 1130534362313244752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5436465223) (lf 3187075) (lf 12080513076)) (node (node (lf 3288719405) (lf 999900278654697492) (lf 3288719405) (lf 3288719405)) (lf 5973401685) (lf 3244363) (lf 8634112156672061128762))))) (node (node (node (node (node (lf 286731) (lf 1053944575842664506) (lf 286731) (lf 286731)) (node (lf 11216124835161333678124) (lf 936859778536783892) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 8120967257) (lf 3342673)) (node (node (lf 1450129) (lf 1053965465624068192) (lf 1450129) (lf 1450129)) (node (lf 3825655861) (lf 7305703376888051138596) (lf 3825655861) (lf 3825655861)) (lf 15906676933) (lf 100064887177270)) (node (node (lf 6375596055) (lf 1130504672546062372) (lf 6375596055) (lf 6375596055)) (lf 1459212463857246274) (lf 7584210993) (lf 8633913981795782049820)) (node (node (lf 466983) (lf 738667307118788620) (lf 466983) (lf 466983)) (lf 7449731147) (lf 3547567) (lf 954862084565925940))) (node (node (node (lf 1335443) (lf 117661971955796) (lf 1335443) (lf 1335443)) (node (lf 12282388643) (lf 7305658333195195957270) (lf 12282388643) (lf 12282388643)) (lf 14832803997) (lf 3506533)) (node (node (lf 5704491029) (lf 1130494775330652172) (lf 5704491029) (lf 5704491029)) (node (lf 105015911276715) (lf 7969822193439333613606) (lf 105015911276715) (lf 105015911276715)) (lf 16577781959) (lf 1116994971498381370)) (node (node (lf 15101075601) (lf 1130534359494672422) (lf 15101075601) (lf 15101075601)) (lf 1468220762757849154) (lf 2056371) (lf 1035913684658733084)) (node (node (lf 8633913990596238000266) (lf 6493929530858903093260) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6107603027) (lf 3408153) (lf 1116991672091082804))) (node (node (node (lf 1155211) (lf 126458870415456) (lf 1155211) (lf 1155211)) (node (lf 134152768102564) (lf 7969822184643240591382) (lf 134152768102564) (lf 134152768102564)) (lf 105785658223678075989245982) (lf 3449251)) (node (node (lf 466965) (lf 138002265882644) (lf 466965) (lf 466965)) (node (lf 106115691405495) (lf 7674728341350577111096) (lf 106115691405495) (lf 106115691405495)) (lf 130307900137643) (lf 9060728922)) (node (node (lf 15235080355) (lf 1130522265537675312) (lf 15235080355) (lf 15235080355)) (lf 99740291233317385788735498) (lf 16577781975) (lf 123156845821996)) (node (node (lf 1062946280693907620) (lf 765694402843820052) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 9003002018649834406084) (lf 3391797) (lf 12214845494))) (node (node (node (lf 7527046286980976582794) (lf 1035944470044786772) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802102669479) (lf 6272640667264605274138) (lf 135802102669479) (lf 135802102669479)) (lf 7181475939) (lf 837768496066019380)) (node (node (lf 711654513434574986) (lf 1130493676758532122) (lf 711654513434574986) (lf 711654513434574986)) (lf 106115624272048) (lf 69826572574827) (lf 6641602571436743295004)) (node (node (lf 1026915284114751620) (lf 1130534361507938372) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 130306155323589) (lf 69826438225983) (lf 8633895980591412068404)) (node (node (lf 11879702695) (lf 792724797103849492) (lf 11879702695) (lf 11879702695)) (lf 119311441649815) (lf 3547567) (lf 123157785346106)))) (node (node (node (node (lf 548899) (lf 105561572720704) (lf 548899) (lf 548899)) (node (lf 105564995961004) (lf 1071975465952673812) (lf 105564995961004) (lf 105564995961004)) (lf 136904298930389) (lf 3490133)) (node (node (lf 1543675923) (lf 1117015861346893920) (lf 1543675923) (lf 1543675923)) (node (lf 466997) (lf 8191291207615796346916) (lf 466997) (lf 466997)) (lf 9003074083391570215076) (lf 12483387450)) (node (node (lf 1564831) (lf 1130525563267301412) (lf 1564831) (lf 1564831)) (lf 125908377182403) (lf 679987) (lf 136349911810076)) (node (node (lf 1333096279248781348) (lf 828739301008375820) (lf 1333096279248781348) (lf 1333096279248781348)) (lf 1712209) (lf 3260685) (lf 963869283820683316))) (node (node (node (lf 11074117765) (lf 14227996756) (lf 11074117765) (lf 11074117765)) (node (lf 6863008549520194945170) (lf 8781397859094644441110) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 53332690034775) (lf 3457383)) (node (node (lf 5838921751) (lf 1130507969470382092) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 7969849215037097885734) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 131407143297191) (lf 15704612970)) (node (node (lf 123158188507280) (lf 1130511270018580522) (lf 123158188507280) (lf 123158188507280)) (lf 127008023044291) (lf 9224480056518695862450) (lf 6862999537914772619308)) (node (node (lf 26941055131661) (lf 7969669056758351577100) (lf 26941055131661) (lf 26941055131661)) (lf 14295916739) (lf 3277083) (lf 837769594705231926))) (node (node (node (lf 1155085) (lf 15301738596) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 8191210135125922136086) (lf 31339772698647) (lf 31339772698647)) (lf 123160269340830) (lf 3383707)) (node (node (lf 1269787) (lf 1130493676490096662) (lf 1269787) (lf 1269787)) (lf 7084410014100092207262) (lf 9224444023324234498218) (lf 126453166243942)) (node (node (lf 3557138469) (lf 1130514569493037112) (lf 3557138469) (lf 3557138469)) (lf 128656552321162) (lf 16712130745) (lf 1035922479141044268)) (node (node (lf 1433647) (lf 909809593067159572) (lf 1433647) (lf 1433647)) (lf 1098999269854716100) (lf 3522869) (lf 1053942375477100598))) (node (node (node (lf 1187975) (lf 1053959967663145046) (lf 1187975) (lf 1187975)) (node (lf 100617327796375) (lf 7305703371390492999706) (lf 100617327796375) (lf 100617327796375)) (lf 15369789635) (lf 98965375369268)) (node (node (lf 1286173) (lf 1130504671874973722) (lf 1286173) (lf 1286173)) (lf 5033746499) (lf 69826438324303) (lf 8486276978811053899804)) (node (node (lf 6912663591) (lf 1130534361642156102) (lf 6912663591) (lf 6912663591)) (lf 8707854109071898132676) (lf 1040449) (lf 837768494254080052)) (node (node (lf 12819226795) (lf 936839987327189012) (lf 12819226795) (lf 12819226795)) (lf 9076798002144061571270) (lf 3162439) (lf 8634040099078023069754)))) (node (node (node (node (lf 1335429) (lf 105561572900928) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 6789095455934860443670) (lf 3691421747) (lf 3691421747)) (lf 136354476007638) (lf 3359067)) (node (node (lf 5570256915) (lf 1117021358502314090) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184567) (lf 6789194543922755797030) (lf 136902151184567) (lf 136902151184567)) (lf 13208400242012121219110) (lf 102263641817146)) (node (node (lf 14966579355) (lf 1103483074916057126) (lf 14966579355) (lf 14966579355)) (lf 125908377182341) (lf 2007251) (lf 8634031075386093895708)) (node (node (lf 90068884478223274941366282) (lf 909804095509004300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1513271053890756686) (lf 3211535) (lf 1026919679543509044))) (node (node (node (lf 1237127) (lf 123159664394326) (lf 1237127) (lf 1237127)) (node (lf 1387139475112869908) (lf 6789194535126662774806) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 53332690001951) (lf 3285391)) (node (node (lf 963870385950048390) (lf 137998775795732) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356244535) (lf 7674638261661448142890) (lf 35738356244535) (lf 35738356244535)) (lf 16644882660) (lf 1008922874092453972)) (node (node (lf 2885984291) (lf 1130522265135022122) (lf 2885984291) (lf 2885984291)) (lf 1035945575395639430) (lf 2007221) (lf 100067101294636)) (node (node (lf 97318390292645) (lf 7453250294686092181516) (lf 97318390292645) (lf 97318390292645)) (lf 963886882651390098) (lf 3260711) (lf 8633941017687197483062))) (node (node (node (lf 1207006484530044938) (lf 15436071014) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 93696104730989123407855654) (lf 7674755344256643710998) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15101321437) (lf 810742500255236140)) (node (node (lf 50031738740763) (lf 1130504671606538262) (lf 50031738740763) (lf 50031738740763)) (lf 864796144030826654) (lf 15906726093) (lf 126453166358630)) (node (node (lf 99517413499043) (lf 1130511271360757822) (lf 99517413499043) (lf 99517413499043)) (lf 44535388921925) (lf 2056379) (lf 1026915281496997932)) (node (node (lf 7449485359) (lf 1071939182068416532) (lf 7449485359) (lf 7449485359)) (lf 48934106488855) (lf 3522871) (lf 1035927977370370102))) (node (node (node (lf 1433739) (lf 1053968763756265562) (lf 1433739) (lf 1433739)) (node (lf 135801968320663) (lf 6494001601647080685604) (lf 135801968320663) (lf 135801968320663)) (lf 15504007331) (lf 98965375549492)) (node (node (lf 10537361549) (lf 1130514567479771162) (lf 10537361549) (lf 10537361549)) (lf 15235326147) (lf 110621361574202983892762670) (lf 8486313007608072929308)) (node (node (lf 1035923583015338118) (lf 1130534361910591562) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8707854107422429315212) (lf 925793) (lf 116560312827956)) (node (node (lf 16040583343) (lf 972874282441244692) (lf 16040583343) (lf 16040583343)) (lf 9076798002144061472918) (lf 3342663) (lf 102262098313274)))) (node (node (node (node (lf 1597575) (lf 13690945612) (lf 1597575) (lf 1597575)) (node (lf 12550840499) (lf 6494001593950499291158) (lf 12550840499) (lf 12550840499)) (lf 15101305045) (lf 3514795)) (node (node (lf 12013756563) (lf 134699569807372) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261812) (lf 7231952430489609371686) (lf 136352328261812) (lf 136352328261812)) (lf 15504007335) (lf 1035930178205564986)) (node (node (lf 12953313437) (lf 1130514568285077542) (lf 12953313437) (lf 12953313437)) (lf 1026937276495052932) (lf 2023635) (lf 8265105201110486532124)) (node (node (lf 129205167022243) (lf 1071933684510261260) (lf 129205167022243) (lf 129205167022243)) (lf 123159329734800) (lf 3326223) (lf 9150639001836842729524))) (node (node (node (lf 106507) (lf 15033172058) (lf 106507) (lf 106507)) (node (lf 101716973740197) (lf 7969786155846221561878) (lf 101716973740197) (lf 101716973740197)) (lf 69825364451407) (lf 3359091)) (node (node (lf 3825393685) (lf 138000118136852) (lf 3825393685) (lf 3825393685)) (node (lf 96111964126363120197550110) (lf 8191246178216592326704) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1925227) (lf 117657073336406)) (node (node (lf 12013838499) (lf 1130507971886301232) (lf 12013838499) (lf 12013838499)) (lf 58829979607107) (lf 7986667575) (lf 837764097147093036)) (node (node (lf 130304007577765) (lf 8191183108030599725068) (lf 130304007577765) (lf 130304007577765)) (lf 1531270608053633044) (lf 3309867) (lf 123157516910646))) (node (node (node (lf 112711552966797) (lf 1032304) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 8781650060673777647638) (lf 101717107957911) (lf 101717107957911)) (lf 15101305049) (lf 1053936880133685292)) (node (node (lf 85232590957989897410068490) (lf 1130517865746268182) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 106115691389105) (lf 15906480301) (lf 128652189614186)) (node (node (lf 125905692565637) (lf 1130522266477199422) (lf 125905692565637) (lf 125905692565637)) (lf 114912724082885) (lf 137455329968348) (lf 94566456623148)) (node (node (lf 4228243495) (lf 792723697592205332) (lf 4228243495) (lf 4228243495)) (lf 119311441748119) (lf 3244351) (lf 864793389076840506))) (node (node (node (lf 783713206245867654) (lf 128651317035098) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 9076626847213796245654) (lf 7969741127546529169444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1603336999258325028) (lf 100064886997046)) (node (node (lf 2080595991) (lf 1130534358689366042) (lf 2080595991) (lf 2080595991)) (lf 14161633475) (lf 16040935598) (lf 810733703289798684)) (node (node (lf 3288653861) (lf 1130534362850115672) (lf 3288653861) (lf 3288653861)) (lf 6376005711) (lf 3195139) (lf 12080627764)) (node (node (lf 7583703087) (lf 972881979022753812) (lf 7583703087) (lf 7583703087)) (lf 6510288983) (lf 3178833) (lf 1035930176393625658))))) (node (node (node (node (node (lf 548875) (lf 102263038017594) (lf 548875) (lf 548875)) (node (lf 106114751783085) (lf 972888576092618772) (lf 106114751783085) (lf 106114751783085)) (lf 123709622509781) (lf 3375445)) (node (node (lf 1712273) (lf 1053965466563592288) (lf 1712273) (lf 1712273)) (node (lf 3825655861) (lf 7969786163542802956324) (lf 3825655861) (lf 3825655861)) (lf 15906676901) (lf 1116992772475125814)) (node (node (lf 6375858207) (lf 1130507971080994852) (lf 6375858207) (lf 6375858207)) (lf 1459221259950268482) (lf 62129856716849) (lf 112160655638556)) (node (node (lf 401445) (lf 747674506507747340) (lf 401445) (lf 401445)) (lf 6375989319) (lf 3178765) (lf 9150539922645040398388))) (node (node (node (lf 1597587) (lf 123159530176596) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 7674593214670058078230) (lf 12282388627) (lf 12282388627)) (lf 14832738461) (lf 3539301)) (node (node (lf 5704687637) (lf 1130496974353940492) (lf 5704687637) (lf 5704687637)) (node (lf 105015911211163) (lf 8191183122324250886182) (lf 105015911211163) (lf 105015911211163)) (lf 16577781927) (lf 102263642112058)) (node (node (lf 105563720745104) (lf 1130500274902138922) (lf 105563720745104) (lf 105563720745104)) (lf 1468229558850871362) (lf 1859795) (lf 1053928083168247836)) (node (node (lf 8633913991695749628042) (lf 7231799293808627335180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 5704933395) (lf 3522841) (lf 7896044233139708969014))) (node (node (node (lf 1269899) (lf 15033303136) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 8191183113528157863958) (lf 1499191) (lf 1499191)) (lf 15034212566) (lf 3187075)) (node (node (lf 729109) (lf 138003608223764) (lf 729109) (lf 729109)) (node (lf 106115691405487) (lf 7674755362948341383224) (lf 106115691405487) (lf 106115691405487)) (lf 131407411765419) (lf 9329164378)) (node (node (lf 12013887651) (lf 1130525564072607792) (lf 12013887651) (lf 12013887651)) (lf 129206375243971) (lf 16577781943) (lf 128654404042796)) (node (node (lf 1062946280693907596) (lf 792716001010696212) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1098999269854716114) (lf 3424565) (lf 918834387998048310))) (node (node (node (lf 647199) (lf 1035944470984310868) (lf 647199) (lf 647199)) (node (lf 135802102669463) (lf 6789149501329412243482) (lf 135802102669463) (lf 135802102669463)) (lf 7181492323) (lf 12080734260)) (node (node (lf 837756402579759242) (lf 1130494776270176282) (lf 837756402579759242) (lf 837756402579759242)) (lf 1597507) (lf 69826572574823) (lf 6715389547731715719196)) (node (node (lf 1026919682161262724) (lf 1130514570432561222) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 130306155323533) (lf 1040505) (lf 819754095744565300)) (node (node (lf 12819243183) (lf 828753594659684372) (lf 12819243183) (lf 12819243183)) (lf 135804250415255) (lf 3178821) (lf 12483166266)))) (node (node (node (node (lf 1161964990027153418) (lf 9150639008433912496192) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 97318457409680) (lf 1071978764487606292) (lf 97318457409680) (lf 97318457409680)) (lf 123159866687700) (lf 3539285)) (node (node (lf 1812111379) (lf 1053967664647323748) (lf 1812111379) (lf 1812111379)) (node (lf 532537) (lf 8191327236412815376420) (lf 532537) (lf 532537)) (lf 1892455) (lf 918836587893719098)) (node (node (lf 1826975) (lf 1130534359360454692) (lf 1826975) (lf 1826975)) (lf 125908377247941) (lf 1666396739890462770) (lf 10470015004)) (node (node (lf 1400875) (lf 855760899175251980) (lf 1400875) (lf 1400875)) (lf 62128917192781) (lf 3293453) (lf 98963563429940))) (node (node (node (lf 13221601413) (lf 136353669906516) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 6494019608349008805910) (lf 1482805) (lf 1482805)) (lf 53332690034767) (lf 3457387)) (node (node (lf 10256777044239291965458) (lf 1130512367516958732) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1126004372998013082) (lf 8191210143922015158310) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 135805189808295) (lf 1106032)) (node (node (lf 123158188490896) (lf 1130512369530224682) (lf 123158188490896) (lf 123158188490896)) (lf 117661100425350) (lf 2040053) (lf 98967589650476)) (node (node (lf 24741897609229) (lf 6051225687487578062860) (lf 24741897609229) (lf 24741897609229)) (lf 14295916691) (lf 3440925) (lf 105565330604086))) (node (node (node (lf 42334217805837) (lf 15301853284) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307680295) (lf 8781505945485701529622) (lf 34638307680295) (lf 34638307680295)) (lf 14967029918) (lf 837755301926486044)) (node (node (lf 32437673631771) (lf 1130494776001740822) (lf 32437673631771) (lf 32437673631771)) (lf 864796144299327662) (lf 9224435015574619766954) (lf 1117019160754192486)) (node (node (lf 6778363941) (lf 1130517868027969592) (lf 6778363941) (lf 6778363941)) (lf 1053954476615417994) (lf 16711884985) (lf 94565516918828)) (node (node (lf 3288719403) (lf 936831191234035732) (lf 3288719403) (lf 3288719403)) (lf 1761367) (lf 3359031) (lf 100064014581814))) (node (node (node (lf 1302673) (lf 117656200626262) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 8191147086930162090010) (lf 105015642742935) (lf 105015642742935)) (lf 15369789603) (lf 1008905281906409524)) (node (node (lf 15944730714125) (lf 1130507970409906202) (lf 15944730714125) (lf 15944730714125)) (lf 13356277955) (lf 110620845065368920025317422) (lf 8633850931400998748188)) (node (node (lf 10847144912193109418018) (lf 1130517869235929162) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 8117504253868195217548) (lf 991345) (lf 8633941016587685855284)) (node (node (lf 16040452267) (lf 972868784883023892) (lf 16040452267) (lf 16040452267)) (lf 8191327264458147414166) (lf 3211591) (lf 963872583295090746)))) (node (node (node (node (lf 1597573) (lf 1116998269160849472) (lf 1597573) (lf 1597573)) (node (lf 3959857203) (lf 6125057705276382412822) (lf 3959857203) (lf 3959857203)) (lf 136354476007636) (lf 3440987)) (node (node (lf 10403111059) (lf 128651317084266) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184565) (lf 7305703377987562766374) (lf 136902151184565) (lf 136902151184565)) (lf 13208400238163494748198) (lf 102263910252602)) (node (node (lf 12819095703) (lf 1130504672680280102) (lf 12819095703) (lf 12819095703)) (lf 1026937276964839618) (lf 2007219) (lf 954848890426392604)) (node (node (lf 90068884532267570048622602) (lf 936825693675880460) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 15034097868) (lf 3244303) (lf 1035926877858742324))) (node (node (node (lf 1368199) (lf 14362214486) (lf 1368199) (lf 1368199)) (node (lf 11363446580124630417428) (lf 7231916392896497319958) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 69825498701855) (lf 3309935)) (node (node (lf 963870386419851398) (lf 137999044263956) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 69823350956091) (lf 8191183124523274141738) (lf 69823350956091) (lf 69823350956091)) (lf 1884388) (lf 116557561593940)) (node (node (lf 2886000675) (lf 1130525563669954602) (lf 2886000675) (lf 2886000675)) (lf 1663051) (lf 8523800679) (lf 8412535047308448284716)) (node (node (lf 97318390292621) (lf 7231952416195958210572) (lf 97318390292621) (lf 97318390292621)) (lf 48933972254741) (lf 3309863) (lf 864791192469504054))) (node (node (node (lf 9887797121271134789642) (lf 15704391786) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 93696104730989123407855638) (lf 7969903249436533407766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123710025179345) (lf 954857688331354156)) (node (node (lf 85231410240267290920763402) (lf 1130507970141470742) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 860289795624386718) (lf 15906726061) (lf 128652189499498)) (node (node (lf 125906229436579) (lf 1130512370872401982) (lf 125906229436579) (lf 125906229436579)) (lf 44535388921869) (lf 2056429) (lf 1053936878321745964)) (node (node (lf 3154468903) (lf 747682203089190932) (lf 3154468903) (lf 3154468903)) (lf 52232641372183) (lf 3359035) (lf 1035927978309894198))) (node (node (node (lf 1302663) (lf 126451354222682) (lf 1302663) (lf 1302663)) (node (lf 7010591510958326464662) (lf 6789149506826970382372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876069) (lf 1116991672963498036)) (node (node (lf 14832345229) (lf 1130517866014703642) (lf 14832345229) (lf 14832345229)) (lf 13624729795) (lf 16040935654) (lf 8633886960198017777692)) (node (node (lf 1035927981061849222) (lf 1130522267685158992) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8707854109071898083468) (lf 925761) (lf 125356405981236)) (node (node (lf 8781505959783715651750) (lf 936849882931986452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076798001593970114710) (lf 3162443) (lf 102263037837370)))) (node (node (node (node (lf 1204363) (lf 123158993305676) (lf 1204363) (lf 1204363)) (node (lf 12148170915) (lf 6789149499130388987926) (lf 12148170915) (lf 12148170915)) (lf 15101305037) (lf 3375461)) (node (node (lf 14161240211) (lf 137998104690700) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 7305739406784581795878) (lf 1531963) (lf 1531963)) (lf 16577847527) (lf 1053944576446644282)) (node (node (lf 15100797085) (lf 1130517866820010022) (lf 15100797085) (lf 15100797085)) (lf 1026937276964839556) (lf 2023603) (lf 1008892084881145884)) (node (node (lf 6862972516324592599178) (lf 6051207673089068548108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 15034097808) (lf 3227927) (lf 1053941277307781172))) (node (node (node (lf 221195) (lf 15704342618) (lf 221195) (lf 221195)) (node (lf 1098979476296319140) (lf 8191147084731138834454) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 69825364418639) (lf 3391859)) (node (node (lf 5972877333) (lf 138000520839188) (lf 5972877333) (lf 5972877333)) (node (lf 96114251527134608856825886) (lf 8191327243009885143088) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 61030076604459) (lf 128652189450330)) (node (node (lf 15235063971) (lf 1130512369932877872) (lf 15235063971) (lf 15235063971)) (lf 99739700883462732043010058) (lf 16712130791) (lf 8633941012189639344172)) (node (node (lf 130304007577741) (lf 693636807732150292) (lf 130304007577741) (lf 130304007577741)) (lf 121510599237843) (lf 3457325) (lf 126456051843126))) (node (node (node (lf 6346382602072256233604) (lf 16644030584) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 6272631660065350516762) (lf 105015777091751) (lf 105015777091751)) (lf 15101305041) (lf 94567329038380)) (node (node (lf 87421711769747) (lf 1130522263792844822) (lf 87421711769747) (lf 87421711769747)) (lf 12953575609) (lf 1067481769849749676) (lf 136348770959472)) (node (node (lf 125906229436549) (lf 1130525565012131902) (lf 125906229436549) (lf 125906229436549)) (lf 114912724082829) (lf 8523735135) (lf 100067638165556)) (node (node (lf 7449468967) (lf 855774093314916372) (lf 7449468967) (lf 7449468967)) (lf 122610110881991) (lf 3277119) (lf 8633941019886220738618))) (node (node (node (lf 1187981) (lf 8456634458) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 7010528450110397169700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 195719848296484) (lf 1008906381418037302)) (node (node (lf 4228112411) (lf 1130494776941264932) (lf 4228112411) (lf 4228112411)) (lf 8338874188302428700867) (lf 16040902830) (lf 7084369465202851627036)) (node (node (lf 319525) (lf 1130534363252768862) (lf 319525) (lf 319525)) (lf 7449747535) (lf 3252619) (lf 8412670159695316156468)) (node (node (lf 7583703085) (lf 909834881834975252) (lf 7583703085) (lf 7583703085)) (lf 8120901719) (lf 3211601) (lf 1035930177333149754))))) (node (node (node (node (node (lf 286739) (lf 12885819456) (lf 286739) (lf 286739)) (node (lf 106114751766673) (lf 972891874627551252) (lf 106114751766673) (lf 106114751766673)) (lf 136903762043093) (lf 3424597)) (node (node (lf 14027202705) (lf 1117015860944175200) (lf 14027202705) (lf 14027202705)) (node (lf 466999) (lf 8191237164420267802660) (lf 466999) (lf 466999)) (lf 15369543845) (lf 100064014286859)) (node (node (lf 1302683) (lf 1130512369127571492) (lf 1302683) (lf 1302683)) (lf 117111747289283) (lf 811091) (lf 123155772080156)) (node (node (lf 466981) (lf 765688905285664780) (lf 466981) (lf 466981)) (lf 7449731143) (lf 3195149) (lf 954862085505450036))) (node (node (node (lf 1597603) (lf 126458065109076) (lf 1597603) (lf 1597603)) (node (lf 12550824099) (lf 7969741119849947774998) (lf 12550824099) (lf 12550824099)) (lf 1008927826794610844) (lf 3359079)) (node (node (lf 46732801187861) (lf 1130500272888872972) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 8781478932684030279718) (lf 102816351084699) (lf 102816351084699)) (lf 15503777959) (lf 102263910547514)) (node (node (lf 123155906789520) (lf 1130504672948715562) (lf 123155906789520) (lf 123155906789520)) (lf 1468229559387799623) (lf 1859763) (lf 85770363600924)) (node (node (lf 1417261) (lf 7453160222693544607756) (lf 1417261) (lf 1417261)) (lf 6107619411) (lf 3195163) (lf 837769592289312822))) (node (node (node (lf 1400971) (lf 136354475212896) (lf 1400971) (lf 1400971)) (node (lf 34638441930791) (lf 8781478923887937257494) (lf 34638441930791) (lf 34638441930791)) (lf 123160269340830) (lf 3219847)) (node (node (lf 729145) (lf 138004682096660) (lf 729145) (lf 729145)) (node (lf 106115691405471) (lf 7969930296323065118788) (lf 106115691405471) (lf 106115691405471)) (lf 129207851638955) (lf 1117015862219309152)) (node (node (lf 15235113123) (lf 1130534360165761072) (lf 15235113123) (lf 15235113123)) (lf 128656552321218) (lf 16577650871) (lf 11543642156)) (node (node (lf 1062944631225090188) (lf 828744798566531092) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1098997070630109380) (lf 3473717) (lf 8634040096878999814198))) (node (node (node (lf 1216014783430770698) (lf 1053958869493825620) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 105015642841255) (lf 7305658335394219212826) (lf 105015642841255) (lf 105015642841255)) (lf 15504023779) (lf 918833289358835764)) (node (node (lf 837755303000948874) (lf 1130496975293464602) (lf 837755303000948874) (lf 837755303000948874)) (lf 4765294659) (lf 69826572574767) (lf 7822194192156302082076)) (node (node (lf 1026919682631049348) (lf 1130517868967493702) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 121509793800333) (lf 1040497) (lf 819754096684089396)) (node (node (lf 16040468655) (lf 882796790993436692) (lf 16040468655) (lf 16040468655)) (lf 122609976631495) (lf 3195205) (lf 12483280954)))) (node (node (node (node (lf 1138821) (lf 1053947874377547840) (lf 1138821) (lf 1138821)) (node (lf 105564995960976) (lf 6125012669280108625942) (lf 105564995960976) (lf 105564995960976)) (lf 1117015867454570708) (lf 3359063)) (node (node (lf 1812127763) (lf 1053968764158951526) (lf 1812127763) (lf 1812127763)) (node (lf 106115288719541) (lf 6789167522324991524902) (lf 106115288719541) (lf 106115288719541)) (lf 61029808136231) (lf 954865384912748602)) (node (node (lf 10671579287) (lf 1130496976098770982) (lf 10671579287) (lf 10671579287)) (lf 117111747289221) (lf 2056437) (lf 8412670146501176623132)) (node (node (lf 58827831877675) (lf 882782497342128140) (lf 58827831877675) (lf 58827831877675)) (lf 1513262256791076940) (lf 3326221) (lf 1008905280094470196))) (node (node (node (lf 13221798021) (lf 14228111444) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 6789167513528898502678) (lf 31339638464533) (lf 31339638464533)) (lf 69825498701915) (lf 3162479)) (node (node (lf 819742003734659206) (lf 1130525561656688652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1126002723126591642) (lf 8781505954281794551846) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 9076870067985174806694) (lf 1106046)) (node (node (lf 1335331) (lf 1130514568553513002) (lf 1335331) (lf 1335331)) (lf 126457193447558) (lf 2007269) (lf 7822230229749414133804)) (node (node (lf 26941055082509) (lf 8191093036038052151308) (lf 26941055082509) (lf 26941055082509)) (lf 14430134467) (lf 3490077) (lf 864791190053584950))) (node (node (node (lf 1206988891270258698) (lf 128658296356966) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 34638307581975) (lf 7453367393773962166294) (lf 34638307581975) (lf 34638307581975)) (lf 1843297) (lf 10470121500)) (node (node (lf 50029725442067) (lf 1130496975025029142) (lf 50029725442067) (lf 50029725442067)) (lf 864796144299327646) (lf 9224444022773874507946) (lf 126452897923174)) (node (node (lf 6778429477) (lf 1130525564609478712) (lf 6778429477) (lf 6778429477)) (lf 128656485138570) (lf 1121531563521802424) (lf 8412724198492798189612)) (node (node (lf 3288719399) (lf 972859988789870612) (lf 3288719399) (lf 3288719399)) (lf 52232775721031) (lf 3408183) (lf 8634085132875273601078))) (node (node (node (lf 1433745) (lf 1035945569556414550) (lf 1433745) (lf 1433745)) (node (lf 135802505322663) (lf 8191183115727181119514) (lf 135802505322663) (lf 135802505322663)) (lf 15772475619) (lf 1026919680415924276)) (node (node (lf 156132597514260) (lf 1130511268944838682) (lf 156132597514260) (lf 156132597514260)) (lf 13624713411) (lf 110621361578709332567638062) (lf 6715425576528734748700)) (node (node (lf 127005338427555) (lf 1130522267282505802) (lf 127005338427555) (lf 127005338427555)) (lf 8707800064226900869260) (lf 991329) (lf 864790092018352180)) (node (node (lf 12819226791) (lf 792726996127137812) (lf 12819226791) (lf 12819226791)) (lf 9076798002144061571222) (lf 3227975) (lf 1035930175722438714)))) (node (node (node (node (lf 1204359) (lf 116561923440716) (lf 1204359) (lf 1204359)) (node (lf 3959873587) (lf 6272631657866327261206) (lf 3959873587) (lf 3959873587)) (lf 52232909840411) (lf 3277151)) (node (node (lf 12013723795) (lf 1117021358905032810) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 7969786164642314584102) (lf 105565532897460) (lf 105565532897460)) (lf 16040911075) (lf 1008908580441292858)) (node (node (lf 14966579351) (lf 1130507971215212582) (lf 14966579351) (lf 14966579351)) (lf 954875284410613892) (lf 2056439) (lf 9150539909450900865052)) (node (node (lf 90068884532267569981440010) (lf 972854491231715340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 123159329734800) (lf 3260687) (lf 1035926878798266420))) (node (node (node (lf 1630343) (lf 136353804124246) (lf 1630343) (lf 1630343)) (node (lf 1387137825643986964) (lf 7305703369191469744150) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 52232909938767) (lf 3342703)) (node (node (lf 7896026205551422750854) (lf 137999715434516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956087) (lf 7010591507102250238000) (lf 69823350956087) (lf 69823350956087)) (lf 2031846) (lf 117657073041494)) (node (node (lf 11208532131) (lf 1130534359763107882) (lf 11208532131) (lf 11208532131)) (lf 50032947060803) (lf 8523800631) (lf 102266124582956)) (node (node (lf 130303739125901) (lf 7453313345080875483148) (lf 130303739125901) (lf 130303739125901)) (lf 1531272257522516036) (lf 3457321) (lf 112162400469046))) (node (node (node (lf 112711552868493) (lf 15704506474) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104703966975552176150) (lf 7969930271034297679894) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15101321433) (lf 94567328858156)) (node (node (lf 85232590831888008332066826) (lf 1130512368188047382) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1581121) (lf 15906676941) (lf 1117021359777448042)) (node (node (lf 99517413499013) (lf 1130514569895690302) (lf 99517413499013) (lf 99517413499013)) (lf 42336231399437) (lf 2056413) (lf 9150638997438796218412)) (node (node (lf 4228243499) (lf 747687700647411732) (lf 4228243499) (lf 4228243499)) (lf 103367511432038939215151126) (lf 3440955) (lf 9150639002936354357302))) (node (node (node (lf 1433735) (lf 126452293746778) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925158) (lf 7010510435711887654948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 195719848542276) (lf 837769595577647158)) (node (node (lf 120956816408716) (lf 1130522264061280282) (lf 120956816408716) (lf 120956816408716)) (lf 14161600707) (lf 131407344877742) (lf 810733702350274588)) (node (node (lf 1035927981531652230) (lf 1130525566220091472) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5436465227) (lf 794689) (lf 126455917625396)) (node (node (lf 1450033) (lf 972878680487821332) (lf 1450033) (lf 1450033)) (lf 1777753) (lf 3195211) (lf 8634085135074296856634)))) (node (node (node (node (lf 1335435) (lf 13691125836) (lf 1335435) (lf 1335435)) (node (lf 12148170899) (lf 7010510428015306260502) (lf 12148170899) (lf 12148170899)) (lf 15101304989) (lf 3424613)) (node (node (lf 945853788618670227) (lf 1130485979237498892) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 34638576050203) (lf 7453313359374526644262) (lf 34638576050203) (lf 34638576050203)) (lf 16040911047) (lf 1053944576715079738)) (node (node (lf 15101075615) (lf 1130522264866586662) (lf 15101075615) (lf 15101075615)) (lf 1630279) (lf 2056419) (lf 85770363420700)) (node (node (lf 8633859947400709554314) (lf 6124994649384040972300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1728595) (lf 3277079) (lf 1116991671688364084))) (node (node (node (lf 352267) (lf 917594) (lf 352267) (lf 352267)) (node (lf 134152768102578) (lf 8781442895090918227990) (lf 134152768102578) (lf 134152768102578)) (lf 105785658228184424664121374) (lf 3539315)) (node (node (lf 466967) (lf 138001057775636) (lf 466967) (lf 466967)) (node (lf 96114251527134608588390430) (lf 8191210153817619808312) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 58830516477995) (lf 9329049690)) (node (node (lf 11476983971) (lf 1130514568956166192) (lf 11476983971) (lf 11476983971)) (lf 99740291179273090748661770) (lf 16712130775) (lf 116559775957036)) (node (node (lf 130303739076749) (lf 738672804676943892) (lf 130303739076749) (lf 130303739076749)) (lf 119311307530437) (lf 3309873) (lf 12214730806))) (node (node (node (lf 7526974222789667537028) (lf 1008922872280514644) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091735) (lf 6493992588950267789338) (lf 105015777091735) (lf 105015777091735)) (lf 15101272273) (lf 1116987274916986924)) (node (node (lf 102814874558611) (lf 1130525562327777302) (lf 102814874558611) (lf 102814874558611)) (lf 12953575601) (lf 1957999) (lf 9329164400)) (node (node (lf 810742502000967812) (lf 1130534361105285182) (lf 810742502000967812) (lf 810742502000967812)) (lf 112713566560397) (lf 8523735103) (lf 7822239241346715402292)) (node (node (lf 7449600047) (lf 891802890870751252) (lf 7449600047) (lf 7449600047)) (lf 122610110881943) (lf 3309887) (lf 112162668904506))) (node (node (node (lf 11879456909) (lf 1035951067114553440) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 6789194542823244169252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15369789637) (lf 1053942377423388726)) (node (node (lf 6375596059) (lf 1130496975964553252) (lf 6375596059) (lf 6375596059)) (lf 1613893) (lf 131407344877742) (lf 7822239228152575868956)) (node (node (lf 3825606695) (lf 675616911396077580) (lf 3825606695) (lf 3825606695)) (lf 5302214727) (lf 3318163) (lf 8486457135990288580660)) (node (node (lf 62126769446957) (lf 936856480001851412) (lf 62126769446957) (lf 62126769446957)) (lf 6510288981) (lf 3244369) (lf 1053944574903140410))))))
set_option maxRecDepth 524288 in
private def p21154 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x159c3cc480f8aa2203c433cb97112d203e10b82870aa22e9c407850f0a46154c15085d50c961704433894911d6044416a823f03de07943ce8915127205ec11848678aae143c2a88521052a1e7411980a510ce15341e24ba78aa60b5c5d1c2cd11832e8c05c88c08f8f15443e587d90a2e1484214842f08721f3c3e3840907dd2e962cc8066974723b43a688d491a7234c3a688ea973708541194b9985ae15442a98b9b17322b923eec5510aa61f725d0c8fb11d215442a98ae50ac623e456b88f50a0a1ffa5cfc40507891f765cd87dc973b23ec2b188f8973715445cd82b30572203a5cdc5510fb20ad43d94b99856e1ea25cbc56d11292e5610a82309727255c1c1895e972301142a885530346068401180790ba51d8e11f8762971f203c2b888968e9b043c3a64b8d83e613ea5c5c8e7097a23ca0bfc8e502fe23aa5c4c55109ef128427b465b926a24b432d8b4d82062d325c0c38507022e025c3c43911bd2e0e2a9811504be0b525bec1f316f3154427d4b358aa213da57fc21515fd15fe2bf8b3511492cce2a8892f15e224b258fc55106960d741a88050963b04d4247816c91ff19042d848bb919e1d5605c88ba8aff06bc0d588fe80732c7405d803912c61544466857f01f203ec08188e512422ccc02285d316822b5c0f580251636228c48e890f069e06ac282891b097a1d5201cc5530aa200e401e803f11ca243c0888b1e8aff02ec4668b7912c62dfc0e985530aa2019c2cc857f0c6a2e0c487810b16660b7403782cd048a2d5c1e68b7d089a2464095892115e20f4448d891f097a117c48e850509de10e443c4b85897a246a5c1c5530aa2011c0f581a50272061447e4b8192362bc448c4b7f86fa0e2448e8ad712412d5e0338b5701592de6044808f16f12df61e683d5089a248257fc23115fe0a825bdc64b0ba92de659888e486bb15440248af1069622b41ae8966929b23ac4a6894e966b06a4450494d929a2cd25bbc5530a46145c0858b3304f60b525bac91b091e25925b9c6470b0d2dc62a888e511e6123c57888f096df0f8c2304b6d8aca2002593c967115225da30ec4790a1a2c9c30e455d8aba21ea5b5c08116d300ac02e4b678c8e16e25b2c4e310ed2d8e2c886450b091fe62a985510ffa138c3fc4b6187060e1c4b245818be6019c2c0859a8afb15f45afc59500cd2d6e1738b4f80ce0c942ca8b478c8217ba592c0430aa22c9258fc5d303d6008c0d24b198aa6091412582cd05ba24e24a6c121089122a61f4844c913f15441c183870eb724fc578893c8ea312f4175841706851d360228b188b7f2bc44b440bb8b7e2c6c58f81ef0aa62d6c05d892702160b541368b47119d196e044808f1662239a05dcb4f12c616fc5ad8b1b03de154c08582d105aa09b432d88a90176227a101c20300cd02ee05d889c8cb700d40c481ab0cb601ec0428123129a1124282894f0eb61d3421787508cb71544024865b097a252a5a7cb5b03de154c08582d504da2d3a5aec04900f52d6e0f78b328b7f042c2df4b598c8216725abc59d0c8216522dfc1ef00fa010c01a807a84071664101857f0b7d2d5625e88d896a700f401f88e696a323a407d88d0969f234449c80bb11792d361ea80ac969707bc01a825d02e116ae31985aa969306140c38938968f02ec45d4b45821601ea5a1c48d06512d060798b34967f2cdc58d4b3d8c8e169a58dc5550aa615440e281c9008e07ac56fc1390349258e58d89510186231a1afc3510aa22bc41af835d12d6258c4bc837905ce15e44be8449089a113c1e68ade967719142f5457986f203fc03385910b2a15e42be85fb0bde0e3c21583229673169c3238592966f042c2a981e505be0b4259ac553008a0392599c55302160b741684b318222174a58dc5531636097c2d9cb2f11c1167e2cf86330b652cbe05c88c6965b042c1684b2b8aa62c6a594c5230a1e08fa593c64b0c752c7e2a98551008e2c7a592c35d06952c8e024834e964315fc2da4b198aa62c6258fc1eb0341059e56b897c82c305840098166963b154c12f8b1b85ba0b3258cc09501d12c5e2a8838507022c564b58af112e52c4e586890c962301bc16a4b0f806a07bc586c13702e1174e2a982cf808a03a2166c2cf00f20b322c1c5830ba52bfe57f85d4961714c4203854e961305040a1852a960f034407745c38c92170a582c533043208fa581c5410a5a0a4c2a74b018a5a0ea420383c48b9b192c2e64aff8c961702303c3a30771095605582548b5b16b432186068c27192c309460f8c0a192c3074afd814208ca57dc2330b8b16b432185c495f30044012831695ef0aac1578047027207ac0cf4af587d20f9c04f4af385ea0d22578c04905ea0d3a157c553055d0cbe01b832f09471264251852a95df086c11e413b827604f42954aed806e0cba196c03706592bae0248551069d282620e83709403146429283ee93a328244e883d314012ba60868446825b10741ba4129825a01b40944ae789b6156a572c5510aa6200a571c4b9096a14f42a74ae181060b841074adf86460e3c56ec5eb07e719142fd434980920d221f6c3f30a360fb222ec45d0ab52b6e086812708a6156a56cc03705da0cba56bc10d08b21122289c3af076214a4289823d15ab05740aa802895a710942ad4ad1827e0672567c41d0ab52b361d583ad00512b2e09f81e902f1) (ReplayFast.packedGroup 6 0xacc20b891b15e20d3c48c83f5004e0f540d2890f053e1e9415b87ec8567154c3fb82b3056e1fd23edc0790aa22c4c58647af8aa61ebc40582b90fb52c4e086892100f202a45bb89170a46145c13f810711ca15442a985210ac62c4c487829f0f561fd420b891b01562bc41fa87ec96270434490807901522ddc48b85630a46145c13f810711ca01c42a88553034a009c09c834f11fa246c20b880b0f9a092448a82e1030a2442586c4fb12452bfe1e6844f08892b9624684fe921b24dc36c890c8373041c03c818102fa06e44744adf83ae073449d494d80f215441bf838312d225f449cc4ab09fd240625e897091bb15445c048bf83be24da45bc9290492249a45ac07900ea01c42a8895715e20d3c4aa802705ca0f545a18178912f01e403a8b0c911f091403c8075162522362468172901f0b5c107480d80f22e22400c389162d1fde2a987cd056a1e9a3f5c5970fd318cc2ee47dd80da01e41074209834e08223ecc55107020e1446c8af111ad16ee30c85ba8faf15442a98901124a011c56f45db8aa204d42ed82bb057e0a7c2b1879d11f5176e2a885db0bbe190430c85b10b3205b4033848d07122c5c0f384fe8f9f1f3c47d46d982721b623e7c29f126d1f1e46880b9117917a632085e88f67078448745f38bc217ca3d4c2db041d06d602185510aa606d40d0479d83ce13ea3c0cb6300cd1db62c980668eb30a7c0338b3901a91d5e492829f12751cf602387688db315442a980470366068a2dbc1371695143e05c88be83170e9c215841881cb00d439c40bd8316039405e874d008a148c28b8555020e2d0459f827904fe1da40e2822d81060b8414d418b817a1d3439e8757031602f4072850f0a461544116875902be16dc11f86d905221e023acc74d0a46145c0118137166209fa2dbc565031508b602285530022041c074418b81ca143c291855103161e7411f86d905222e3a0c5c0bd020e174c0118b410aa2154c401873d0e9a011407285230a2e08b43b687590f66062c44b82788317085429185170aaa0a0457f82310562171c13f863902d21da42db81c503ee062a3b6c1070ba60044011874d034e057c3abc8cb017222da39ec0bd008a143c291855102921cf408385d31682008c12087b30f3a052c3ac473d8aca052405e874d008a039428785230aa2041c2e98b41004609043d4876d02961ecc3ac87570ad60a4c39e47b38aaa15442a981c9038e1e6e0f081a48edb03942a8879d0f360a4c2b5876c8f53148c28b8279166e2d223c0c56b10191da62a885530f0102f605e88b48ec712840f88b348e07180c2f0858e8b1b16ec30c858c8537078c10741b991c601fc0dc8208845f010c03f81b916d102f638180bd11c61d8c072855701722324084826111ca06044748083024a03dc0dc8210817b039405e822f11d605f447282610172232205ec50f0a460524120876301ca15442a987690f3a1db438182b5053623b412f88c9017a153447b4781827e07a40d2476381ca1c0c05c88c904c20b84389c8e5030223a237ac7130f02028c37a4713814202943894703818623aa36cc50f0a460a3c11f467f91be158c47045d183c605c20bdc18b0b8e18e42db40e581ca17440bd82b90aa2215a072c5510d021f2c3ec817b17321f742a9867f116a041c07281210f9e10bc22488c48cff05ec2e885510fb219fc5cc87dd0172030c06288d305c21b6446488f711d204240c080af016a239401183df02ea12845ce46d98aa21a043e587d90aa61d3408380e502421f3c217844911bd19fe2a886d9057219fa34ec109015d17462e88763119205ec5cc87dd0aae143c2a885530a4222d43d988f9022e1a743fb844507be0f1447b83ff0fd11a762a985510d3a1c0c3f487a901691c0e2a8855302421c0a3d9c763116a15442a987f115ca05ec5cc87dd087210bc3f587f70f5204843f4870381461c0a3d4c5570a1e14845cf47638ba215442a9869f15ca05ec3a6876301ca01e408988df0ac61e6627d88e08ec717443a685510aa62b942ab850f0a421d8c1e28b6d0aa2154c3f88ae5080e102c3f58445170d1d8e2a985510fd21d342e888b302f62e643ee850f0a4602943b4823f052a20042008121082a237239cc1e3161917462a985510d3e2b940bd8b990fba174408380e5024215a43fb45d182f615442a987a9049e092434e8b990fba23ac47282e1174207c43cc417f830a238a0bdc5510aa617443d48763050e05ec4768949052e0b842a885530ed2155449d888d020e2d0448281c902961ce20bdc5510ba2154c3d48287059a1ecc08882d503de0794595817f111e24e40bd89028f670b7447547638a1e148c11f8b2b118117462a88ba70ba21ecc46082dd0aa2174428785230ec623042a88ba70ba21ecc40787d70516234c47580a902221f1c4a6480f8aa215943ec45d18aa62e8c2e8880f02fe0a1c4a4417f8aa62cdc08582d503de225c0bf88e8912f042c59b850f0a462cc45a0823f0046004458d815e911f0a1c48a488d808a15542a8855303ee041c0748b41004600440af81c5034a06040f48916901f0b744604039807224422e8c50f0a4609042e84799894205da2eac5230a1e09022e8c287101e14dc10b85510aca1e6415085d50bae192c32185c10ba208c4129814f02d622342b38892911b15442b3888f096222323ccc80f0aa2)) (q (ReplayFast.packedGroup 6 0x3e403c80750212042c08688f711d6019c2c985970c8e18cc2d385b90bee177430b88d70d0e154446b8af1057e202c480808f01b60a7c4ae88b78566255a405c8e1129a257a15fc929119e24d449b8563087e15dc15f880b05c222da46bc8d7125a25544a6c08f12730a7c06d490191aa236419d83428f4b158c480455d8b36019a03ac42d020e047439e8b5301f201e403a80710aa2042c08687f711ee1fac47580670b2e166431986190bba18d43d2855d15e224e414f87d912e2158c15e82c1048a15d40bb848d09e11f6614f85510aa61f624a4c8df082e236249cc97d082e21aa2aec73d0fd60a7c2a8896b12d2105c2b1896505820d3c122855c920723841c188d891db1cf4496868711d923de47b81d703b22554343895e91ef1cf4494892d0d0e2032476cb33070624da3dac80d0f6923ae03c855116f220044b4894d0fb521ae2a88b148fef15444aa895d15e2105c4ab47eb9666105c49a442d820e047439e8b5301f21e943f5842d11f6239c47581d900cd1d4627187f2885b1d443fb87a5063e047439e85170aa21484085810d085a24a44af88ed11aa0fd41ea8957097a105c43547b5925207644af47518fee1fac3d28107023a1cf45a980f9015204543da892912be076403385930c8e17dc476875112ad23b6083811d0e7a2d4c3f580f90fee1e944af892903b2019c03c807500e215443f6467f96a6154c47687f501b6023c33f48ed8f9e0a7c46789350ac60f5422148eb8fd61e9408e807900ea01c42a888970fdb1fb41a748cb834e0832446c3510695203e1a8838e8fef041c08e873d16a61fac07c87a5101a019c2cb86330c2e1fdc44b880f126e2234497480f8f4a1fdc44b8107023a1cf45a987eb01f2203403385930c8e16e414f880f0322069c465480f8f4a1fdc44b829f020e047439e8b530fd603e440680670b2e18cc2ee817f00da01e403a812f0e7a20340b88245101e0aea465c17f117f01b445ac0790419225e08e873d020e223e05e8b8b11f50d0e25e8342911b03e4084810d119e24d41ea8563082e110a406c1d7117d1fde3f587a5020e047439e8b5301f201e403a80710aa20d3c406893703be1fda406c7eb020e047439e8b5301f201e403a81d70fef019c3f6c5950c8217bc1728027111a0c923f5c7a5070e0e14086897c885b0434085895c82ff04740bf842d1276203405d442d823a1cf40bf8925020e23a414f80790aa2154c216893d15e224fc34389470fb312f42af88028d0f154449c433b83ae0a7c004800b01b60cec0cb442d820e05fc474811d0e7a249414f880d085a251a2aec02702e110b618f85170aa61484084810d11a20fd44a283d50ac61fb20bfc11d101a041c08e873d16a6154405d879902fe0434476895f1252257408488d5011e1574343417f8fb2047439e80bb0f321fdc0bf83830fd505fe086811d01761cf43cc87d90fee041c5a980f900ce165c31985dd02fe158c2168935053e0aec1228897030a242a0bfc107023a1cf45a980bb0f3203e403385970c66177408487d9057a05fc467829f119105fe083811d0e7a2d4c05d879901f2019c2cb86330bba1f6415f8245057a1d54083811d053e225c0bf47f7820e047439e8b5301f21f3c086897d162e019c2cb86330bba0aec0c2888e8fb3041c08e80bb0e7a1e6416c87d88fd715441c48387021a16fa3edcaf112e11f6639e8b530aa20434476895f1252257408488d5011e1a1c25e84170ad621ea343c0f90d0e019c2ca86410bde15444ab88b515e209144aa83d516ad1f465b0896b06fe25ca3dac95d022e23523d8c59100cd1ebe59289568f4b203408e479995be074449446fd893e24f2343c55107020e144ab8af112a919e633c81dd03be245a33cc92303b6257a2dfc5bf12e1176e2478324837312f43f8411d8212047403c80710aa2154c46681b9119e069409c817d119506e608e80790aa21e6408e88cd021a237c3ec8107119215440dc88d90abb105c159c4bd0ab906e60dc8107119200f4038855115e20d3c46b82e5091e0c942f686470af6003404688b2837301e403885510aa604bc09a81a5119d0476291851701520acc0dc87a5056209fc08e443b8fd6019a08ec24f03b6041c07c8183030205f408e842d11d623a447182e10db219e42ed88e6823b05f40c08183049e076c086811d0d0e253c1708944823b01e421d829f0fae1f1417087af0f6a034421786fd023a1ec23e2c9270db2240a21dc55308761e9a3d2c2b30f4a060c0c0894912760b843e247c9897a24a20dcc1b905ae0acc054807903022ddc3e2c06d00f2083c49d47ab8c9218f631e850c8f4b02a403c8b7683730b5c15980a90a46145c158827f03720434343c06d00f206041078944885b043447c41b99732093c3fb81db05ae02a408380790a2e15442a98521085210b40dc8563056a10e447d87a509fe127c1fa41b9820e15542a8868707a20f5421588f711e21f44578845f11e60ce43e281b914111a1e34384290152041c07c85570a2e15542a885210f920fd457888f307020ce43e2806716ae165400386410b6205b40dc848d15b20dca380c45f073910b63fb80f9007a023c21d82b501a21c0408e87d1085610b45ab443b811e00f407c85530f5610ec21c8b56856702a4083807900e2148c28b85510aa614844728b77021a09fc48b89210fb6) (q (ReplayFast.packedGroup 6 0x91416b80350aaa083c03f8739038e082a2bbc0750af2200403385970c6617742ca86410bde164432285fb006a1544578896b12f2047416082450aee12340bb457780ce165432085ef00921544192835f85ca0d3a16ccb4100ee01541af82d905a201242a8834f05ca072c578880101fe00f403385950c8217bc2bb81e516622d2c24787eb122115de5a082d10fee176c48b42d9809215441a782e503962bc440080ff007a0a7c03381cb0a2e147c25780ff0aa2154c2bb85970c6617742ca86410bde145c28f84af1002248c4b582d908720c8a1afc055168215f416881d90aa201dc5788049100203fc01e807500ce165432085b106be2cc43fe865b069e006c5b647fd900200f407f82d103b2019c2ca86410bde164432285fb0ffa123c2808b148ffb244448b87eb8072062448a435f9682200401e80ff00aa15f416881d900ce165432085b10bde164432285fb0aa201dc57880750af21fac3fe835e9143123c352435f807a03fc0ec806706be1a923fec55115e204742ce47eb8cb6259a1afc35f0b391a9659b891686bf166430c863503b2123c1af4579809215442bc465b83b201d42a9891d12b204d424782d5048a05b22cecb3712a915f65a085170aa201dc578851f095e015407f803d0aa60a7c2be85778ac615da2bfc2ef00fe0dd22bec92303ae145c2a88af10a3e12bc40080670b2216542cb86450c8218cc2fd85ef0bba1c9c2a88af112d60124400807505b204744bc8579810e140e504834e85b3154c3fe816b058104760248551087210bc191838f05ca0d441a640559682015408e873d16de24a208ec055023a0b640f581e10883245c0c0893a85b3047403b85510092154c47542d192c6257a08ec0550aa201dc5788b41100203fc01e8937121e24a40ee82d10afa0472168c055125207945a4411d8b3a01d42a982d5048a196c0c188cf1706249a02ac07700922d0440080ff007a15542a882d103960d2c1a78351004e005417282ef00aa1cf40f187eb125624942bc811d00ce012c2c881c50c8a16142f28053060a15fc23a816280ab01dc024855105a20d3c01381cb0aa60b640f081a3034e2d0428b855100ee2bc428f84af00920d3c177834b100203fc2a987270ac611041c58b250aee00f403385910c8a16142a8804906960d440688055163e228c453848f0a0511062ab85550aa2154c1ba805b0d4a1544220472792461c8e0c0894685b32d0416c893685a301dc0248b41100203fc01e855105a200d439e87eb101a1fb4033435f8a0213c2168cb41056219e428b855100ee2bc428f84af0092200407f803d0aa6019c2c886450b0a0b442b182d9034206940138139069a0d7c352c0d10aef200c3fe84e110090d7e1a881a700ce164432285850a2e147c257855100aa0d7c02d84418e4e1c94270872286bf228c0be88a085b3158c5a08801007a03fc158867900ce166430c86350b2219142c285170aa201dc578851f095e01242a987eb121e123c3fe84f101a2140408e888d00a10b46024803d00ea15442a98937034206940d38027069a0d441af8053116101de20b82d116d2105c352892f05a2072c5a08973100203fc01e829f0ac601dc0f1893f00ce165c31985dd05b20af203bcb41082e25cc352892f05a2072c03b880101fe00f403a8067082e246c2b1829f01fe165c31985dd0c2e0b0415e8245049e25242bb844110db0f3405a46a585a2105c5c0450380ce166430c86350a0613c2168c94b1682105c4b9880101fe00f403a886d125e0764352895700ce165c31985dd16de0b42352c92f0aa60a7c2b186a70d4a2db6042807a90db105c436494b9682105c40080ff007a01d45b681cb00ce165c31985dd170224bc4a58b6992ae07bc0f28b1a929701bc03b841712da25cc2a9829f0ac62da40f1894a96d3105c4b98563053e147c28b855316d212bc5ba87fc970301cc3b481e116352db620b8b4112e6200407f803d00ea21b449781d900ce165c31985dd05a200d45b6895716df2cdc05d4b6d92da25cc2a9829f0ac61a9c03d8083129724fc282880485a301d42a9891b16da255c4a582d096db076407f8553053e158c35386a5057a01ec04182d9127d21b62a8855310d9252e0c1818112960b6c49f4b69853e03fc0ec85630582091415e82d7082e155c48d824f129202d45b7812a96832d045bc81e703e225145b1c18112412d861bb82eb0649253e2a885530ed2253a5a0cb7903e2079c0e58073082e03fc01e855116822bc41a782e50aa213d42468b3116970e145a74b49924a2d0e0c0890e968307c40f38b1a967317ec1c84b35923a06044a04b3192322cae0c0893c963724fc58bc181123524262a88553008e069400c85550aa2154c02381a1034a01ec09c8908962b0dec1c9842b064d2c4e1918b0d879a02c2436c0470ed221b2504c01b00f5253e0d28921027205f4485494d80fa01ea484c081039123de2a980470aa207b4475c1a5004e0d3a46bc5510aa624bc023876903da21b244bc55103da13ea2bcc03d0af121b60d2891b027205f4484480b894e0cc23d7c97d07aa2382216c5210a2e0c7c1fa8929119e24d449b83d50ac621b215fc8b1164a25e20bfc95d12b222ac20b87ae823b24d44528931082e2c944974075823a041c03c8551085a01d44788af10d0e225a03ac42d02fe041c08e873d16a6) (ReplayFast.packedGroup 6 0x123c15e89108e4f154c3b445db83a60774488458785d60d5402885890b0e190432385ef0bfa176a067c03503c601ea00cc0550aa21c9c19a8af10032033c3ff87f7101f15441be857710d51ffe2a8805515e224643ff817f16551ffe2a88af1066a21ac1be87f6819f006402a8551070e0de406785770fb305fc2eecad71669033e2ee80548033015403a87270892113c22683cd009215441a782e506960d44578801903ae03f401e80670b22165432286410b0a17ec2f78323019e2014096893d071e0d740d58052825b01242a8834f05de006c1a5855503c615e403d807f0259033e39380490aa201541a7807508920d2c1a882e5089a0f3400c81d7007a03f403385910c8a17ec2ca86410bde0c8c2c986470af616142278135001a033c1c78b1e8e4f015403a8727089a1f643ff896511520f7448f88d88d0f07c434347ff80aa1c9c3ec837700ea113421480750fee0f7456b88db018225d23ecc37f06f21ffa393c01900aa01d4393880f0fb2259445488d9089a0f7448fc0c112dd203e3938055114e1d8c40748a780ea11344b588a707ba03044bd490d83c62de2407c05500ea11341e6801903ae0a7c2a88805023a229c407890b91d613d246dcb2711b523ae0c086fc901f079c40748a792d622a4470411d81fa00f408e480f856201d429185170aa62de44b5803711521c8c13f88e1049e19da393c019053e154c393855f0fcd1fee22783928ed31fe43fd47278aa21da4393857712e51da63b4872716351da62a887270f3a25ca393c01903ae00f407e80670b2a19042f785930c8e16e42d3805506761ce22edc32315fe0e3a00cc0fd00aa00f42a8855300320124578834f004e176c406876911ee06940f08b31070e1c9a406c33516660de456b89308bb701d422683cd009215441a782e5004e2bc415885530bb61da447b81a50cf2078403385950c8217bc1918b308bb701242a8834f05ca0cd459987390bde19042ca806703962de4406401980aa176c00c837d07061ffe56b896c8033176c0ef80fd00aa00f403a80670b2a19042f780190e7a24bc39d87eb925a22a4467844d07ba0304499473980ea1ce200cc5db00aa16c400c87eb00aa1ffc402c075123222a4466844d07ba030448f47ff80ea113459588a907ba06043fec943018223423fbcad712cd1fae0ef80fd163600f403385950c8217bc39dc07505d61ce622683cd0645006602380750aa2154c0f081a500321c8e041807a8b63077c01e80fd00ce165432085ef00ea24bc4878723125a22a42d888ce8e4701d4175848f0d330ca432dc3cd0899176e02a81ff0bb5177656b89788bb724dc02387691246166439145b1889a023c127859d879a2d5a2ccc937008e1da4491817d121907fe2a881ff0aef07c427b41ff80ea11340bf82d903fe0d7c45483dd0402140649980c1119d0d7e19b889712590cde1bf88d685b307440ed891083ff01d40bf80fd007a019c2ca86410bde07fc598844d079a03f401e88a90402243c08e88ce840315440f6849f09fd07fe03a844d079a235c0dac2eb064505fe2a8879c823b023c03bc24f16ad01565a0805500ee0474097895d02fe07fa097c03d01fa0a7c4be81d90aa22bc44b483870092019c2c885950c8a19042c285ef0b6206d4097894504020af44bb8b250afa22ba15ec5510aa6141440284e90ffd080603385950c8217bc2c986470b720c940c2800b05ce242c0c88961026e121c01781a702c504be2a88af112fa25a41c381d900ce165432085ef0b6206d401a85970c6617742c986470b72078c1008325091a05cc0bb812f048a065c27482c0840301242a8835e836b25f40ec8969070e01d428f85170aa624842578135091e05b434c8327048a093c1e680b511bd047602a8077126a01243b48921023a01240f0894e834307840da4077968201544b8807712ba06840ffcb6f1241068602a817f966e047203bcb4100aa25f403b873d0fb224d203bcb4100aa25f41c1803d01fa077c03385930c8e16e44908077126a12f414f8135032d01de02a8921168225f41c1803d01fa077c0338077023b06044a24077808e164c323857b0b2219142c28055007a15442a981e1036a06840d288af034e04bc029804f066e033c006405580aa2d0403b82d903fe0b440ec8049100203fc01e855100ce16442ca85990c8a190430c85850bf617bc31a82bd017624ec3fb811d0afa05fa08ec11d0a0a080427742bd9682200402a807705b207fc15e82d0840301242a8850109c20802280c0490aa2176a15ec07503c615e401e80ff03b20af415fcb3712b10af62a88af10b3a019c2c886450bf6165432085ef00921544280820187260e44215835106460b941a641ff81fe00f414f80490aa215dc1a782e5004e078c0eb818d15e220042aa855300ce0afc2c885950b2e16642b186450c8218cc30c85fb0bde177431a865b05820af41008b25038a1cec39c84f1064a07fc49e4739848a00d424681748aef075c0c685530aee0afc2b187e68403154c10089408cb715442a9880315e20124400880509c2141449e85db864a0c9c172842b101e0d3215fc80103ae019c2cb86330bba165432085ef0b2219142fd85850aa22bc42a9896b128e0afc08e82bd0403080440242bf8092154415f857d8356223402945779002019c2cb86330bba15dc2b182c1057a)))) (q (q (ReplayFast.packedGroup 6 0x19042f7873d0e7624ba159c0fd01fe257202ac5950c8217bc2c986470b4e2d84192805512ad068659b81a1057a0acc1a3895c8567068415e8959010e006403a855102fe0b441908955006e2bc44ab833b00f60784159433b8aa2011c3e486bc86430b4448b851f0a2e154418f8320857b068400c80750a46145c2a882bd067605fc2b087f715e222a413f8903114e2dfc12787cd09d61f2a2b0c0750032032c2a9831f070e1f444bc857903c21f3c3f0433b8aa205fc400897d070e0e0c3ed87f8857b03f401e82bd02fe19e403385950c8217bc19d86a5100a0af40d080fd007a01d40bf867900ce165432085ef06761a9422683cd0852047456b88da867701d422683cd03ba229a190c4af06410af60d0801900ea154c0bf82bd124224744918563010e1fd436186c500f60a7c3d942bd81fa00f40d0817f0cf2019c2cb86330c2e00642a88553057a0c7c578833b0ac20a7c3f887a50fe9158601b80750ac225dc49a808709ed158601b80fd003201d42b186c5087e113c041807b03c20e74498433b81fa00f403385930c8e17dc2dc85a70032154c4bc859910d6021c14f813506760cf434a80d903220d4402680eb034e018c45842bd8032147c28b8551095e1fe415e8321891e21cc43b84e310e90af600c855312fa166414f85610fe906862d881a1122e0c8400c8075089a11240bf83cd089e0b4415e851f0a2e154418f81dd091e12bc2f5887710e6191427185fb0725176e32385f6834306842d8c37906fa0ddc0bf886a834303f41908019007a01d42a8844d079a05fc33c80670b26165432386410b4e16e42fb85ef03ba06844538805006e2bc4454811d120216c404184f7808e078403d41a180ea11341e6817f007a03f403385950c8217bc0ee85930c8e17dc2dc85a70b2219142fd8449089e154448c896b071e0d440d0896509cf01241a541a1803200f42738355068622b40d0892c86430e2c00c803d0aa20c842cd84f712ba245c4aa80ff15e2255c0bf867905a2019c2c986470b4e17dc2ee87268b3715441bd83770b7d13de190801900ea154c0bf86790ff200dc27b89211246158c3fa86c5053e243c0f0872289ef00f407e80670aa22bc42c986470bee169c07e8019007a154c3e2859b053e1fd406c80eb030613dc1a185da89ef01d427b89508b37154457885930c8e17dc00c803d0b32166c3fdc56310811f162c986470b4e03f400c803d00ea002406d80d7030605f414f80eb0f8a13de04184f68ff3147c28b855112d225ac257856310ee21ec270887c8ed3020c09342b3856624a2393c343067a24a41aa81a1115517762a88af112ae006401e85570aaa0b9400482e901ae254c0be80eb120a121c017822f06e20c622edc56312e1166e4b88935067a06841aa88ae8887158c22144f785c20492273c0fd007a0cec496817d0db2241a190c019007a147c28b8551063e0de40bf8679095e0c844ae891705a203fc247806710ee21cc2c8859509c6191432085fb0bde0e4c21881dc864305fc33c8379003200f406580750aa203f403385930b2a165c32386410c66169c2f7861703ba0f34041832100920d3c00d802500f60784058867e8643165432085ef0b26191c2fb8517063e147c2578379003200f4190832509ce2dd4247833d06860d5448781a11145139e00c85530b320a7c3f0432185d60c844b889730ac621da0eec31f06460c9c17282eb15d62dd44b9405581fa006401e800905d6036c14f88d68033154400c81dd09ce07bc27b80ba8033006402a81dd0bb9006600c876303ba02ec27341dd966e139a00cc1dd00aa01d422683cd0032166c168837d09ce2cdc2ed8b3111521c9c0c088048e4f00f4065891116a223440478b1916ad166e5be84e783ba015403a844d00320af64aa88a907ba2354060895a83bb015400c81dd057a139c3b180bb068d139e15e81dd0032015401e84e705a20e1c35285db0bde19042ca806701a62b5c28b831f0a3e12bc48e848f0e4d139e15e801900aa2de40f9834795ae256215ec1dd00aa01d4224844f089a0f3400c803d06f20d1c39e876305a202ec494893b03b214141c985ff0c0619042f085ef0b360c9c03380d305790d1e1bc81dd00aa01d4224844f089a0f3400c803d08820b442ed84e701a6019c3fd834689cf145c18f851f095e1da43fc444196f207cc22041dd80aa006415f81dd00ea0154224812d00321ffc00c805500ea11341e68449089e07740f18b7905a20de401e85510aa60bac19185eb0bde191432085fb0b2a0e4c1c783550672139c03380d30d3e020c06744e78e7a15440ec84e7114a1b6c03f80ce8e73123449941dd803201540ee82bf95ae0afa352c387063e01d422683cd0d4a0b941758aeb16ea0c9a352c3870e71077600c817f05a2228402a8075089a0f34224844f00320c7c0bf82d10d4a0d1c1c385170a3e12bc01e81dd0ff30e1c3fc8933864e2b741c94347870e0c7c2a885910b2a191432085fb0bde0e3c191832706a20b941a38b748d4b006418f817f05a20e1c28b851f095e015403a8449089e11341e6803d05d60c8c2f585ef0c8a19042fd859507260e3c19c893303bb034c03381dd0d4924ce2a8855310061394393492b8302246248fc18112391fee2ca86410bde164432285fb05d62d84191848f079a244422285050ff51ffe59b89568ed3) (q (ReplayFast.packedGroup 6 0x18cc30b85930c8e17dc2d380350032032c03a82bd15ae19fc097886d08850af639e803d048a098421688cf089a023c2ce41a18ec604b602a81d1012600f4096867900ce164c32385a70b720afc0d086930032015433c81d1007a15442a9829f0fe2036c003819103560d740c08b85124506860498693057e01540e8803d025a19e403385970c66185c066801900ea0af4491890f100a247449089090ac6068421f42bf81261a4c00c8055025a074401e867900ce165432085ef057a248c35287fb12410af60c08092825b01540e8812c8567154448541d181fa0d1c159412d83a204b40668adf0126006401e855300ce164c32385a70b72060448b829f0d2a036c06c800701d606440d381ab0352228c5b588fc83a3024c44b8b42825b024c02a891e81270154066801900ea15444a08093025a251c0e88091057e0af449242bf83d624220e8c0bb1222251c28f85170aaa15442a9831f091e12bc43987ef02fa07440c684bd031e24fc3a58b250389074649281eb0fad04b65be809380aa03344a0803d127603f4049894703be019c2cb86330c2e04b449e893b128e03f400c807503a2251415f8563124a10fc48481a1889e01bc1ce412d819a24ec07e803d0126251c0ef80670b2a19042f7801903421cf409689248343251c3528440812715442bb80cd127603f401e82d900ce164c32385a7019a24ec07e8019007a225c3ab80db011a22f202ac0cd003201d429185170aa2154c02a837906fa0ddc2cd886b101e2df404881a115e222a44ab891b012607fa0d0c3791255024e13f88d9053e093c3d340918aa21d6a02ac0cd0122024c05d8055007306240c080391229015602a80cd0122024c05d8963166224441f4892503d606821f4c55115e224fc00c82bd897a20f2049c09100aa006403a855301260af439e84bf092214141f487f303720a7c3f5449181220af439e87b5007a006402a8093097e03f403385930c8e16e42d380cb09210af604986930126015400c82bd07d206044028920857b024415e8092897f154416889551252141457885dc892324dc3e785b087d314142b1887c812703340488055127624f44a381d1012625120e8c075089a0fa41ee87fc812700643fd409196fa1d8c02a8075012203f407d82b312aa22a446a409180aa03342a880911216245a048c055097e137c0668019007a15442a981d100ce164c32385a70b0e0a7c3f887f501b6024c04885990fde119429a84910c531eac3144599893e23ac48c4587819a015425f8b4304022cc225fc4df019a006401e85510aa624ec49e80fd15e2080449f8687124a1d5c48882d90fe21fd44758067097e1fbc2c985350c8e12442d3862901b6192404980910c79015606680190a3e145c2a8831f00aa166405d8963095e1af42c38911091e2d944394599819a015400c80750d861cf42cc86bf01fa0acc168844d0892141435e83cd089e1ce235fc0550d861cf43da8019019a166401e855100ce16442c986450c8e17ec2fb872705a224a428283210d7e0e4444689568e4f0154361873d0f6a00f403385930c8e16e42d385910c8a17ec00c80cd0b3201d4393829f0b611c9e49b850510fa0e4c2b1844f089224d2361c0cd00aa0c7c00c803d0a3e145c33c84af0d86019c07e82d10d7a24ea361c31f0a2e147c25780750b2a19042f781dd079a113422082bd0d7b14142c34441863e145c28f84af127624444a389450ac6123c43b40558aa22e34066876300aa03f42204055819a00f402a8adf00ce164c32385a70b7204b42d8829f0d27060448b412d807a033456f80670b2a19042f785930c8e169c0c6801900ea154c3ab869301b60224004808f06462c344684055819a04b402a82d9039e245a02ac12d007a15440338b4311ee07b402a412d819a24ec49288f703da04b22eec957097a21e22d8c019007a154c06d87f3000e07f40c845998aa2154c3ab89470fe21d443fa45878aa221f443c84e910e90afe49d8561128d0af60c08922834305f43eb412d819a00f42a882d900ce01565728054819b006403a8551034200d40f180cd057a0afc4768b791002161c1688383025a021c03d86c509d61af22c3c01900ea154c2cc42bf857a078c18f837f070a04b42bc817f0fa104b64bb896d025a112215ec37906fa0ddc2cd886b08921a1c0968964819b033415e80fd166e0afc15945618aa60a7c2b187f4819b06840f18035003200f403a8553057a03f407d8b3701060acc46a807b089a0fa402180490d2a25544558957019a161a15ecb370342078c01a801900ea154415e85610ec616c4168895515e21c8c19d89568b63078c39e8035003201d42a981b9089a14042ccc29f0d2a1c8a280c92d07d20f7428041b98aa2154c4b4893512fa2bc414f81b912e115860d082bd0e7a00642a885610b3224a4168895515e222da15ec1a10e7a006401e80750b6215843da80670b26191c2fb82bd12520b444ae8321089204b44ab42bd8b2a19042f785930c8e17dc2d381a10e7a006401e8075025e113422483cd025a0c8c15e8009127104be00c803d12fa24d4097832112e116c60d081e30e7a00d400c803d0aa215843da80670b26191c2fb859912520b44190895700921fb22ccc1a103c61cf401a8019019601d42a9808300f61a5436285630f9d158648681a086430bac1a142bd8b2a) (ReplayFast.packedGroup 6 0xf2a159c531078d0ab629883c2855314c41e4427f8aa2133a128c551099108fe299823e848714cc121423d8a6608f2126c52d0a9d08062a982ac83ff154c15440e3808a038a070c04501c1039e02280e683bb00dc19841d18a662bba0dcc2f5065905fe01a8aca82cf134c2ad412f8b8e18e42de412d86ca1172094c0330d3903a626d81c2819b10e421b843b058102f60628a548127115c0944091806e0cca040c10d089901de30c85de80eb00d40494067821201ea032c07909f501562cb806680731e04029400d83ce083a004c00d001200e402480750aa2154c0748064807300e4006800980ea154c0f782d504ba002405f850e8013003403a855303de0b54136825d001222cc06188d28073002405e8039001a019403b81eb03e6059c4b18055097a2c5a03bc74d16ee0032032c12d00732cdc006c009118201dc00480750aa200340248af1010200d439e80910ec603340328039089a1124575834b03720f3417283510e9a23a447888fb08b20c8c47a85eb07e60682066c55115e2012400480750aa603342a8804900ea154c09780e902fd0686282839082ff002403a88c916a623ec1c380670b2a19042f78aeb05ca0c8c1e683d5089a23e2097c00900ea1d345a988fb070e019c2ca86410bde2bac01282e51625020603b8081001903a60748025069d0206004807515d600942e98712801b00340bf873d03421d34040800d02fe1cf40d0874d001202f439e812e82ff01dc096874d0f8e06040bf412f825e1d5425e8b2e825f04bc4704167927e249425e8946801b1d8c03b800d02ce1d340bf855109ea00340c080770df9059e00482b311c900363b1831f02ce1d340dc807716f207b400680808373002403a85170a4200e422680bb08910036175837f00820b643a680670b26191c2bd8055001a05fe46680b9117100362a9804500ea03a404481350019059e3b18077025b00243894093894205ca048cadf0f32249203bc009118205fc03a85570aaa154403b873d03c602440b381a1071601241a5834f0afe033a03bc00900ea15442a980770126012457880cd869e23c401280e8812705fc03a8093012207843a680cd01021d3400480bd097a22ea066c74d0b6501de0bf8679001201d42a8855300ee11341e680cd066a01241a5834f06a2009c01282e505de174c47788fb11ca2dc41c383290bd617b42f886450c8e18642f2857b0b6a0c14181879b001202f42318b5311ce04d458e800d02fa094412683a50c39033603a8077089a112418f817f0a2e1484049874d0177115c1f840778a2e05fc28f831f095e19e400480750aa200e403b833500920d3c01282e50ba623ec47c8b71070e158c19286d10b0101de28b817f0a3e0c7c2578679001202f403a85230a421f4409681b90e9a024413f83f503c202ec01f8077097a2dd44b888d90ac6033203bc553008a01d407480890e9a002401c88e10f5e01dc49141b98a2e147c18f84af001201d447a88fb11ca23e40d080870ac6123c02381e10d9e01ea096c17f063e1f4400480390cf202f403a85230a2e06e43a6809104fe078405d812d007e019c2ca86410bde07742d983d516a906e618f87d1001223ec47288f3091e0062048c55301210686004888e832300fc5ab4167801202f403a88f511f615e45c540cd87aa21c205dc5170a3e0c7c2578935019a02ea049c009017a23ec4728093171504be25e88ce825b237c05c88c4819b24dc247890e817724dc48788cf0ac6093c3ea40938db205f44714091808a03a400b87228103236405c88c280ab1d3445d40398202041446f874d11f10066020858116c100260668009003200e44b180bb010206045bf403996fa006600480190aa2154c01c80911002024c02a829f0fe21fd4275816680ab0024048880100aa15445c982d112ba2bc41c387f681231d8c0968ad7025e2d8c048412f801202440c088dc825b00e40048055003201d429185170aa2154c4ac8763053e2474096896715e225b41c088db164e093c13f87a6825b00243b18055070a1f644bb40918ec6033402a8941001204b4048838115ae2512096c00900aa03341c287d9128900e600480391002024c0b3838707062b5c2a885be8127002440080550aa225e44bb838707061fdc578896c8103227c4a34039801200e4494808116660cd41c081ff126902061c28337101a24d201cc8f704020d7a004c0cd0126002404080bb007102065be8009812601540668019007a01d42a881d1025a1cf43cc80670b26191c2d385b90bee068415e812f03222564168895515e2255c19d84bd06860d04004800b06a2035c0c980eb034e06ac455808100c506463cc81d1007a15442a9829f0fe2036c003808d011e06440d5835d118e24042b084bd037222a44b2412f857a068402a81d1007a024c066812d0e7a1e6403385930c8e17dc2c886450b0a00642a8812f12b20b44190895700922c942be88aa825f0af40d0805503a200f404980cd025a1cf43cc80670b2a19042f785930c8e17dc2d3801900ea15442a9829f0fe21fd406d8009011a231c2b084e90d3204ba15ec1a100aa074401e8093019a04b439e879900ce165c319861712520afc15e892d068e0fa601a880a868f24dc00c83cd0a02110c0dc42bf8312249a15ec12d0e7a01544988929034224dc0e8803d012603343cc80670b2e))) (q (ReplayFast.packedGroup 6 0x17241e280ef01a219ea150c2a10d15194632880c1049e27b2150c06900e2049c2d78281052a01cc00f8171054210242d7807300e2011c02282d50d6e19a44e446b7808a194412786c10d79194606089fa8543085c02380450ca208cc2e082a10cd202ac12786b70d8303444ea466993860a7c4de4651808a19ac33480d1015626f2150c2170b9a2dec15080d10d6e095629d82548b4f0e841fc83b888771a8c21d85a70ca20344360460f8a7602ac1fc80a307ae183c1dc45a78242169a35fc3a307fe02941dc86a584660f2e1e5860c8cbf010c0238045135a29740d58a5e8baf010c02382e1038110ee024800f008e007c022843b034e175c32f81630af21b5c0c782dd14d1197e2eb843b00e6007c0b880450cbe0b74530465f8092011c022814d0d9215e436b818f02fa298a2ebc5d70d0910ee34282170cbe10ec2ebc2b90dc110ee02180470542175c21d82e1038a070426c84d502921b2435286d68b5f01c42d74497892e14aa2d3c5a70d8d1a0634082b90db51af636282b90cf51a9623184788d3b01cc034820c8d3314cc2ad4371873a0dc2349c53f04991a1e0f4813f02e519fe0f18648828f05140a3852a8cf300fc0e68ba48c9304dc0b9464788ae112a088c48f064d038608882a501c119060418b448c430b8410545718106043403d447b83c206cc1dac13903390b362b6856510b50abe15782cd0ace15ac40842cd913215d440a42af8ada15942b8881285331014305419588c611ea05ec35506a6263a047c299021604ac29f8409059a093432086210a7e0b342a9810b0256049420f852d0ab60a7420482af01e6037c09482d303de07940f9808f07e214941d783e7164602f41da8646817b042c16981f3039604940758195017a192405c80c514b212f451846498c9203044e184bd13a519264f884bd141519164cb80c112fd0f9e13f84d30691023e29f812b081204a4092841f0a5a023c23083e70b1b14ac24c82f915d906562c680b9018a26ac0ca8a308b1b1634060897f032a270a2c6c997032a27c21dac0b9018a28ea0cac1ab009e16340ca408f8256049420f852d0ab614fc204845914020fbc1cc808f0752134c26d83630c8a191c05c8a2d147e28ec51c8a35097a0ed2323c9c5018227ca322c6450c92191a325c18113091926060818113d9191e4bf89c313a6272c0d584bd0e89191605c80c50302289a310c10b0c41190e042807d1329190610d82968c7f0d54028463d8b0a013a31dc4bd1395023e5788af309a60cca045c08b011e260231cc02f005118de23885450a5518d603784fa80af081c26d8057038904ce0e681330352064a319c54105220932108c1bd00fe0182105c21100de082a317c1c3038a03d400484908c5b0b0c11081fe8c572a8c1248a268c53106c2ad462788360ab2310c1eb05a50c7617a8aec862b0c5400a831c8c3f0f2c118461d8a4e0afa30dc21b055d18660ac82408c2f086c120430d861a0aa2308c3a90565182e1d482d88c0711a4128446d869a17f2235c46d08d600a22fbc19903fd17d609c819e8bdf010c4a645eb85da0cb22f3c62909251796016805e85830a7c16045e396e617b22f0c46f04a1177e04a81288bbb136c1b945d3890e0c622e8c16102c6087411f44cb83aa04d426545cb86b2014a2bcc4d10af116fe08482df025502f62df80b9017916fe4e580c1140916f602180f68b73108c2ad42f785f20bdc29545b5807e075c3ac45b385e20c5a2d8c219047916be00e80ae8b4f15cc36e45a5822e02ba2cec1e70419019e01980668b270b7c04185928b37020c1cc459983ca1ea22cbc29f01fa03522cac2df041d164e0f2820e8b230b1c03d413d83760b44293813d08d208fc0b2458788de0b422c0c2e7064515fe1e680b08afb13540e343b5876a20a22bdc0b1004a0cb22bcc46905a115de240852a8ac30d64028454f88420b6229ac23b02c9145e01383188a1f04ec0b1450d8a5a156a280c437167113be0f984fc89d70d3c27744df853a0352267c2e70649117622e812a899b0bb418d44cb809e16340c942f389aa0712178c2f305e214aa0dfc02b037e0da403044c981fe10da25fc5cd0b8112460df855a872f02141cb448b8a9a12da13ec54704ed09d613a851d04f900e601d803880330dfc00c432180820c8208ec1db0239110e2a98af688830de419240d5807a0352029c03b00a5064e01f819281af00f406b40db807a036a027c03b009d0cfe020833e81b300f406c433d80820cf2028c03b00a1065e01f8196832b00fc0ca443f8c86184221dc6430c3d10de32287b0885b191431743f38c8a17d21e5c5e30b950f262f185a4878f186c30543c58c3616ba1e1c6390c590e9631c862a870318e431043478c960d1a1b2c64b0c4d0d7e2f0863686bb1784301434f8c3218d21a6c6470bcd0d2e31f850c868f18ec2864343853e03f40eb82ba868300d42e8433b88462c0219bc53f161501860218060848314cc1204171806a05c219ac04906990cce2a884ca82f300d40bc4175806a05d20b9c03502e505de01a8176834b011c0d2419d808e06720cfc047033d0cc60238ad08347011c0d142ab8aa60aaa16cc53107890b462a884cc815f00cc05740b5806602d205bc033016d017e021805e80bb010c02e40638086018a059c033016502c601980b0857f14bc24542bd8a62) (q (ReplayFast.packedGroup 6 0x8040238226845301140238200844f089c11480288b7b01142de4609831a1b4221fc43f0c2911ce2a284730a550ede29381fe87370e6c11c4231850608c2144c301051218241db46d181960802367c07d00b91b362a0829304ed1b2e1098539068d1b2610982308d4b118c1cd460d8d4a169a1e4c0ab0c1a0f24064428987020a22363c22105860aaa362c02b00bd1b0e19c82368d8314f425746bf959a0b62187c421061e0aa235ec6bd0ace15a442f46bd90d215cc430456f8ade1af42b38565110d1af62b788890ada222a2b7c5690ae615bc44c46bb8ace221235cc6b90f1e159c3c846b98ad215cc3d04165802a059235bc1ed034a009c59146b5810a0e72271c4e309d22142359c3b10a55139619684ae8623139442a415b8622056c15f46b190ce159c2b288928d531aa42b3856d0f451aae09f81e903491aa63d085650f3d1a9e09c81648ba700bc2e945b581fa16d2160c1d705811a8e1be81a08b7f020c2df46538306194a06dc0ff01b504461c381108c8307943204647821a191a190c37f06411a060ec8b1c82830504340466f86ee19ba089c11308911a8608980e28d37079c5704373883a0dca34bc10901611a5610d81fe8c071344301446d893611b2198c1e9066106de2618361036e1a54030801506691a56037819f004e0cd2078c213050a03c40508afa8d2304dc0b8447988c611e2347c22104ed169e05285a68d1715643454479829e11e2345c2ad0a360932344c1e302ed1a16011801102c91a0e00880250636182c18c468184b205d233ec13702e90f9e1f38332811f0b74047467b84360aaa08cc1190891161e09a85868cef106c16c44e189ca214c270885689cb1394271884e8ceb11cc014466f85d20d4c19e4659893e2bb228fc659030219ba288c5110dc6053c374451182960534378446d8a32144428f85251612078c0b9434d817e273a181c35906f20b9c23685810bda2d1c1a685ff06060ffc1c7446d86b20fe41fd830308da0e3a339c40b097119c6004855a8cdf05f4541466d8a860fd2335c1af00a519a6573820c8ccf14bc26b8ad28ccb12e425b8467057d182e210860a861b0ea4210830c8cc705ac50e46618cc228722f1c5e300a1198605c89e48cbf13642ad46518172194232ec3d31429196653c81851529195e0c080c513b502b60b6859f015919562e182328b9302945cd85c9078e169a329c18102fa29fa11ec61d047919360ac82428a0f141c0d2401b802a006c0108027159a0aca315c5e90bf11896237827e8c3f129c32445e785de0d222d7cb0902e1036e20b80da8b0f07540b6450784420aaa259c4b30142029438744b38de2028c3be447793be27841e989be803f00d40b9801f00f50f162a9855a8513118c23b422b829e08d42e385c907020f1c23c8507077105ee10f824080b7136c02d81c482930124023858680e318bc1e2814900e2159c34440718c5e0f140a480710ace1b4a038c3c5042e18bc14481490a5a007c004804900860074023853902d612d42bc84d909fe01c40e3822b090214ac1cf86ab09c211942f340718c5e01cc27c815f078a0a240a4801f02e216bc0388021008e14fc04882d50a9212cc340817b09c22a42259ca1f155e2aa455584e107a61ae20bdc04505720a7c31586bb141e0f4c53341498d061b2c0b584b50086011c26c84ff038a071c33981f702920a0c0bd8b94851301cc00f81710c5e057c0248047096615e427f84f90c3e1a0c36586dd0daa0a240b58a8f153e12f4553461f80e6007c0b8856d0d9a1a1436b867502d613841418aa68c1f118c23c861f0c4913fe021804709b205640e343c58d4215b435183c50ae61a5a21dca331526093c55b43c58cee057c2d78049008a0484203864d0d220f14205868f0742028c055860f137a272c20b8694878b057c2038691087619dc2d7807300e2093429e83c50d3613fc16a86a70d3e13a40558a4d148e091c51543c580e6012402385190a7a0f12327c0a30b4d18be0af807300e201a416a820d05c5181e30389a906a62692303c35506ae29422ebcabf1496092c556443b80e6109600f8170880f102434943738092011c2bc80430042003c2698372878b13f413f415f82be0f1421d437386360dca1e2c56d0aca1b7a1cdc47906730e042e342a184262bf214cc2130465063e20d829882bf16bc03980490086003c023801f0a5a0a540b882a105c20b740908009078a101c33185d702be194c303814d0cde15e4338818f0736156c21286670cd60ce44d981af15610e6e3368069008e135c333839b0ce60e340fe8ab28c0f011c30345d785c2011c2eb862e880f0a5416e800902420b842968281080e108c2ad864f0bae19642b9865c8baf003c00f85d709b20592327c00f003e069c0af86550ae61a84023864e8cab011c34b864f8296181e32f8607053e29dc0c08a808c0f29f450b824f14e1101e021800f008e007c02280f70ab207140af84070d62195c052814b137e275c12789dc880f084c203868f0d7e1a5a203c2130c0e172420383c70d66196405283a302960ee406089be8c0f2e6c11880a502961952203c407014a15cc35a44078b920f1c35483ff0c0d0f1633e85730d050a86150864f052a0f12197c407065d0f160508664865f14b41d4860b0a7e0fc42ab832e8543193c1508295050219dc33082150466) (ReplayFast.packedGroup 6 0x424083810d021625fc4c08999131a02fc02a898b130a15f40ef8563007a03e42ae811d06be0f341ea84f1132212340ee4117871219e44cc81170c8919e61c38389070626444cc88151325015605f898b01521914085898d03be04344cc85630712041c4c0803d01f201e402a855d0fd20d7c2be84f1091a05dc34382450582261a2bec06d00f22b844c485050e02265227cc06d00f212842ce84f90d0e15f2226c005130e0ca42468686836706cc1064115848a05c205bc115016d0ba61bb82e9067d0b962468007132a07a44c381e3131207c44cd81cb00de19e4318834f168e02b427984bd1326129c4c8832905ce0b941cc40ad80f2158c4cc84590895001e0f48987007e078c4c481f11336072c03c837d0a0a15741af84f10ac611344cc40038202093c0008b5f16ae23fc003816c8003000400180ac8a03141428047af812e1eba402c0af12fd18e64bf80bf131518c601f81d716bd16561bc837706fa26444c9899b093e1fda24ec18908da2622178c2f10c7111060e581cd039e074c4c38985100a266a216c0830b290cd605b897e826706044c28137085a17ec3188b47069e0e1c1c98133091a1a1c324898703de19e44c6810112fe06240ba8261131504ce1c3844116c20c9c09989930866044c4cc42e586b6263a089c379022618c42168b470bf60c940d082e706a2179c4c7411381f2074c282837909da12ec1728325168e17fc0d0839306a2113c19a8113004a260407e80fb131a25fc13680ae85cb0b94591413385ce263c00282e503a614141bc855d174a14041af85bb06a21274276848d091e26142e9898302661a1c4c3472f830a260a24ec35105d6264c17284bb0669023e07c8129012a02d44c080fd131a0b743aa808e817702ec1fa4497893a125a36ac4d90cc9100e20186d48dcf0f841ec852a83531b9c0d681a913451b9e4ce81ab14311b8e39786e7014a1b8a397c0a101461cba05ec0bd13fd1c463888a0306ae2652388c35906a6264a2ebc7030721091e14082470bad1bce38880a50de51bee05280a30df516f621185bc90a7106c34c474f835a06ac4ed414989aa0522312c049008e189230dc047008a186a2bcc047009215e203fc07f00bd1c5e0a7814b0e9d178e0da83550bc51be638b80a50df1213e26a846f0665066e0cc819b02c5211e21087ea87af14e41eb45b98a6216e241ec14f0506183e109860e84cf12bc40982670a5520561ee81b8902707bc2d745178026145a10bc16b042e094a408c559038918ae174833f0c560c12407c423055120360f681a48ec302142304735901a1d840a58734901b053c0a68728884b109403d480b80420c62404c1470339201609f80749003126c29547ff80da0e623fdc0110ff51ff608b80b48ff7009418c47f9827e07a40b8410f812a043a3fbc2f501211fd63f081608493134412447f3871213ca3f8c1f102ed1fbe08a80b48cab029432a47ed814e0a621f7c5290a3a0fba31bc5330c6d1fae2a884d30a190a4610c829086eb10841ba443d887a01523f0c28f160916c614785b08f8f00bc3e347a3894e2b62389c14101221c4c013826302e906d61bf81b48d43025435046b794d628441ea8a6c849311a419942478492091c51444ab89561e8a160c0fd0581056e26d815a8caf131435b413d836604f21b7c17d0cad0db61b7855906d91f6e103820500f5106606884188fb3029c5cd47d7843e08fa2d6c3a301460ee42d68b068ae3079c2b846d3869a1b4a3e8c1c9038e08140d2433186660cc425747cb8f96083204fc51b0a3a027a3d2c3130f491f3e11282ce8dbb151c36e47b582ba1ed231bc2190c6d1f3618583ab05511ace2a186b28f8f01243e347cb83c2079c199410f821e02c23e4c21b047d0d36061834c8f8f0bbc01447c583d606920c9c4bd03250bee17d834884ef09ec13b81150161037606e8109013d1e6e3cd89fa8f6b1eac11f47b38a8a088c295479985da1eaa329c7990ca629d23d8c27b0f5f026429547ab843a087c01447a586161e7a111c2230f491ea612d852a8f4f0f6c2954799830a1e623d2c22500511e8e0f881728807100420188248dab1b54416479f82f6090410e80288d7f108c35f479b81722922374c3ff0dd11e663298a928f2315043c7c22504ed164615c85d6858b0b142c8477d883e156a3b1c82d07f220da3adc8350eb3159c41c47578bea1a522d2c3f10b4a0faa3aac06f00da0b4a3a8c85d0ace21623a6c1210e1d1d2e2ed85fc8e8b1c3c09086748e7b1c9c3bd46758cea1b0e42d856b100d19d62ba8567101106560a886c3032911c62a1852b08e219d2239c47300511cee013816287970f2c1dd46d98db2170239cc301103d1c9e10982850c19168e180881c85230a4411f45038092140a119c213050a08ca260c14f0e6108e605c8a3a8363118c260412f82a206c4097823889270a1c3ae443f8b86168a1ebc16b0925062e055853b074e10ac0c5843f07ad1c4e17b80908e1f1bf44248567108908ce05282328dfb15cc378c56910b51ba61fd88228dc30fe441946df813202ca36ec3af0a551b6e10d8295047d1b6630984188463084c0a582308daf0e34415460d814a1832030c0f700fa018218bc013004e0c5a184c309057d1b561ff884686e3010c024806906e1089e11381fe8da7290c05c89f68da302c413a46158556))))) (q (q (q (ReplayFast.packedGroup 6 0x25fc02a8005079a0f4c2238457132d0016005811112fe00140f7898d0202001c4c0809d0136227444d857d05c9002e0008999000a07a44c3803f00ea04444bf81ef131a0404044802300aa196c0e74005800e260404e80250022005c00e8023113a226c0b8817309361eca000c0230002261400581ef022a00044c2800b03de04444bf8103055626441ea80071302027404d80750112008c44e889b169a16842f98b57007e0104002898713260ca4152848d0d5605e4263826f0a55002e4c682ab13220224088897f00162d342d085f316b200044c2810307aa01d45ab86310899002e0008985048a04444bf8103055626441ea8429000e260404e802302ea05c433682e4800304444bf8001049e024c4c6400185562644005899b091e04444bf810307aa01d4044800116ad024e0c0898905562644005899b091e024c088897f00aa091412582d31315024e1558991022225fc04481e103ca261c4c6824f04ca2d32005c181131204444bf8103055626441ea8007130201d4044805503ce002c5ab8245049e263416f80830596037c092400b804a00fc02089870016264a03bc4c51019002e2628b22800f001c4c2845d0016266c00b801d00aa079c391400b800e261422e8077000e2614088897f03ca2634127800a80ef001c4c2845d022225fc00389850016092c4c5824f131a01dc02a82d280170aac4c88387022225fc07d8075007a15742f98ba51642001c4c2848f001501de1558991070e001c4c2848f022225fc07d803d00ea09145d2855d164217cc005c16d00160c92003c00700ee008c04981e903de261c4c681310159024e003826c80ef0aac4c88017003a01541c38379133626540f88b6c800f008c00381ef02e209744c58111017e25fa003c48d131a126c25080db055626444cd83870222032c04f897f01f600f403a8089004a004400b801d0046227444d8b57079a0f4c4cb800713120d0411287b304f22b342a68410800f04444bf848d131a12844cd849b01b60aac4c8838701f601d401e8ba500ee02245ab83cd000e0f4c4cb83d513320d3c01180ad130e024c14e819d0d56069c25d84f3055626441c3811112fe03ec01e807500aa0ad41018505089611544ca409385562644088897f007a03ec044807516ae0f4c4cb83d513322e9403b876d167a0aec04980d4815b0aac4c8811112fe00f407d808900ea2d5c1e9899707aa26645d280770eda2cf42cb8343012703ac16b8092800f03ec0f48007130e265405682c081b70aac4c8899b070e04444bf80fb007a01d4044802500aa09143fc876d0aba261c59e85f3053e0f9c591899305d6036c194865b13310aae088897f05560e244c2824b1316093c4c6824500aa0f740c0898905a70b6c16943dd83ca11721c4c4a703350aae15589950712190c380438982221912155c025065a0e24155899887130094576848d065a0ec41e6811112fe01d4044889d1136040c1bd8b57007a00044c08985013612a2155c11104e70f7432242658b3e161a0e7cb57026309140ba4111822204c44cd81f1130a079c22e4131826202544c0803d0132025c03a889d1136073c132827309462642139c3870ed909960e78095130204c401e807507121db20e7c095130204440e7898903ca26340f08987053e078c4c2813500ea00945b3819709760aaa0e7c181130a008c04b8099113a226c0c4898b04c205d425288008263044404a8981002e007407e898d0c8207bc32589888223007400b805500f604444c681cf130a06044c481831316097c16d87548223044404c8097113a226c24b84fd0223266c04a898101fa073c4c2803d00ea09cc1c48b5f168e04c41e6819b022226420cdc02515d904c604a8981007a01d407e81cf130a0e245d2834f1642009409889990336123c04889908337158c15881cf130a025c04a8075004601543f984bb034a261c2c38245016904c60e789850712009404889910262060c4c541318ffa073c4c2848f012a260401e807501fa2e9459082b10132025c0088023113a226c12282650b0e05b42958987026206042838983131211a40cd847a8713025c04a8389070e0e0c4cc899113262bd43fb427380aa09cc2a18545016909ce4cd8095130203f415881cf130a026404b8075004a008c44e889b0a5611bc0d28987026a0a7c1398197055712f4591899284e700f403a8b670eda0e1c1c1899115e2264a0d2c2ab0349073e04c8097113a226c0e7827304c214ac24e898a895312a4256852a8afb150c400426d804605ca0e7c02302e101d60e781cb004605c40e780751336077c4c6826d04ba18e203ac1cf0396008c03a41cf802e00744c281db039e2634320898889f3009c57644ab931a04044bf80fd1302025402a808f04b60b3e0ff82ce845b0b844c54193845a26140c9845d83022622116c2e7070e12341928b4707ee08b44c48185130619142db8261131a1fe40478631130d064e043811d80aa227444d8985030605f44c589830c420b8408bc1bb08b9022e0ec819280ab022c4c2810912fe02fc0c0898b00aa262434d899a820f051c0d240f9894e05ca045c08b021225fa045c079022e091402a899b01f2041c08681370c92022c4cc84ab091a26445a683d5070a16842f98326822f01e40b8813700aa266c07cc983030a13e44c4405580aa04243224055822e) (ReplayFast.packedGroup 6 0x28c050877e80c701f4031411396460db2088c02b01ed03ee26a850c81f3086431b847281bf11ac0ac806a8193028414280c9087e0a6206dc14f0735035e0ac80d58ab21e9430e824081a7008c0088162819f13540cc81c6815b02b405180a50ded02b638a80a10f05027e04f89cd0186290204fc0b9017e27d2049c2210f9d007e369801f018203144e3408f8a5e197a045ca5b01722832039c52d0a822c0c366827905c611b43d3810e80d7136415f405584261832020c4d503320b4201ac157048100ce2a985b8803f031c1a6401986f6041421b400783e62d12001c355082e035c2d5858b00a100060008007010611044c440018002007c1bd89990006264400c82730b2900060198985000200644bf800700de015405f898b04ba16dc16e82cb0c2e0a5a000c00701aa00040c28181006a260c09b8984806b001c037818102e22612000c98d00662614039808b131e000401f8987027e01044c9800700d61f1c4c18035030a2622045c00701aa01cc0208993007e261c0038643011e2cec09f800700de1a1c07c808a811f227444d85fb03121a1c4c584a10936151412c899b0a5606841a882fa80e700644bf8101000e01bc5af8b47003e00d40398989131e06144c1861f0c92022e4c8848d022101ce00c897f000e01ac0348001113a226c01a8989017e262c12c82630e5e04dc17840358106001a019c0070106117200cc0070106006200fc995010a001a00cc9890c9626240008055015e09840c4898a8017127c0ee40078016192c0058001113a226c01a800700e6072c0f881e903de266c4c3898d007e00644ca837d0a0a007c4c88185130604dc0998033091a129427884ed0312158c25e898b1332264c006811316b6263a019c00b030a260c0c4898b0916027a00fc019132a001c0f4898703e2266c3d184a7131e0c740bc89928033002c44e889b0032264425383e915da0be4397867d0dba050413586388033006400581850312260c4c5848b0159006600381f1133607a44c3803f03de26340e58073006a002c252849b02de007c4c9808f131e0b9c00c401f9336261c01f82eb003312341c3800100aa227444d81850312260c4c5800d131e064c1928997168e024c5af810112fd003601784870a6a0bc2003c0350016015400c899516ba264c020800d13220dfc17581850312001c4c1898b133619242db869104c2074c246898d12fe04045a740198016015400f899106f2036c24684a11336074c28281850312260c4c581330b6e1a4413084ed131a25fc25d81010032140c4c9401f894e03ea006c4a701b5002e4c4800b001a26140f184a701bd003600f89951312002c01b8055001a0df41bb899b1326079c5ae400d819e00cc4c381d5007e060c4c58989001600dc098805516be23fc2c382450116266c0f3800d00f6057c16d8228811726240988033130e0754067803f16be23fc2c38245001600dc00080550116264c024807b03ca26341278804811726240988033130e0754067803f16be23fc2c38ba50b7615741af8135011612f40f284f3032e0ae44c640cf8066060c4c589890b3212aa045c03f174a16ec465808a806705f44c181911311007e4c48055001604740f184a7003d002e019816d0066002c003899b00aa00d40f1801f084a033c27b86250c5a011402489871302264c25e869f053e05ca019c033041d023e1ad83988067002c02a889d113605f410581171305002e4c8813100aa265410189930016261c02384f7019e26140e7803312fe023c00c81db02e5023e08081728017264409889950406264c5b085f116420824005898503aa161c0d98019048a060c4bf808f1315002e104818d132204c44ca820313262d842f685db00aa00d423681e3084a002c067827f0c5a266c02281d9097a0c844c0801901a61a7a104c203132626444ca8209041f0a6c4c24209831a04c45b085ed16ce04d40ea8019030600344c5899b0956022c0f28208840726444ca83790262000402a8049019e261410181cf130e060c107800d131607944cd898d095618c45a388ff064e1a041e68245049e0cd2101c0550092033c0b641b386f206340c1898b05b62634255824f0c6223fc2c3419183c206ca0b9c2df131904c60988985091a05cc006899b091e264418e8191132a166c56c820b000a17720c8c1730322073e0f0820e832305cc006899b026226142478991091a0c744c9898702f22b644c74179897a0e2c1c187110c5611d425a4173826205b64c28183045904c624681e30cfe1a1c10681c709b212d208acb470afe0c8a088c379099d03ee27c80f881bf020c06dc055003d03560418988815b192c04fc67d04c2191204ec469057d024e05880af07b60f943d44007800e262402a80850302002c4c24075810a1c0200bc2ed0cb1002e0f884a1003d001e44e889b010e079c1cc8005010e19a2002c399083a0e72000c2ab13220004001c38506f2266456b89948003000c4cd8005130a00044cc8017003a15c422e40038016024c4c48007022225fc002898500ea0aac4c8848f000610b44c64093800a192a005c007000a26141558991022225fc03a800b1336123c00183dd1319002e0038005130a04444bf8075011207cc0f6898d130e04041278190800f0aac4c8811112fe0f4c4cb83cd0002191c4cc40058002266415589910222)) (q (ReplayFast.packedGroup 6 0x13740f1852705e20d341b641cd8ace15cc4244015961e17443178015000e080a063c03f050214cc25a8159090a0734041859d041a01e409383c90c66122c06341cd850214cc17181cd0fde10ec27a80c78726031c05f8a58887710341e4c45b0ce10e4e270849c862700bc121430f88860b8a0afc28f0c36057a183c41b090a0aa4290869885f30c2c1898487058d0b26183830e858f0a3c1c9861702bd019631a8065024d0a26378884484bf21443df82f910690866072824283a3073422140e3852a09ec22181d1058e038a0e6c2950b6208642a082c90c92097a073c527047d00fe01f83f7092e068201fc4a5087e0f243ac82950f921f841e484ab052a1f8424583c9095a12c429e84bd07420024055803f069e159c4108289109900fe14a824d0fc2113c299823f0a52087c091811f08b6117c22b83fb01ce14345208a45145e284c26e837b01fe00fc1a8838f0bf610dc0e581cd05aa08342d7843a897b159c41744ad87920a543f0848b09ea138452384ab01561d62255c5670f8512a622d869887931f8438487bf106a0f2441544a5894a0a3c14a8197106e1c2c41687c10793193c05183c8894b15bc20683d4893b138c42d4267971a099a24bc29507a90f5e01a84b886130f5c184448f890a12d2184c309110615a444a43d7861215cc35d4309852a0c241eac24d0a3a08fa188c31110ad0c2642a840b10520a5411f821b0ace1c9440185ad10f5056e0ac84db0482056c293830882b7056427f82410726149c0ad42d788ca13a41eb40d78f9a0b5c1898392806b035c27f8159006a18643e68313076d0c3e187823e8737070c0bd431f829e1b22165c41508d9070e16985bd06160f520c9cb0f0ff21a520bdc24305960b4a083c1070385037e1cf819281bb02cc05a809701b900d60bd80df00d6149c01a430f8a520c3a160c39b054716f418f42a1850a0a82134c2a3058102de13480b680e70a4c03940f98a6603e2130c1d304c1000e07f800282e715e40b940d789fe035a06fc4ff01bd089e114822687ab0f54121448b8fae02ca1cdc5bd0735094628d8250889b150c293844d076d11ce5638ab90a0a2b22238c5270a3a13ec257444d865612ba187c30f076d0c7e18f880f02ba1132071c1d10436038a236c529043e1692235c3b7047d117610e8240888f111c0e1445580fa0712226c15506b50b1e03c82c70ead10061858400839313640e4440188ce0c4c200444b80de017a223c6c50389058e013801502c50fd61d483f484f71fd42d8427984320a3c13c425f84be09ea200c53106b61002210c10f0cf5097e10c825f047d0eb61d68b9a84ef082413b43af875e1082196c32d102d110e0858b11024d10be0f8842f087220ca220c56910890d3e20e834e887f0b343a8442d869a17821fdc1470345038e071844281930fec064418b81a2062a1d6c0d10db10eae15482d7075a0eac0ab81530051109608480b4829b052c0a6877486af04d405f8357084a0d541a989b4884b2b041ac89b686af26e4562835715850bc611d82ca84a31494294825081c7038c069861682e70bc40b940d785e2035a06fc2f101bd1086178847081ab0bc406a40f985e203e2006c2f10019106617887c6800f0bc4003440185e21eca113c2f1044d0ff617887da87bb0bc42b843d585e21ed2162c2f105890f4617886be876f0bc43d5439b85e21e921c9c2f10f3d088e178822287130bc430a438785e219021c1c2f10bdd0dfe1788ad486bf0bc4289407b85e201ea014c2f100510d6e1788acc869f136c34c434d837212ba1a1c25f0fdd0cd626d850c866311bc198432d8dae2092194c199076e0102192c7af016107260ac81c88643135c20e869885af0b5c120431f848214a4407431d93c605f44ed42f98156198a06dc50901b50bde126851b03a90bc635685670d5d08e611c89f285cb031406089c485b705f450d42d78a520aa2169c80f05a314a411f42cf8a7a0932153c52b054e2022165c02f0ba10b060f581068577108c15e42b5897e095a155c35500a50a7638e871b08721c8214dc56510b1024e04982ce85330ddc1aa838f0e06014a146c3d307a22aea139c0fd05820a7c2ec8b3d01b104d63038135134e0d64529426f86fa14141c9410d821a1182136c3670bc909ae01e84c884cb10bc215883884c70534260426186fa140212ec74f0001096604f823f043e2c140944087810e0e72128c11d095d093e007880a849703044e4422d8df61c64050878681df03443ec85c501dd089657982fb07e1085e37c80a301421e120edc28d05161dba0ebc1db03ae2a3a083c51d0a2a148c2948106816f025c05b409b8136039a0eac41b03a9083e2a880fa84170de42c04209844a1ec2101c53d09c906860d0876283e320c44208431107507be03e85e483d307b426285f483cb07bc0bb41d98a72085a0eac40b05b1073e20580b1013219da0e3c0ab07f2273a0d9c76107321182077c0a701dd06a6168825103da13f20d0c3fd0802208a0cbc6e90dc220920c9c421055904ce09981a9134104ae041812a832305ac0558256819302ac064417982ee07bc0ff41738a520eac1d68ad5048105be21c8418813b134404e416d863e0fc209fc739105504de25087f0806f00dc3cc41358c0e293a099c04b0352285c0d78a2c82630a3414387ac823b0bdc19641178de6) (q (ReplayFast.packedGroup 6 0xc403d84830ef901ee01880d1090e005414a806501a20b0420a828f0062090457c812907de046c224403180ca0484068815f052a00542998031047601ea018c0d100ca0a8c14a841502be0a3c00a8533013a185c12084b70a52147410f821d0daa11b41fd84a706561964014803105ba07d408d838280cb0b84032408f89321b9a03dc15d02aa120403d406580ca08ec0af8295002a14cc068815d02aa1204004807b896e1acc1d7802880d71c4405e89fc80cb0194068806b0baa0c82035c0d100ca057c14a828f002a14cc03d840508ba12dc2a184670482185c2948523043e023c03581a305ba048c08f81290176127c25380d4811f1344254407b81a201940af8295051e005425b854308ba090430b8523043e11b424f84a706560b74091811f025201ec1f781f508a60d240478603034503560fa807a80cb0a540af8065082a034406a80d681a30a5425c409f8a3a0cac08c83f480cb090410e8295051e0194201801f02f90196120852902be0a5416c80d50971005600a8121002a019414a809f081a0b4c1df854908460a5411f85230d320b4c18985bd006e149c0e182430a6605ec25a820f0376099c171409f892e019600a81210add007e0c38170802b007c00a829500ca055425c4065803e00540138013058d005600f801500ca0a5417c84b880cb007c14a801502be12e403286650ab2035a032c01f02be0a5400a84b902ba0c1c1ad84130565007e12187e100ca154400a801f090e12e425a82cf02a60f0407d401f802a01942a8801f0972134442984130325026e3fc81370491007e00a819300ca00543f0801f02a612d423481730aa21344286841b03ba211c1ca807f091614cc1fb85490a561f2404d818315d2027c12c825f03160e3438388330fc620ec3a181fd01a21ada0c5c7b7103a1f7c38288190316206a04fc395013e06840d6838d050e1efa0d6c2870f75068614387b682a701fc23782cf09621f2420581630406110c17181498106167200fc0150fc2122c0328551097614cc0d384d502b2055c31484b9096a211c286846f029214f416787c900fe0ef4235852b013610b424f82fd0cae007c179807d088d007e222822f003e02fc5528ab5137629bc4fc80ed0995007e1ca828904b2110c05f8445003e091c1c687ba80cb019412140e38a66086440982e280cb005403280e302a600bc20d87e1047e056c29183b705921a6418584dc82b7186c3174153802a038c20d81ee81c7038c12140f9805e0c62071c0f901c612da07cc3d5002a019429980f902ba054c1e0848906160f143f0862f08d5054e07c80e3002a019420981dd0d6a054a038c61b00e1054e0ae8155090a12043e4815303a20b8a0a9c22f0d3a11ac1ad82fd06ea139a07cc0e30969030e06187c281c7038c07c8487035903e607181930029038e0328413096203e407182e281f302dc032c24300ca056425a40e787260c42032c01500ca039c0ab8153009211ac177835b0c4e102c1eb40e780ca039c00a815302ae012423582ef03420b8c085855903d5039e102815303721f8411f834108e101960ac801500ca19cc0d6406582b206b40ad81c9038a136c00a855502ae05643fd8153049e0d6c07c807f06320bb4073841300ca1b020e2c0150a66071459486288393056c0ac801503921564171810b03d607c434584b883e319cc00a41ef85a20aa20f5c12700d20eaa0e4c15b02a6005429981c9083618a417183c50a422cfc03e87c50c4e111c22f836a8393056c0e2c153034106b616784b883430b8c0c3810b070607143e487c483270b44159415b8376056400a84b90a7a09340ad83c1035a08fa0adc22f002a081c0ac84b90a7a0934205839d06da08140a984450fc205c424587c905be0d5c00fc7b710421f7c2c88821103610e440c4015832606842088015003e12e425b84d1013a08e4121861705c2090428e815b066212840be415b82b607bc0e44193802a0a541214015802a007c0f58159090212140f8828f052a064c20881a103e6060c0f142398372127c30141f3868610820f8c7c9002907ae00a86db0971060e04187ca802b10fc0c1801f0a660a54171810b002a2c0c12685190a7a0b5457184ef03d6121419940158a660054242843a802b060c14a82e3003e12d4206845b0246083c00a4183803e0b84041847b03e212e425a853d030607cc12641f182b207c20f9c2df01061544299840d0a92116c13c855b041e0394268859d096a11bc36081b904fd07c62ce824882fb07c40be8181150907c654b818514f5078e0f181810471078e4f680b9144d044e0898426835b148c2864107890e041a0c4ca75136206b4547401f803e1ac424b841107ee007c18441078e760c6a03fc0e5161e0b8a035c06b09b2156c3e8802d06ce09b403f85b300de041a00fc2cd003d061e0378079024d060e582848a816f020c01fc8b5024d007e05b803f050210443f0848b003d031e0c48187030629ca05bc0b7007e0a0412140c38ace1efa05fc42f03e2099442440b7807e0a04063853d0962093420681e305c6048c08f8015016e07cc3e4829105a9005613d823f0a4e086c00a40b7807e0a04063853d03c60b8c126840d047e148c05b8269069e139c06180bf13a618ec4e141e3807e031c3ce822f050214f4126840d0962020c22f845b16521a640dd820d047e) (ReplayFast.packedGroup 6 0x84c0208055054217042e682550eb6008420d8b008043005440380050ef20084425804b0f7e01540268709107a215441f852d10560e8c030813f083a134c07783c50fc9013609086c2809702dc03987e480831d1402588550042212c42d80570f7e0adc40380050ef201043a38151042614dc384804d0de22114038882b081602842318151046e06542e082ff01be0d1a038c0a70d4a08da025c85b009601343f5841d0881013638480410e8e216c02b87bf056e201c002877905721f9415880211096207c0268285014203c4304812e8097216c02b87bf056e201c2b4812110890106038885b00ae1efc15c87e5056e201c1588201019607fc29387450e12008400287790ad22114078804b00fe083c0678041083a021c1a4407f90b6015c3df82b7100e00143bc8021109620f442a40718042212c42d80570f7e0adc40380050ef201fc2e383c305721f940c6819901c6215202bc0b701361f92010c02102be1de2010c85b00aa0084220405581a20a143df402180e21f94010882b00ae101c3ad80550f7e026e03986c28043015c010407180ae216c10a8289016e101c3df875b050a0ae412a85cf0caa0084415405780ae0a4c361405782c61d6c04d87470a7e12c4428815f0ef21efc109828110b60a5c2b48845081205bc0b585370b8e17041d285cd05ae057412b825310aa1f9405482b1065201c402b82248137057c3bc82810f7e058c3ad816f0b8217342e383a50962214442d8537042605ac0b282530562026c2048440813721443df885b05ae215404d865082df0a841198709067620aa0b1c4b110a2216c3df853702be1de414080ab02c61d1c0b2c21302d60ad411841638f7e02ac258885110b614dc0af877904260a040b1816b04ad058e258885110b61efc29b815f0ef2084c14085cf0b06170c32a82a110561c24211820f10aa11941a583a7107d057e00286c2816f216c068843f002a15a44038845000a0a4c05b84070ef220ac2e4875a82bb0ae40ec415b90421edc15c87de82b301f436240c7818e194a089c52f0225055e0ab874b0cdd003612787fb0a2e00320abc37706a60e3a069c55b092212140b180d302c2143c1cd83b2808712440214155957a0a3451e83cf146d05260a4851f030a060432e4153818a0dbc06089c08293147c1e982db143104f642585671099027605986df0022009404e4135800a19d2099c79b018a092a035c84d00d62082095c7dd025504663fc86890381020604084608227135c567411182d602ac4e0409f8a36027a085ca9d070a2a92083c459024d03ee20e80e480d301a410b40e580120cd206bc455088d034606880d70fc20aba071c55f0361035e068828b0d5103461408b0501a20a042a0824d08160fdc20380d701c6076c039812101ca02b41dc86050c260a2c3c6878b0f421dac0b786f681cb0e8c1d0828b0f11038e2b3828b0ef5035e06882810a82093420580d705161e0a06bc56705161e1a068c281160a0342039c55300e50356000825d035e27ba032c0650175034614586b8817b1dec2b3877880e7088416180730d8d02ee3c886d0816f102c581409f8a4a14a413b409d8a9e0c64159408f845a159c0564087804e059202bc55109b610741b9855b0a2a06642fb8057058901fe141831e80f72e4415340718a62154426a862880d70c0441740698ada02b2032c10904e9018605383cb0fd9010e0888060806f061c0bb403584ba2762018c06b017204d2014c0b90265008620582f6802b15d42b5885a800b1d34002400f8486055c23540078b462092002c7e1000a00c400a8407006a019401a800500620054203815b00420b8c091823f00fe001c0078407097100860ad8031047e00d4002801501ca101c041820d03ce12e4007c15d089a12da002c03116521f840188015001e0cdc010864d000a0c4c0838242800b00c40078021002a1934002807106be00a426b853f0a6608f424080370a55008625a8005806208fc014800f0062010c00281570069001600a853f0a52038c02184db09620cdc034802106360012034c21b076e11340348b8d09f60814171406984860d1409e830e808708fc01bc21b016e0c3a002c043000a0dc2007c7e1001d00160248069000a0db2007c4b70052003c01b809d006200541958243047e087c04f4037808e010c30d862f102201ea007c09d011e00a40188087001e090c11f822f043e00dc1b682f5013f0dfc25c400f801e010c024861b0c5e0db427f84cc813b12dc0478031047e00542a182ca80f7186c03d862e811f00a400a830d097101ee26d837080531f84018801500520cdc03d8035013e00543498337072a14cc258808f0656127c18a821b08860b8c117847b016e213c0dd81130a1901ee0148031006a01ec171818702161f2416a407b802a0cdc03d81bb013901ee00a833700f6027e25a8485013b109c286407b80fe14fc11f8527029212ba01ac031048500a625b8035006200542a18243047e14a410f821d005100d625b803100f6086411f8243002a12e401a815d0d3a0524226407b896e00c411f824300f6087c10e85290a3a00a60188015082a169425c832b0c9a05740ad802880f700c4121806502b612dc018823f043e090c00a84b906fe0b8c094809e80cb056425c4037862600da018c0090062019433380d080630b84032853301a2)))) (q (q (ReplayFast.packedGroup 6 0x5e04b801680571a240f282e2803b053c23e8339046900160b58004803327d42a68a06802f096c059401184c61d4c0a58792801f1b7c06e400b814602843af4005850e000e04d800300ea2a82001c003001e002c023812708b6026a001c00b001e011c0928017089e003c0028a9d06f2000c08f801900c61b3c4f28351002200b405c838f153628742ff82e70229006648a8913000612442ad81bd018d005e005800f008e049a007c005153a0de40018913122a03cc07a89e514ca02e40628a1d154604240078019002e2a6c173801d00560c8c1e680b5013e0194154840e805700f45a38b5f03960e0a00ec0f50212156c2df801d07ca0f6c063802b090a1244287401d816a02c4138801101a6031a00cc0ff154a0f7c2224017922624542ad802d0016005a007c00301ea002c48989150ab6003c54d802d002f06fc1b48211018d003e00180f314ca27940628aa308ae2a94227800f153e105c0ab400f922a000c07a89130ab627940798a65011a03ac0028a9d06f20d840db8043151e031c2da8593153100164f280b9018a2874551810907c615ea001c661000a006454d89b10016244c48a8109001e02d4058810f13ca0914011801d0112025c532805701da03143ad8aa300761044209841b08ae2a9400180ff153e005c553803f04e22a6401c856303c20694386804f098600ca01fc78f05be03dc092403b821202c40128011016a152405d82090b7e11fc0e7831a801f279400783e3018a2a8a007c9b10212003c4f285df14ca03b400280af003a015c1e68a9d0076178c54f403b821227942ef8a6501da02bc04480250022008c01d8a9901fa16d454781e10712013a01dc109015e00741c3401783ce019a007c9b100322a6c002800f01d627941e6803b018a2a8c1f183db07be2a74552810b0bc62a7c02482ef002e164c54c8055020a075c0178437031218f200bc0eb1362151c489891503c2051c00b803f05be0a94596403f95321a3c082804e802f078407589b114ca03dc07f841f0b7e2a64347804e801f2794084800b0ed20494203818f0fc201a2002c0c7000a006454d8017153e0124177802f090e174418c800f0d4e016a00bc00501d626c400c8a9b15260d541bb863f007e16242828b47154e121c00b84b5153a12345b0400580322a6c04d8661001624540848127024a00144f2808f080a073c05a8697097212dc011801d080100fe2eb8050803326c41ac82ff0716014c00c85930089006602b83590032069c2e5858f06ba0e3c227812b007e1da4023c1090cc100fe08d83fc8033164c54c80570076002c00c80eb0ac2161410688bf0396078421b810101fa287453280950126177a00cc5931532015c1ac803b001600fc2fd820d039610dc00c810101fa2a9450e86a114c900fe1c7844f007d011654c8045008e01241148a65151e0db414f868c80a726c454980530bd22a4c4d8806100a70d642c485f90bfe014c33586a3034e06ac53a8aa7151e04e40f481ed033e2a7c25d82e880c30d645a380c713ca244c48a80c501722a8c50e8061153a01ec1f18697004a0264251809080c30424173820b060a0f3423a8697016a2c14342405786fa0dec55383dd154900e654781d70071013e01d819d00ee069c553804f03be1e0201cc29f007a033414f803d01b209cc2d5843c80170184552800b00da01bc1c1808313622a4c4f280390b52015c0d381ab00e22a3c53280ff028a0674076808d09bd015e01c858900da01bc1c189b1010a2a842e582ab00a62a6c54f83510bcd00e64f2806d00de0e0c4d88061154a002c5a380b9018a287455180970d2e01ec1e68a9d007206d402b407b812e0f8c34b405780ae2a7a030c0610016149c28e806d12262454192866080e3002c293851d0a5201bc48981a7035601ec547406181360f7c330400b8136002c03684570891002e0428aa112262454552806108a22a8c01c8a9d00e2002c0ee8251094501c61f083d90b1900e6036806f010a2a8455283831362020c0388a9f00720d441ac8a9b05de174c063403980e22a7c036806f010a2a841c189b10076020c549837b0072069c0d781ab14ea2a3c0f485f5154e12ec0e9850504c21a8c21a84eb0c0100e6036806f010a2a841c189b101062a4c1bd80530b12163c5a3835d018e0e440fd80390866082c1938a9b091a01fe24384b480e302145508083152601b4037838313620dec175835500e20aac2c48585168e0fcc0da842b067901c60428aa106aa01bc0d381af035629d454785f509760cfc1f985fb03fa0e42030c08515422a9403e89b101062a4c02b8a9f00fe07e414c405781062a4c02b808515420dec038838f0bfa031c5b98053034e06ac0304071810a2a841a883590bce2a6a02bcaa700e200ec0428aa106f601b4489891503ee074c13785fd0bf62dcc21b801904d6031c0818a9914ca01fc50e8a9f012a015c1a88359015e2a6c13882fb0276106204dcaa3018a279203fca9300760214550837b00de0d5414c838f034e06ac2fd80c7151e09ac00c83b514ca0a9454c407181062a4a030c1e9151d015e0298051035603ac0708a8e80ab088c13e404d87d60fb41d881288097121c18a4041829205f2014c029006b035401a402180420014068828b092500860688130802b216c14d885b088201343848015100e00143bc804b0f7e) (q (ReplayFast.packedGroup 5 0xc14a801101f61ae2008c70f083a0394027874d009a1c3c0248b03000600041e6841d084a0a54140852d00a20024029855b05c204b42698363057a01043fc803d007611dc01a814f002210e43a4403d93a200f40aa405395ae01463878001079a1074040404f800600041e6870f00922c0c21283e900490136023870e8093000c14a8161008f002408940438a221cd40648716807b1b8c0fe80ac802f1b7c00b852a807712cc00586f5029e183a01cc2130a760642000c001001900ae00a81fd0e590036001829501790006000800d096204f2006c74d00021d6c00a80091606000c29e84b10a5a00ac1d4860b0c2200343fd85a5094e126402180248057000c14a8281160614b4047801d01b612f40a78281046a171c1c08479001208ac1ff85671092215c20e8166803b053c015847d003a188c2858213078e0eec3dc402b8ace01aa012c2e10075008e01c817f02ea05dc01680e90026112a002c17f028205e2000c74d00060a543ad8001000a01fc308808e8017002c37f80a50ddd001600182e10056000c14a8b0302fe05040ba867d02ee1a240098023004e01bc03c8025015e00b419780290dc500063ad853f0e9a000c14a8281160600040b487f102fe05040ba81e50cfa05dc34480130046009c0a181ff00de01e40578aed07e20fb41cf842907ce009401680350266011439b803d17361bb437586e50b82119400240458e521cac15c8730807b1cdc1d68740804b0174074805e80031d6c3a68001007a000c1708b0300060a5429f80090a5a00e4012848f0a7e2c0c2968adb0099009601c800900da009405783b1012e15dc342403d807a2c0c0cd8128807b000400182e1004b060401e40018eb600040018b0313da03044e082e1025200e4243868280031d6c29f874d160600944f6800101822704084804d010a041a000c0090a7e000c14a8b030a5a279c4f689eb13d2030418189c100020b84026812900fa00e456d84850d090096576802513da030409489c0808704a404b86b2805703140be4005842614e42e683650d96095c24a839f015205b2001c3d50056000c58180050ace1d9a002c043059e2c0c002402b87aa000c02182cf16061d94002c02b0009000e0218b03059e000c58180c28087011c16780430089011e126851b03aa0b3c02488630092011c1678693160621bc39387d28093011c16786931606159c43887d50e4e2192023c3d5059e1e5c2b38794808b22042b988908087159c2b4887e800705ac141802b000500fe215871e807b0b940f1403b82a605f201cc31d030a06044eb400d8c160034308401994ae02e400c40338ffe0432016c67d0231) (ReplayFast.packedGroup 4 0x2c0c001829500020f340088005001a006c005852d057a0acc04e85570a5205641cb8349023a00c405f89d10ee20284382400d803a000c14a800b000a004400083cd16060af415985590aae149436f82bf001a00943fc802305c2035c02180630d6a11dc050802915162a2454689af06062a1a00ec00305c20072014c3cd053a10c401f401f8d120d042588516803b00140088b03003a00a42588517003d00a65818005006d008e29684a70e2500760008b03079a10942f58040801700041e68445000b001420d80110366002c32d80008017001420d8011006500160908001079a2c0c2128003052a023c5818003052a0004008800509620a0400a813d003a1d740e38772800b00041e681dd00060a540008b03000a1ddc41387270f790016002812300220e62002c003052a00445818005011e0b840ac802300c500160088b03000a0c5c0ba80030022012c012400580060a540008b030016009416e82e10ff200140168133005200d4022400b80060a540008b030cfa002c08882e10f720fe40f140358e7e1c9c399400b8016045c0b580ab144e288c510899f06062892015c003160600041e684250049004601d804700060a540088b0300020f3401d842505c200d4024803d0eba02ac0158a18807b0534396403b80060a5400886b8806b))) (q (ReplayFast.packedGroup 3 0x3c258802b0d0a02cc002800b032e0032007c00b000a0004001829505022c0c35c86fd0d7a169c30285cd0f7600e4421400d80060b840f1400780d615a4003400b80160aec005800d090600242dc400d9606003c09b8011003e1fe4006800b049e145c0ba849b001216e42f3827f09ba070402c83d0801f000c006800b160600041e6800f004900360058423001a006c24382ac803700340058521090a16e2006c00b0576000c14a8087002203e2005c00d00060a54008800b005e121c04383188017000c2a5801d001a12042428001079a00440028b03003612c400582b30dbe061c1a481a909fa039c05f808a803b) (q (ReplayFast.packedGroup 2 0x1f9c3bd85c9105d000e21f8675000210243ad840b026a00542b3882f0e7a030a000c00f0a7a003424d8b03000604dc3fc8011000a0e54258800b062a00041e68197050214b40048015027a005c00c82dd05c20cb40998473000e0c040098027044e056a003c3150682001c239400d800600041e68b03052a) (ReplayFast.packedGroup 0 0x15039a10fc33a8001026a00542b380210812102c3ad800300e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21154 : (runProg 6 (evenMask 217) (s21154,get4 s21154 0) p21154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h64 h68 h74 h76 h80 h84 h94 h100 h103 h109 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s21154 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5582,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1200 20),(R Z7155 u74 74),(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u12 Z2258 12),Z3694⟩,⟨⟨(R u71 Z364 71),(R Z5846 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1394,Z7513,Z1394,Z1394⟩,(R u116 Z2590 116),Z4356⟩,⟨⟨(R u7 Z722 7),Z6360,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1729,(R u64 Z2886 64),(R Z4965 u127 127)⟩,⟨⟨(R u20 (R u4 Z976 4) 20),(R Z6885 u74 74),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,(R u7 Z1992 7),Z3328,Z5378⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5662 u36 36) u100 100) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1274 121),Z7219,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 Z2391 126),Z3780⟩,⟨⟨(R u12 Z452 12),Z6048,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7592,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u116 Z2646 116),(R Z4412 u120 120)⟩,⟨⟨(R u80 Z800 80),Z6440,(R u80 Z800 80),(R u80 Z800 80)⟩,Z1779,(R u121 Z2959 121),(R Z5041 u127 127)⟩,⟨⟨Z1073,Z6905,Z1073,Z1073⟩,(R u57 Z2086 57),Z3430,(R (R Z5416 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1339 u74 74) u94 94),Z7252,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,Z2426,Z3854⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z6136 u74 74),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1579,Z7742,Z1579,Z1579⟩,(R (R Z2741 u54 54) u61 61),(R Z4644 u109 109)⟩,⟨⟨(R u65 Z851 65),Z6516,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1895,(R u121 Z3048 121),(R (R (R Z5250 u36 36) u100 100) u109 109)⟩,⟨⟨(R Z1123 u94 94),(R Z7040 u74 74),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2173,Z3563,(R (R Z5452 u36 36) u100 100)⟩⟩,⟨⟨⟨Z296,(R Z5773 u127 127),Z296,Z296⟩,⟨Z1375,Z7311,Z1375,Z1375⟩,(R Z2501 u128 128),Z4256⟩,⟨⟨Z646,Z6232,Z646,Z646⟩,(R u80 Z1649 80),Z2826,(R Z4732 u127 127)⟩,⟨⟨(R Z912 u84 84),Z6620,(R Z912 u84 84),(R Z912 u84 84)⟩,Z1960,(R u64 Z3221 64),Z5321⟩,⟨⟨(R u71 Z1158 71),(R Z7091 u74 74),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2223,Z3613,(R (R (R Z5524 u36 36) u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5597 u36 36) u100 100) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1229 u84 84),(R Z7167 u74 74),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2274,Z3712⟩,⟨⟨Z387,(R (R Z5851 u120 120) u127 127),Z387,Z387⟩,⟨(R u20 Z1403 20),Z7549,(R u20 Z1403 20),(R u20 Z1403 20)⟩,Z2605,(R Z4368 u127 127)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6380,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1744,(R u57 Z2946 57),(R (R (R Z4999 u36 36) u100 100) u120 120)⟩,⟨⟨(R u20 (R u4 Z987 4) 20),(R Z6890 u74 74),(R u20 (R u4 Z987 4) 20),(R u20 (R u4 Z987 4) 20)⟩,(R u7 Z1997 7),Z3375,(R Z5382 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5668 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1280 121),Z7224,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2401,Z3786⟩,⟨⟨Z493,Z6064,Z493,Z493⟩,⟨(R Z1495 u94 94),Z7598,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2655,(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z6460,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,(R Z1791 u3 3),(R u121 Z2963 121),Z5193⟩,⟨⟨Z1077,Z6912,Z1077,Z1077⟩,(R u121 Z2112 121),Z3445,Z5427⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5692 u36 36) u100 100) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1347,Z7261,Z1347,Z1347⟩,(R (R (R Z2451 u103 103) u109 109) u127 127),Z3875⟩,⟨⟨(R (R u12 Z569 12) u16 16),Z6172,(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨Z1584,Z7814,Z1584,Z1584⟩,Z2766,Z4688⟩,⟨⟨Z864,Z6536,Z864,Z864⟩,(R (R Z1919 u103 103) u109 109),(R u116 Z3105 116),(R Z5286 u109 109)⟩,⟨⟨(R Z1128 u94 94),(R Z7044 u74 74),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2187 u74 74),Z3569,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5787 u120 120) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1379,Z7334,Z1379,Z1379⟩,(R u121 Z2538 121),Z4280⟩,⟨⟨(R Z651 u109 109),Z6252,(R Z651 u109 109),(R Z651 u109 109)⟩,(R u1 Z1666 1),Z2836,Z4931⟩,⟨⟨Z917,Z6644,Z917,Z917⟩,Z1969,(R u64 (R u62 Z3267 62) 64),Z5336⟩,⟨⟨(R u71 Z1167 71),(R Z7100 u74 74),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2233,Z3635,Z5547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5650 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7177,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R (R Z2292 u76 76) u100 100),Z3719⟩,⟨⟨(R u1 Z404 1),(R (R Z5867 u120 120) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1424,Z7577,Z1424,Z1424⟩,(R Z2634 u52 52),Z4388⟩,⟨⟨(R u71 Z745 71),Z6408,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1757,(R u121 Z2951 121),Z5016⟩,⟨⟨Z1044,(R Z6894 u74 74),Z1044,Z1044⟩,(R (R Z2053 u8 8) u36 36),Z3382,(R Z5402 u127 127)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R (R Z5672 u36 36) u100 100) u109 109),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7234,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2407,Z3821⟩,⟨⟨(R Z541 u76 76),Z6100,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1553,Z7637,Z1553,Z1553⟩,(R u116 Z2694 116),(R Z4560 u109 109)⟩,⟨⟨(R u1 Z814 1),Z6476,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1816 u100 100) u103 103),(R u126 (R u121 Z2997 121) 126),(R Z5207 u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6961,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2125 121),Z3501,Z5436⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R (R (R Z5699 u36 36) u100 100) u120 120),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,⟨Z1359,Z7267,Z1359,Z1359⟩,Z2459,Z4116⟩,⟨⟨Z609,Z6192,Z609,Z609⟩,(R Z1603 u127 127),(R u126 Z2803 126),(R Z4707 u127 127)⟩,⟨⟨Z882,Z6568,Z882,Z882⟩,Z1924,(R u126 (R u121 Z3155 121) 126),(R Z5295 u120 120)⟩,⟨⟨(R u7 Z1137 7),(R Z7050 u74 74),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2196,Z3575,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5810 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1386,Z7489,Z1386,Z1386⟩,(R u121 Z2547 121),Z4300⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z6268,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,(R u65 Z1694 65),Z2850,Z4946⟩,⟨⟨(R Z964 u84 84),Z6664,(R Z964 u84 84),(R Z964 u84 84)⟩,Z1974,(R u64 (R u62 Z3277 62) 64),(R (R Z5352 u36 36) u100 100)⟩,⟨⟨(R u71 Z1174 71),(R Z7114 u74 74),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2239,Z3649,(R Z5562 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5654 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1265 121),Z7204,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2318 u46 46) u61 61),Z3756⟩,⟨⟨(R u65 Z428 65),(R (R Z5872 u120 120) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7588,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u116 Z2642 116),Z4402⟩,⟨⟨(R u71 Z751 71),Z6424,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1761 u100 100),(R u121 Z2955 121),(R Z5020 u127 127)⟩,⟨⟨Z1058,(R Z6898 u74 74),Z1058,Z1058⟩,(R (R (R Z2079 u100 100) u103 103) u120 120),Z3388,(R Z5412 u120 120)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5679 u36 36) u100 100) u127 127),Z194,Z194⟩,⟨(R (R Z1314 u30 30) u58 58),Z7242,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2413,Z3830⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z6120 u74 74),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1566,Z7708,Z1566,Z1566⟩,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),Z4608⟩,⟨⟨(R u65 Z843 65),Z6496,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1879,(R u57 Z3033 57),Z5231⟩,⟨⟨Z1114,Z6996,Z1114,Z1114⟩,(R (R Z2159 u46 46) u58 58),Z3519,(R (R Z5444 u36 36) u100 100)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5705 u36 36) u100 100) u120 120),Z290,Z290⟩,⟨Z1369,Z7289,Z1369,Z1369⟩,(R u80 Z2489 80),Z4228⟩,⟨⟨Z623,Z6212,Z623,Z623⟩,(R u64 Z1615 64),(R u126 Z2816 126),(R Z4718 u127 127)⟩,⟨⟨Z908,Z6584,Z908,Z908⟩,Z1937,(R u126 Z3207 126),(R Z5309 u127 127)⟩,⟨⟨(R u7 Z1145 7),(R Z7083 u74 74),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2217,Z3608,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5832 u109 109) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,Z7494,Z1390,Z1390⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4319⟩,⟨⟨Z705,Z6284,Z705,Z705⟩,(R u65 Z1701 65),(R (R Z2874 u103 103) u120 120),Z4950⟩,⟨⟨Z969,Z6688,Z969,Z969⟩,(R u7 Z1984 7),Z3318,(R (R (R Z5360 u36 36) u100 100) u120 120)⟩,⟨⟨(R u20 Z1183 20),(R Z7134 u74 74),(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u12 Z2246 12),Z3665,Z5577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5583 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1206 u8 8),(R Z7158 u74 74),(R Z1206 u8 8),(R Z1206 u8 8)⟩,(R u12 Z2261 12),Z3696⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5847 u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u20 Z1396 20),Z7515,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u116 Z2598 116),(R Z4360 u120 120)⟩,⟨⟨(R u7 Z723 7),Z6364,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1734 u2 2) u36 36),(R u64 Z2887 64),Z4975⟩,⟨⟨(R u20 (R u4 Z978 4) 20),(R Z6887 u74 74),(R u20 (R u4 Z978 4) 20),(R u20 (R u4 Z978 4) 20)⟩,(R u7 Z1993 7),Z3339,(R Z5379 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5663 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1276 121),Z7220,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2393 126),Z3782⟩,⟨⟨(R u12 Z453 12),Z6052,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1484,Z7593,Z1484,Z1484⟩,(R u116 Z2647 116),Z4416⟩,⟨⟨(R u80 Z804 80),Z6448,(R u80 Z804 80),(R u80 Z804 80)⟩,(R (R Z1787 u3 3) u36 36),(R u121 Z2960 121),(R Z5050 u127 127)⟩,⟨⟨Z1074,Z6906,Z1074,Z1074⟩,(R u57 Z2089 57),Z3433,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5688 u36 36) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1340 u74 74) u94 94),Z7253,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,Z2427,Z3861⟩,⟨⟨(R u12 (R u4 Z560 4) 12),(R Z6148 u74 74),(R u12 (R u4 Z560 4) 12),(R u12 (R u4 Z560 4) 12)⟩,⟨Z1580,Z7743,Z1580,Z1580⟩,Z2755,(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R u65 Z853 65),Z6520,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1897,(R u121 Z3058 121),(R (R Z5251 u36 36) u100 100)⟩,⟨⟨(R Z1124 u94 94),(R Z7041 u74 74),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2183,Z3564,(R (R (R Z5453 u36 36) u100 100) u127 127)⟩⟩,⟨⟨⟨Z297,(R Z5780 u120 120),Z297,Z297⟩,⟨Z1376,Z7320,Z1376,Z1376⟩,(R u57 Z2512 57),Z4260⟩,⟨⟨(R Z647 u109 109),Z6240,(R Z647 u109 109),(R Z647 u109 109)⟩,(R (R Z1654 u94 94) u128 128),Z2827,Z4921⟩,⟨⟨(R Z913 u84 84),Z6628,(R Z913 u84 84),(R Z913 u84 84)⟩,Z1962,Z3231,Z5323⟩,⟨⟨(R u71 Z1161 71),(R Z7096 u74 74),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2224,Z3620,(R (R Z5525 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5631 u109 109) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7169 u74 74),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2280,Z3713⟩,⟨⟨(R u1 Z389 1),(R Z5852 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z7558,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,Z2611,(R (R Z4376 u36 36) u100 100)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6392,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1746,(R u57 Z2947 57),(R (R Z5000 u36 36) u100 100)⟩,⟨⟨(R (R u20 Z992 20) u52 52),(R Z6891 u74 74),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,Z2030,Z3376,(R Z5387 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5669 u36 36) u100 100) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1282,Z7226,Z1282,Z1282⟩,Z2402,Z3789⟩,⟨⟨(R u12 Z503 12),Z6068,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1496 u94 94),Z7601,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2658,(R (R Z4500 u36 36) u100 100)⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z6464,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,Z1805,(R u121 Z2964 121),Z5194⟩,⟨⟨Z1079,Z6913,Z1079,Z1079⟩,(R u121 Z2117 121),Z3446,(R Z5430 u127 127)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5695 u36 36) u100 100) u120 120),Z247,Z247⟩,⟨Z1349,Z7262,Z1349,Z1349⟩,(R (R Z2452 u103 103) u127 127),Z3881⟩,⟨⟨Z599,Z6180,Z599,Z599⟩,Z1600,Z2767,(R Z4700 u120 120)⟩,⟨⟨(R u20 Z875 20),Z6548,(R u20 Z875 20),(R u20 Z875 20)⟩,(R (R Z1921 u103 103) u109 109),(R u116 Z3106 116),(R Z5287 u109 109)⟩,⟨⟨Z1129,(R Z7047 u74 74),Z1129,Z1129⟩,(R Z2188 u74 74),Z3570,(R Z5484 u109 109)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5792 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1381,Z7346,Z1381,Z1381⟩,(R u121 Z2541 121),(R Z4284 u109 109)⟩,⟨⟨Z652,Z6256,Z652,Z652⟩,(R u1 Z1672 1),Z2839,Z4932⟩,⟨⟨(R u20 Z926 20),Z6652,(R u20 Z926 20),(R u20 Z926 20)⟩,Z1971,(R u64 (R u62 Z3268 62) 64),(R Z5337 u120 120)⟩,⟨⟨(R u71 Z1169 71),(R Z7102 u74 74),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2236,Z3642,Z5555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5651 u120 120) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1239 57),Z7178,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2293 u76 76) u100 100),Z3733⟩,⟨⟨(R u1 Z405 1),(R Z5869 u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1427,Z7578,Z1427,Z1427⟩,(R Z2635 u52 52),(R Z4390 u109 109)⟩,⟨⟨(R u71 Z746 71),Z6410,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1758,(R u121 Z2952 121),Z5017⟩,⟨⟨Z1046,(R Z6895 u74 74),Z1046,Z1046⟩,(R (R Z2055 u8 8) u36 36),Z3384,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5673 u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7238,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2408,Z3823⟩,⟨⟨(R Z543 u76 76),(R Z6104 u74 74),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1554,Z7638,Z1554,Z1554⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),Z4564⟩,⟨⟨(R u1 Z817 1),Z6480,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1817 u103 103),(R u126 (R u121 Z2998 121) 126),(R (R Z5210 u36 36) u100 100)⟩,⟨⟨Z1103,Z6976,Z1103,Z1103⟩,(R Z2131 u109 109),Z3503,Z5439⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R (R (R Z5701 u36 36) u100 100) u127 127),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,⟨Z1363,Z7278,Z1363,Z1363⟩,(R u80 Z2484 80),Z4192⟩,⟨⟨Z615,Z6196,Z615,Z615⟩,(R Z1604 u127 127),(R u126 Z2806 126),(R Z4708 u127 127)⟩,⟨⟨Z895,Z6572,Z895,Z895⟩,Z1925,(R u126 (R u121 Z3157 121) 126),(R Z5302 u127 127)⟩,⟨⟨(R u7 Z1139 7),(R Z7052 u74 74),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2198,Z3579,(R Z5500 u120 120)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5828 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1387,Z7490,Z1387,Z1387⟩,(R u121 Z2548 121),(R Z4304 u120 120)⟩,⟨⟨(R u80 Z680 80),Z6272,(R u80 Z680 80),(R u80 Z680 80)⟩,(R u65 Z1695 65),Z2851,Z4947⟩,⟨⟨(R Z966 u84 84),Z6672,(R Z966 u84 84),(R Z966 u84 84)⟩,Z1975,(R u64 (R u62 Z3278 62) 64),(R (R Z5353 u36 36) u100 100)⟩,⟨⟨(R u71 Z1175 71),(R Z7124 u74 74),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2240,Z3651,(R (R Z5563 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5655 u36 36) u100 100) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1268 121),Z7216,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u126 Z2386 126),Z3763⟩,⟨⟨(R u65 Z430 65),(R Z6030 u74 74),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1446 u76 76) u84 84),Z7589,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R u116 Z2643 116),Z4404⟩,⟨⟨(R u80 Z787 80),Z6428,(R u80 Z787 80),(R u80 Z787 80)⟩,(R Z1762 u100 100),(R u121 Z2956 121),Z5022⟩,⟨⟨Z1067,(R Z6900 u74 74),Z1067,Z1067⟩,(R (R Z2080 u103 103) u120 120),Z3390,Z5413⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5680 u36 36) u100 100) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1316,Z7244,Z1316,Z1316⟩,Z2415,Z3833⟩,⟨⟨(R u12 Z549 12),(R Z6124 u74 74),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1574,Z7715,Z1574,Z1574⟩,Z2719,(R Z4620 u127 127)⟩,⟨⟨(R u65 Z845 65),Z6500,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1888,(R u57 Z3034 57),(R Z5234 u127 127)⟩,⟨⟨Z1115,Z6998,Z1115,Z1115⟩,(R (R Z2161 u46 46) u58 58),Z3524,(R (R Z5447 u36 36) u100 100)⟩⟩,⟨⟨⟨Z293,(R (R (R (R Z5706 u36 36) u100 100) u120 120) u127 127),Z293,Z293⟩,⟨Z1370,Z7291,Z1370,Z1370⟩,(R u80 Z2493 80),Z4240⟩,⟨⟨Z625,Z6216,Z625,Z625⟩,Z1637,(R u126 Z2818 126),(R Z4720 u127 127)⟩,⟨⟨Z909,Z6588,Z909,Z909⟩,Z1951,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z5311 u120 120) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R Z7084 u74 74),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2219,Z3609,(R Z5513 u109 109)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z5834 u109 109) u127 127),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1391,Z7497,Z1391,Z1391⟩,(R (R Z2585 u54 54) u58 58),(R Z4340 u109 109)⟩,⟨⟨(R u7 Z716 7),Z6292,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1703 65),(R (R (R Z2875 u103 103) u120 120) u127 127),(R Z4951 u127 127)⟩,⟨⟨(R u20 Z971 20),Z6700,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u7 Z1986 7),Z3319,(R (R (R Z5362 u36 36) u100 100) u127 127)⟩,⟨⟨(R u20 Z1189 20),(R Z7141 u74 74),(R u20 Z1189 20),(R u20 Z1189 20)⟩,(R u12 Z2249 12),Z3689,(R Z5578 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5585 u120 120) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1210,(R Z7159 u74 74),Z1210,Z1210⟩,Z2269,Z3707⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5849 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u12 Z1397 12),Z7518,(R u12 Z1397 12),(R u12 Z1397 12)⟩,(R u116 Z2599 116),Z4364⟩,⟨⟨(R u7 Z725 7),Z6368,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1735 u2 2) u36 36),Z2888,(R (R Z4991 u36 36) u100 100)⟩,⟨⟨(R u20 (R u4 Z982 4) 20),(R Z6888 u74 74),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,(R u7 Z1995 7),Z3372,Z5380⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5665 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1277 121),Z7222,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2394 126),Z3783⟩,⟨⟨(R u12 Z456 12),Z6056,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1487,Z7594,Z1487,Z1487⟩,(R u116 Z2648 116),(R Z4418 u127 127)⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z6452,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,(R (R Z1788 u3 3) u36 36),(R u121 Z2961 121),(R Z5053 u127 127)⟩,⟨⟨Z1075,Z6909,Z1075,Z1075⟩,(R u57 Z2093 57),Z3439,Z5422⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5690 u36 36) u100 100) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,Z7254,Z1341,Z1341⟩,(R (R (R Z2448 u103 103) u109 109) u127 127),Z3866⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z6160 u74 74),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1581,Z7754,Z1581,Z1581⟩,Z2761,(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u65 Z854 65),Z6524,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1903,(R u121 Z3059 121),(R (R Z5254 u36 36) u100 100)⟩,⟨⟨(R Z1126 u94 94),(R Z7042 u74 74),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2185 u74 74),Z3566,(R Z5463 u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5782 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1377,Z7322,Z1377,Z1377⟩,(R u57 Z2518 57),(R (R Z4268 u36 36) u100 100)⟩,⟨⟨(R Z649 u109 109),Z6244,(R Z649 u109 109),(R Z649 u109 109)⟩,Z1659,Z2830,Z4922⟩,⟨⟨(R Z914 u84 84),Z6632,(R Z914 u84 84),(R Z914 u84 84)⟩,Z1966,(R u64 (R u62 Z3265 62) 64),(R Z5324 u120 120)⟩,⟨⟨(R u71 Z1163 71),(R Z7097 u74 74),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2225,Z3632,(R (R (R Z5529 u36 36) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z5648,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7171 u74 74),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R (R Z2290 u76 76) u100 100),Z3715⟩,⟨⟨(R u1 Z392 1),(R Z5857 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z7561,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,Z2613,Z4380⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6400,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1755,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5001 u36 36) u100 100) u127 127)⟩,⟨⟨Z1023,(R Z6892 u74 74),Z1023,Z1023⟩,Z2044,Z3378,(R (R Z5394 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5670 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1288,Z7227,Z1288,Z1288⟩,Z2403,Z3806⟩,⟨⟨(R Z519 u3 3),Z6076,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1497 u94 94),Z7602,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2659,(R (R (R Z4502 u36 36) u100 100) u120 120)⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z6468,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,(R (R Z1813 u100 100) u103 103),(R u126 (R u121 Z2992 121) 126),(R (R Z5196 u36 36) u100 100)⟩,⟨⟨Z1082,Z6918,Z1082,Z1082⟩,(R u121 Z2119 121),Z3454,(R (R Z5431 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5697 u36 36) u100 100) u127 127),Z267,Z267⟩,⟨Z1352,Z7264,Z1352,Z1352⟩,(R (R (R Z2453 u103 103) u109 109) u127 127),Z4068⟩,⟨⟨Z602,Z6184,Z602,Z602⟩,(R Z1601 u127 127),Z2770,Z4704⟩,⟨⟨(R u20 Z877 20),Z6552,(R u20 Z877 20),(R u20 Z877 20)⟩,(R Z1922 u109 109),(R u116 Z3117 116),(R (R Z5289 u109 109) u120 120)⟩,⟨⟨(R u7 Z1132 7),(R Z7048 u74 74),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2189,Z3572,(R (R Z5487 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5795 u109 109) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,Z7350,Z1384,Z1384⟩,(R u121 Z2542 121),Z4288⟩,⟨⟨Z657,Z6260,Z657,Z657⟩,(R u65 Z1689 65),Z2848,Z4933⟩,⟨⟨(R Z943 u3 3),Z6656,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1972,(R u64 (R u62 Z3275 62) 64),Z5348⟩,⟨⟨(R u71 Z1171 71),(R Z7103 u74 74),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2237,Z3644,(R Z5558 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5652 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1242 57),Z7202,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2294 u76 76) u100 100),Z3737⟩,⟨⟨(R u65 Z424 65),(R (R Z5870 u120 120) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1433,Z7581,Z1433,Z1433⟩,(R Z2637 u52 52),(R Z4392 u109 109)⟩,⟨⟨(R u71 Z748 71),Z6412,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1759 u100 100),(R u121 Z2953 121),(R Z5018 u120 120)⟩,⟨⟨Z1047,(R Z6896 u74 74),Z1047,Z1047⟩,(R (R (R Z2077 u100 100) u103 103) u120 120),Z3385,(R Z5409 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5677 u36 36) u100 100) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1312 u58 58),Z7240,(R Z1312 u58 58),(R Z1312 u58 58)⟩,Z2411,Z3824⟩,⟨⟨(R Z544 u76 76),(R Z6108 u74 74),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1557,Z7649,Z1557,Z1557⟩,(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R Z4580 u120 120)⟩,⟨⟨(R u1 Z823 1),Z6484,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1871,(R u57 Z3029 57),Z5216⟩,⟨⟨Z1105,Z6993,Z1105,Z1105⟩,Z2151,Z3505,(R Z5442 u127 127)⟩⟩,⟨⟨⟨(R Z271 u8 8),(R (R (R Z5702 u36 36) u100 100) u120 120),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1364,Z7279,Z1364,Z1364⟩,Z2485,Z4216⟩,⟨⟨Z620,Z6200,Z620,Z620⟩,(R Z1605 u127 127),(R u126 Z2807 126),(R Z4712 u120 120)⟩,⟨⟨Z899,Z6576,Z899,Z899⟩,Z1928,(R u126 Z3197 126),(R Z5307 u120 120)⟩,⟨⟨(R u7 Z1141 7),(R Z7055 u74 74),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2207,Z3589,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z5829 u109 109) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1388,Z7491,Z1388,Z1388⟩,Z2560,Z4308⟩,⟨⟨(R u80 Z693 80),Z6276,(R u80 Z693 80),(R u80 Z693 80)⟩,(R u65 Z1698 65),(R (R (R Z2872 u103 103) u120 120) u127 127),Z4948⟩,⟨⟨(R Z967 u84 84),Z6676,(R Z967 u84 84),(R Z967 u84 84)⟩,Z1976,(R u64 (R u62 Z3279 62) 64),(R (R Z5357 u36 36) u100 100)⟩,⟨⟨Z1177,(R Z7132 u74 74),Z1177,Z1177⟩,Z2241,Z3661,(R (R Z5565 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5656 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1270 121),Z7217,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 Z2388 126),Z3775⟩,⟨⟨(R u65 Z431 65),(R Z6032 u74 74),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z7590,Z1447,Z1447⟩,(R u116 Z2644 116),Z4406⟩,⟨⟨(R u80 Z788 80),Z6432,(R u80 Z788 80),(R u80 Z788 80)⟩,(R Z1764 u100 100),(R u121 Z2957 121),(R Z5029 u109 109)⟩,⟨⟨Z1070,Z6903,Z1070,Z1070⟩,(R (R (R Z2081 u100 100) u103 103) u120 120),Z3425,(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5683 u36 36) u100 100) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1336 u94 94),Z7245,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2418,Z3835⟩,⟨⟨(R u12 Z550 12),(R Z6128 u74 74),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1577,Z7727,Z1577,Z1577⟩,Z2735,(R Z4636 u109 109)⟩,⟨⟨(R u65 Z847 65),Z6508,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1893,(R u121 Z3046 121),Z5243⟩,⟨⟨Z1118,(R Z7037 u74 74),Z1118,Z1118⟩,Z2163,Z3531,(R (R Z5449 u36 36) u100 100)⟩⟩,⟨⟨⟨Z294,(R (R (R Z5707 u36 36) u100 100) u127 127),Z294,Z294⟩,⟨Z1372,Z7308,Z1372,Z1372⟩,(R u80 Z2495 80),(R Z4244 u120 120)⟩,⟨⟨Z626,Z6220,Z626,Z626⟩,(R u80 Z1638 80),(R Z2821 u120 120),(R Z4724 u120 120)⟩,⟨⟨Z910,Z6592,Z910,Z910⟩,Z1954,(R u64 Z3219 64),(R (R Z5315 u36 36) u100 100)⟩,⟨⟨(R u7 Z1148 7),(R Z7086 u74 74),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2220,Z3610,Z5517⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z5836 u109 109) u120 120) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1392,Z7503,Z1392,Z1392⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4344⟩,⟨⟨(R u7 Z719 7),Z6352,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1706,(R (R (R Z2876 u103 103) u120 120) u127 127),Z4953⟩,⟨⟨(R u20 (R u4 Z973 4) 20),Z6708,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,(R u7 Z1987 7),Z3322,Z5376⟩,⟨⟨(R u20 Z1195 20),(R Z7146 u74 74),(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u12 Z2252 12),Z3690,(R Z5580 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5595 u36 36) u100 100) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1222,(R Z7163 u74 74),Z1222,Z1222⟩,Z2271,Z3710⟩,⟨⟨(R u71 Z370 71),(R Z5850 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u20 (R u12 Z1402 12) 20),Z7543,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,(R u116 Z2602 116),(R Z4367 u127 127)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6376,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1743,(R u57 Z2945 57),(R (R Z4995 u36 36) u100 100)⟩,⟨⟨(R u20 (R u4 Z984 4) 20),(R Z6889 u74 74),(R u20 (R u4 Z984 4) 20),(R u20 (R u4 Z984 4) 20)⟩,(R u7 Z1996 7),Z3373,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5667 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1279 121),Z7223,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2396 u109 109),Z3784⟩,⟨⟨Z459,Z6060,Z459,Z459⟩,⟨Z1490,Z7596,Z1490,Z1490⟩,(R u116 Z2649 116),(R Z4420 u127 127)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z6456,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,(R (R Z1790 u3 3) u36 36),(R u121 Z2962 121),(R (R Z5055 u120 120) u127 127)⟩,⟨⟨Z1076,Z6911,Z1076,Z1076⟩,(R u57 Z2095 57),Z3443,(R Z5423 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5691 u36 36) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1346,Z7256,Z1346,Z1346⟩,(R (R Z2449 u103 103) u109 109),Z3868⟩,⟨⟨(R u12 (R u4 Z566 4) 12),(R Z6168 u74 74),(R u12 (R u4 Z566 4) 12),(R u12 (R u4 Z566 4) 12)⟩,⟨Z1582,Z7808,Z1582,Z1582⟩,Z2764,Z4668⟩,⟨⟨(R u65 Z856 65),Z6532,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1918 u103 103) u109 109),(R u121 Z3060 121),(R (R (R Z5255 u36 36) u100 100) u120 120)⟩,⟨⟨(R Z1127 u94 94),(R Z7043 u74 74),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2186 u74 74),Z3568,Z5477⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),(R Z5785 u127 127),(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨Z1378,Z7325,Z1378,Z1378⟩,(R u121 Z2535 121),Z4272⟩,⟨⟨(R Z650 u109 109),Z6248,(R Z650 u109 109),(R Z650 u109 109)⟩,(R u1 Z1663 1),Z2834,Z4927⟩,⟨⟨(R Z916 u84 84),Z6636,(R Z916 u84 84),(R Z916 u84 84)⟩,Z1968,(R u64 (R u62 Z3266 62) 64),(R Z5326 u127 127)⟩,⟨⟨(R u71 Z1165 71),(R Z7099 u74 74),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2226,Z3633,(R (R (R Z5531 u36 36) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5649 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7175,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2291 u76 76),Z3716⟩,⟨⟨(R u1 Z398 1),(R Z5863 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1421,Z7568,Z1421,Z1421⟩,Z2632,Z4384⟩,⟨⟨(R u71 Z742 71),Z6404,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1756,(R u121 Z2950 121),Z5015⟩,⟨⟨Z1032,(R Z6893 u74 74),Z1032,Z1032⟩,(R (R Z2052 u8 8) u36 36),Z3380,(R Z5400 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5671 u36 36) u100 100) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1302,Z7228,Z1302,Z1302⟩,Z2404,Z3818⟩,⟨⟨(R Z540 u76 76),Z6092,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1498 u94 94),Z7604,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2665,(R (R (R Z4510 u36 36) u100 100) u127 127)⟩,⟨⟨Z811,Z6472,Z811,Z811⟩,(R (R Z1814 u100 100) u103 103),(R u126 (R u121 Z2996 121) 126),Z5198⟩,⟨⟨Z1088,Z6956,Z1088,Z1088⟩,(R u121 Z2123 121),Z3456,(R Z5435 u109 109)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R (R Z5698 u36 36) u100 100),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨Z1358,Z7266,Z1358,Z1358⟩,Z2454,(R (R Z4076 u36 36) u100 100)⟩,⟨⟨Z606,Z6188,Z606,Z606⟩,(R Z1602 u127 127),Z2771,(R Z4706 u127 127)⟩,⟨⟨(R u20 Z879 20),Z6560,(R u20 Z879 20),(R u20 Z879 20)⟩,(R (R Z1923 u103 103) u109 109),(R Z3120 u128 128),Z5292⟩,⟨⟨(R u7 Z1135 7),(R Z7049 u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2194,Z3574,Z5490⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5808 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1385,Z7359,Z1385,Z1385⟩,(R u121 Z2544 121),Z4292⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z6264,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,(R u65 Z1692 65),Z2849,Z4937⟩,⟨⟨Z956,Z6660,Z956,Z956⟩,Z1973,(R u64 (R u62 Z3276 62) 64),(R Z5349 u120 120)⟩,⟨⟨(R u71 Z1172 71),(R Z7107 u74 74),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2238,Z3645,(R Z5561 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5653 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1248 57),Z7203,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2310,Z3754⟩,⟨⟨(R u65 Z427 65),(R Z5871 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z7584,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u116 Z2640 116),Z4396⟩,⟨⟨(R u71 Z749 71),Z6416,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1760 u100 100),(R u121 Z2954 121),Z5019⟩,⟨⟨Z1049,(R Z6897 u74 74),Z1049,Z1049⟩,(R (R Z2078 u100 100) u103 103),Z3386,(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5678 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7241,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2412,Z3825⟩,⟨⟨Z545,(R Z6116 u74 74),Z545,Z545⟩,⟨Z1560,Z7688,Z1560,Z1560⟩,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R Z4592 u109 109)⟩,⟨⟨(R u65 Z840 65),Z6492,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1876,(R u57 Z3031 57),(R (R Z5223 u36 36) u100 100)⟩,⟨⟨Z1112,Z6995,Z1112,Z1112⟩,(R (R Z2157 u46 46) u58 58),Z3512,(R (R Z5443 u36 36) u100 100)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5704 u36 36) u100 100) u127 127),Z289,Z289⟩,⟨Z1365,Z7283,Z1365,Z1365⟩,(R u80 Z2487 80),(R Z4224 u109 109)⟩,⟨⟨Z621,Z6208,Z621,Z621⟩,Z1606,(R u126 Z2815 126),Z4716⟩,⟨⟨Z907,Z6580,Z907,Z907⟩,Z1931,(R u126 Z3198 126),Z5308⟩,⟨⟨(R u7 Z1143 7),(R Z7082 u74 74),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2212,Z3593,Z5504⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5831 u109 109) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1389,Z7492,Z1389,Z1389⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4316⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z6280,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,(R u65 Z1700 65),(R (R Z2873 u120 120) u127 127),(R Z4949 u120 120)⟩,⟨⟨(R Z968 u84 84),Z6680,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u7 Z1981 7),(R u64 (R u62 Z3280 62) 64),(R (R Z5358 u36 36) u100 100)⟩,⟨⟨Z1182,(R Z7133 u74 74),Z1182,Z1182⟩,Z2242,Z3663,Z5568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5660 u36 36) u100 100) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1271 121),Z7218,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2390 126),Z3778⟩,⟨⟨(R Z436 u74 74),Z6036,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1461,Z7591,Z1461,Z1461⟩,(R u116 Z2645 116),Z4408⟩,⟨⟨(R u80 Z794 80),Z6436,(R u80 Z794 80),(R u80 Z794 80)⟩,Z1765,(R u121 Z2958 121),(R (R Z5035 u109 109) u127 127)⟩,⟨⟨Z1072,Z6904,Z1072,Z1072⟩,Z2083,Z3427,(R Z5415 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5684 u36 36) u100 100) u109 109) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1337 u74 74) u94 94),Z7247,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,Z2425,Z3841⟩,⟨⟨(R u12 (R u4 Z554 4) 12),(R Z6132 u74 74),(R u12 (R u4 Z554 4) 12),(R u12 (R u4 Z554 4) 12)⟩,⟨Z1578,Z7738,Z1578,Z1578⟩,Z2738,(R (R Z4640 u109 109) u120 120)⟩,⟨⟨(R u65 Z849 65),Z6512,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1894,(R u121 Z3047 121),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨Z1121,(R Z7039 u74 74),Z1121,Z1121⟩,Z2164,Z3550,(R (R (R Z5451 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨Z295,(R Z5771 u120 120),Z295,Z295⟩,⟨Z1373,Z7309,Z1373,Z1373⟩,(R u80 Z2498 80),Z4248⟩,⟨⟨Z631,Z6224,Z631,Z631⟩,(R u80 Z1640 80),Z2825,(R (R Z4728 u120 120) u127 127)⟩,⟨⟨(R Z911 u84 84),Z6600,(R Z911 u84 84),(R Z911 u84 84)⟩,Z1957,(R u64 Z3220 64),Z5317⟩,⟨⟨(R u7 Z1149 7),(R Z7088 u74 74),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2222,Z3611,(R (R Z5521 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5844 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,Z7512,Z1393,Z1393⟩,(R u116 Z2589 116),Z4354⟩,⟨⟨(R u7 Z720 7),Z6356,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1712,(R (R Z2877 u103 103) u127 127),Z4956⟩,⟨⟨(R u20 Z975 20),(R Z6884 u74 74),(R u20 Z975 20),(R u20 Z975 20)⟩,(R u7 Z1990 7),Z3326,Z5377⟩,⟨⟨Z1197,(R Z7147 u74 74),Z1197,Z1197⟩,(R u12 Z2255 12),Z3691,(R Z5581 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21154 ok21154)
