import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s32463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 7674737335355692335136) (lf 90117)) (node (lf 15101075617) (lf 1026906483658948636) (lf 15101075617) (lf 15101075617)) (node (lf 44535388921925) (lf 1080981565829988404) (lf 44535388921925) (lf 44535388921925)) (node (lf 8120999977) (lf 1103490771094913056) (lf 8120999977) (lf 8120999977))) (node (node (lf 1269899) (lf 94563100622859) (lf 972891881070067792) (lf 1269899)) (node (lf 1417261) (lf 981884780365135912) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406084) (lf 9150639002936354357302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974899) (lf 828750301493461000) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1144019866924613643) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 864785690750517292) (lf 1466531) (lf 1466531)) (node (lf 122610379350171) (lf 1144031961552699468) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260675) (lf 6125012663782550487052) (lf 3260675) (lf 3260675))) (node (node (lf 10671595675) (lf 1144046255204073483) (lf 10671595675) (lf 10671595675)) (node (lf 14161584323) (lf 9150566939844758159404) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764448) (lf 8855473106447699329120) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473717) (lf 7674737328758622568468) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3359103) (lf 101166210334758) (lf 1335431)) (node (lf 1351717) (lf 8265123215508996046876) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 1035953265466703924) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962059) (lf 1103489672657010736) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 253969) (lf 5100699659) (lf 8781623064364780814404) (lf 253969)) (node (lf 96768634421388) (lf 1116998268757737512) (lf 96768634421388) (lf 96768634421388)) (node (lf 119311441748167) (lf 8265096213702441074752) (lf 119311441748167) (lf 119311441748167)) (node (lf 2040053) (lf 7674593206973476683784) (lf 2040053) (lf 2040053))) (node (node (lf 10537312389) (lf 981901273039798283) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 8043600165833586163756) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 8486466160781729382484) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 7453277316283856453644) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 1144000075715117084) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358554259650) (lf 9150666019036560490540) (lf 125358554259650) (lf 125358554259650)) (node (lf 15504007363) (lf 9372026979807314968678) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 882806692101259286) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 1008892087498440732) (lf 8781587019075087368230) (lf 4630618117)) (node (lf 56628540137507) (lf 9150620974244193681436) (lf 56628540137507) (lf 56628540137507)) (node (lf 15034097808) (lf 8265006136212335362102) (lf 15034097808) (lf 15034097808)) (node (lf 110620845065368920025317422) (lf 1103503968992739416) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433735) (lf 128652189450292) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 1008923970718318632) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061472918) (lf 8486484164185122619456) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 891787497708175368) (lf 16712130775) (lf 16712130775))) (node (node (lf 100615985488019) (lf 1144031962157006934) (lf 100615985488019) (lf 100615985488019)) (node (lf 1458346) (lf 8855301941074556616748) (lf 1458346) (lf 1458346)) (node (lf 140202833862871) (lf 8855473099850629562452) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277079) (lf 7969669061156398088212) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 85767007666204) (lf 6375612447) (lf 6375612447)) (node (lf 5436399685) (lf 981890277923356724) (lf 5436399685) (lf 5436399685)) (node (lf 7449927751) (lf 1103492968507588616) (lf 7449927751) (lf 7449927751)) (node (lf 3490135) (lf 7305631313796454940698) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 9060319272) (lf 108863999754302) (lf 319495)) (node (lf 3288670247) (lf 100059182432296) (lf 3288670247) (lf 3288670247)) (node (lf 14698569923) (lf 9150548930943806783542) (lf 14698569923) (lf 14698569923)) (node (lf 1144046262788341934) (lf 7231790284410349322248) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11879456909) (lf 1116992772206690358) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 1035953265466703912) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930391) (lf 9150620994035402981440) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007261) (lf 5682263784414951669772) (lf 2007261) (lf 2007261))) (node (node (lf 14563844233) (lf 1144037459110920203) (lf 14563844233) (lf 14563844233)) (node (lf 96114251527134608588390430) (lf 8412670155297269645356) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332287299617) (lf 8855473100950141190230) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 8781370836397368541204) (lf 3211559) (lf 3211559))) (node (node (lf 10625612834976808796176) (lf 8264961085922410414108) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 729169) (lf 136347495530548) (lf 729169) (lf 729169)) (node (lf 1108016365720617126) (lf 1103512759985618956) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391845) (lf 8191102054232423186464) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 828759099465662500) (lf 286731)) (node (lf 2617548835) (lf 1144000075715411996) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920104516) (lf 1026940568519524404) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 925737) (lf 1103512761327796256) (lf 925737) (lf 925737))) (node (node (lf 42334217707533) (lf 981879282806915083) (lf 891820483057057854) (lf 42334217707533)) (node (lf 3020251149) (lf 1080963973643681832) (lf 3020251149) (lf 3020251149)) (node (lf 9003002018649834291348) (lf 9372062982216054931510) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1666396739890462770) (lf 7969714090555602108424) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 125351037075467) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 981879282806980652) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 1035953265466703948) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 7305604284502109274124) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 85765396955164) (lf 14698127515) (lf 14698127515)) (node (lf 15235342531) (lf 8634085127377715462188) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 9150666047623862812768) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 8781559987581718446100) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3473791) (lf 936849888703545382) (lf 1597579)) (node (lf 55528894341157) (lf 9150566931048665137180) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750412365) (lf 1144039658134208564) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857656139978) (lf 134704134553680) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647179) (lf 116557561364532) (lf 8191327255104513048646) (lf 647179)) (node (lf 4228259887) (lf 125351037075496) (lf 4228259887) (lf 4228259887)) (node (lf 135804250415303) (lf 8855392024062220468288) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 792708305369038856) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 1035944469373550603) (lf 1237015) (lf 1237015)) (node (lf 828762948696850582) (lf 8633895976193365557292) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332690034775) (lf 9371909876321398472788) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 936849886958714892) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682645) (lf 7822194192156302082076) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 954863182198259764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8634112179769926238370) (lf 9372063014101892137072) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457357) (lf 972859988790198294) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 1035913683047514123) (lf 999900283755282474) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 9372062967922403770396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 9150449851752004452406) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 5903588682303826657288) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1140957193) (lf 136347495333899) (lf 1140957193) (lf 1140957193)) (node (lf 26941055115281) (lf 1080981565829988392) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973401685) (lf 8486511185782886891584) (lf 5973401685) (lf 5973401685)) (node (lf 17114783927) (lf 1071931485487349768) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416376981) (lf 1035947767908483083) (lf 12416376981) (lf 12416376981)) (node (lf 11946770586) (lf 963864884029259820) (lf 11946770586) (lf 11946770586)) (node (lf 122610245099679) (lf 8412697199984778100822) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195163) (lf 6125012668180596998164) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 1008892084880834588) (lf 4228112407) (lf 4228112407)) (node (lf 5973352519) (lf 1053947873035026484) (lf 5973352519) (lf 5973352519)) (node (lf 108203214782563297027211302) (lf 1103512759717183496) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473755) (lf 828753601236353050) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 123151745089547) (lf 891820490707484740) (lf 1368199)) (node (lf 2751766537) (lf 117653515960360) (lf 2751766537) (lf 2751766537)) (node (lf 46734814781461) (lf 8634058111277509328950) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584210993) (lf 8191020976244990836744) (lf 7584210993) (lf 7584210993))) (node (node (lf 14026940553) (lf 963875882433953856) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 1144039658134208552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272277) (lf 9371999937318829768768) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884563640414) (lf 6272559594774731063308) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14564139169) (lf 1117018061242564708) (lf 14564139169) (lf 14564139169)) (node (lf 35738356162593) (lf 9150539918246993887276) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401054597152) (lf 9150666042126304673878) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326247) (lf 828759098391920660) (lf 3326247) (lf 3326247))) (node (node (lf 106113677910173) (lf 864776895462899740) (lf 106113677910173) (lf 106113677910173)) (node (lf 1663051) (lf 1008922871206674484) (lf 1663051) (lf 1663051)) (node (lf 843877) (lf 1103478675661520916) (lf 843877) (lf 843877)) (node (lf 3457383) (lf 882806692772347936) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 972878685588357156) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 9150539909450900865052) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920055308) (lf 1117012562409111604) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 61030076801067) (lf 1103496268921569316) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81000834017453136196747268) (lf 1053936877918584839) (lf 999907975236206654) (lf 81000834017453136196747268)) (node (lf 97318390292645) (lf 954868679756480552) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 1026926274868248640) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 828752500516749320) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 131950455947340) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 1053936877918650412) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253867162) (lf 1117019159478976588) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 828750301761896460) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 954848888546983964) (lf 1286173) (lf 1286173)) (node (lf 55531042021443) (lf 8634103141776224976940) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806307) (lf 9150621013826612281444) (lf 6778806307) (lf 6778806307)) (node (lf 3277119) (lf 7231844335302459260950) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 85770967089180) (lf 891803990382592038) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 9150593952646429409308) (lf 94569074278532) (lf 94569074278532)) (node (lf 7583965261) (lf 1144040757645852724) (lf 7583965261) (lf 7583965261)) (node (lf 1957999) (lf 1103492972534120516) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 119855827861556) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 963886874261880872) (lf 7449468971) (lf 7449468971)) (node (lf 118211661586583) (lf 8412679173491640680512) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 882806691161735176) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777044238822162438) (lf 1144030862041055243) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107986675685179542) (lf 864785691555921964) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232909938767) (lf 8486511196778003169364) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 7453367388276404027404) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489084564) (lf 8412490002516081475612) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5839118407) (lf 1026920777309929524) (lf 5839118407) (lf 5839118407)) (node (lf 125909316706469) (lf 1103469878763061256) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 7969885235038023893014) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 1116978477548142603) (lf 909828291610361904) (lf 13221601413)) (node (lf 1035923583015338118) (lf 94563100622888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107619411) (lf 1080963973643862070) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735727) (lf 7969624018563054534664) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214731785) (lf 864791193341919286) (lf 2214731785) (lf 2214731785)) (node (lf 62125695639569) (lf 1080983764853276712) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120901719) (lf 9371954901322555981888) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 7674737322161552801800) (lf 2039929) (lf 2039929))) (node (node (lf 14563942551) (lf 1026943869403299936) (lf 14563942551) (lf 14563942551)) (node (lf 434221) (lf 1035922479140929580) (lf 434221) (lf 434221)) (node (lf 1008928926708973726) (lf 8486511197877514797142) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178785) (lf 8191048004439824875540) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 1080949679992504348) (lf 10805829783) (lf 10805829783)) (node (lf 5973270537) (lf 116553870311476) (lf 5973270537) (lf 5973270537)) (node (lf 135805726941383) (lf 1103469879031496716) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 891813891624452122) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907717) (lf 126452897726504) (lf 999906881764573252) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 126450682724392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531270608053633044) (lf 8855446061760190873654) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507191877809) (lf 7969669054559328321544) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252833928) (lf 1008911876090232843) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1080969475564863632) (lf 1144040757645852712) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1794139) (lf 963886874261880908) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 7231790286609372577804) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 972878685320429716) (lf 1117019160485757030) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953518256) (lf 8412679162496524402732) (lf 12953518256) (lf 12953518256)) (node (lf 123710025179345) (lf 9150612001129799385178) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309867) (lf 1071957876316946452) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454623) (lf 8265006121918684200988) (lf 123708011454623) (lf 123708011454623)) (node (lf 99739700883462732043010058) (lf 1080980466318344244) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584145449) (lf 1103472078725873686) (lf 7584145449) (lf 7584145449)) (node (lf 3457387) (lf 972878685319921696) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 792724798043455526) (lf 1335429)) (node (lf 12013854883) (lf 8486466129995403804700) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 1053965465221333044) (lf 7449747535) (lf 7449747535)) (node (lf 1630363545429098538) (lf 1103490771497566246) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 1116987273641295883) (lf 7969885260326791331908) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 1026926274868150312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 1116998268757835840) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 10182836931262867980292) (lf 136347495530507) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512784544503480342) (lf 7084369473998944649260) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305051) (lf 1144050653250650188) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 6494001588452941152268) (lf 3227913) (lf 3227913))) (node (node (lf 1946378253) (lf 1026906483658653724) (lf 1946378253) (lf 1946378253)) (node (lf 55531042086981) (lf 9150620983040286703660) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 9372026978707803340900) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 828753600967917590) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 85767007469579) (lf 7674737338654227218470) (lf 2483101701)) (node (lf 1026915284114751620) (lf 9150611967044938924060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510223377) (lf 1117024657037197364) (lf 6510223377) (lf 6510223377)) (node (lf 69826572574823) (lf 1103512763743715396) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433745) (lf 125351036878859) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1080980466318344232) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061571270) (lf 9150548936441364922432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 972878683709308936) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642899) (lf 1035945571099918422) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 8265006130714777223212) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 9371954912317672259668) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277077) (lf 7674737324360576057356) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 9150359765465805717532) (lf 1302559) (lf 1302559)) (node (lf 117661100425350) (lf 1116992771199516724) (lf 117661100425350) (lf 117661100425350)) (node (lf 134155788124324) (lf 1103478674856214536) (lf 134155788124324) (lf 134155788124324)) (node (lf 3490133) (lf 6051252716781923729434) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7231862348606289805445) (lf 3489988619) (lf 891809487940730928) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 1026915279751708712) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 9150539923744552026166) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 5903624711100845686792) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436088337) (lf 963870384875814966) (lf 5436088337) (lf 5436088337)) (node (lf 91882494649641645491159056) (lf 1035951066443415592) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8120967257) (lf 9150611986836148224064) (lf 8120967257) (lf 8120967257)) (node (lf 136905708437688) (lf 8191291192222633558024) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10805747849) (lf 1053965465221333003) (lf 10805747849) (lf 10805747849)) (node (lf 69823216672815) (lf 1144008871808434220) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 8486529212276024311894) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 720657308400746516) (lf 3326241) (lf 3326241))) (node (node (lf 14966579351) (lf 819740899189112860) (lf 14966579351) (lf 14966579351)) (node (lf 5436383241) (lf 125351037075508) (lf 5436383241) (lf 5436383241)) (node (lf 1108016365720846534) (lf 1103490769752735756) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440993) (lf 7305649331493499338784) (lf 3440993) (lf 3440993)))) (node (node (node (lf 221195) (lf 136348770959400) (lf 999907981276201030) (lf 221195)) (node (lf 15772000427) (lf 139646432870440) (lf 15772000427) (lf 15772000427)) (node (lf 121510599237829) (lf 9371972910223507357750) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507124760752) (lf 7305604282303086018568) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3422724115) (lf 1035933476740448320) (lf 3422724115) (lf 3422724115)) (node (lf 3691405347) (lf 1117024657037197352) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224209946) (lf 981902372551442508) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17114710238) (lf 7969660049559096819724) (lf 17114710238) (lf 17114710238))) (node (node (lf 1269787) (lf 1080992560946429963) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 8265123224305089069100) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961569) (lf 9150666044325327929434) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244337) (lf 7453367392674450538516) (lf 3244337) (lf 3244337))) (node (node (lf 106113677893777) (lf 8855301932278463594524) (lf 106113677893777) (lf 106113677893777)) (node (lf 119860392116362) (lf 1008923970718318644) (lf 119860392116362) (lf 119860392116362)) (node (lf 8121098341) (lf 1103469879971020826) (lf 8121098341) (lf 8121098341)) (node (lf 3285391) (lf 7305793446681575456800) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 6494001601647080685604) (lf 155653)) (node (lf 123708011454609) (lf 1035913683047907356) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388921869) (lf 1117010363385823284) (lf 44535388921869) (lf 44535388921869)) (node (lf 827433) (lf 1103496268653133856) (lf 827433) (lf 827433))) (node (node (lf 1400971) (lf 954857688062918700) (lf 999913478834339920) (lf 1400971)) (node (lf 26941055131685) (lf 1008906378532012072) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406036) (lf 9371999931821271629878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811091) (lf 7231844327605877866504) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 117653516156939) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 94563100688428) (lf 1466515) (lf 1466515)) (node (lf 121510733439179) (lf 1026943867054456908) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 6272586616372495335436) (lf 3285391) (lf 3285391))) (node (node (lf 120407194837147) (lf 1144050653250650123) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 9371927868729675431980) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714698912) (lf 9150621011627589025888) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506485) (lf 7969885233938512265236) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597575) (lf 3383707) (lf 882806693175001126) (lf 1597575)) (node (lf 29140078370853) (lf 8412697168098940895260) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 1053967664244621364) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962027) (lf 16443179070) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 9328754740) (lf 8781560015069509140550) (lf 647185)) (node (lf 1433647) (lf 1144019866924613672) (lf 1433647) (lf 1433647)) (node (lf 122610110881991) (lf 8412670166292385923136) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007269) (lf 8191102041038283653128) (lf 2007269) (lf 2007269))) (node (node (lf 14295474325) (lf 1008922873824018516) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669463) (lf 8264961094718503436332) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 8634040113371674230868) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 101164465504268) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682651) (lf 774704901304713244) (lf 121506840682651) (lf 121506840682651)) (node (lf 116561454579844) (lf 9372062976718496792620) (lf 116561454579844) (lf 116561454579844)) (node (lf 15504007331) (lf 9372063008604333998182) (lf 15504007331) (lf 15504007331)) (node (lf 3375437) (lf 936849887629803542) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630683653) (lf 1008892084880637963) (lf 8191327237512327004198) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 9150638988642703196188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16107839632) (lf 8412580088802280210486) (lf 16107839632) (lf 16107839632)) (node (lf 110621361578709332299202606) (lf 1103512765085892696) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433759) (lf 131948911951883) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 1026938369496236072) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 8855419045659984740416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 936823494652968968) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782210711) (lf 1144031961552699403) (lf 118209782210711) (lf 118209782210711)) (node (lf 1458330) (lf 9150449846254446313516) (lf 1458330) (lf 1458330)) (node (lf 123710025162911) (lf 9150639019429028773972) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293463) (lf 8191029990041315360788) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 954848888547082268) (lf 2080595991) (lf 2080595991)) (node (lf 5973270597) (lf 1008911876090232884) (lf 5973270597) (lf 5973270597)) (node (lf 7449927719) (lf 1103496267042521096) (lf 7449927719) (lf 7449927719)) (node (lf 3359067) (lf 7453205266386399789082) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 116557292929064) (lf 111063023042622) (lf 581639)) (node (lf 2751782921) (lf 105557411659816) (lf 2751782921) (lf 2751782921)) (node (lf 14698569875) (lf 9371909859828724056118) (lf 14698569875) (lf 14698569875)) (node (lf 1144045712696983726) (lf 7305577260705321746440) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14026940557) (lf 1144014369970962486) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607917) (lf 1053967664244621352) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272279) (lf 9371981922920320254016) (lf 15101272279) (lf 15101272279)) (node (lf 1999068) (lf 5903624713299868942348) (lf 1999068) (lf 1999068))) (node (node (lf 14564139157) (lf 1035953265466703883) (lf 14564139157) (lf 14564139157)) (node (lf 11732696719070564040734) (lf 8486457131592242069548) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401457315920) (lf 9150621006130030886998) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227943) (lf 828752501322055700) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884652048) (lf 8412535038512355262492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973352457) (lf 139646433067060) (lf 5973352457) (lf 5973352457)) (node (lf 9076870067985174806694) (lf 1103464382010146836) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 7305676353091263610912) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 7674638258362913259556) (lf 548875)) (node (lf 2885984291) (lf 7896161312436369653788) (lf 2885984291) (lf 2885984291)) (node (lf 12248998395249496195084) (lf 1035947767908483124) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 991273) (lf 134702523777060) (lf 991273) (lf 991273))) (node (node (lf 80999653353768227677749252) (lf 1008900880973791243) (lf 972885277557686334) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1116992771199516712) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 963875879145537600) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8191075019440519381000) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 126452897726540) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1008900880973856812) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 1117018059967332428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251))) (node (node (lf 14698143899) (lf 819740897712603164) (lf 14698143899) (lf 14698143899)) (node (lf 14161633475) (lf 9150593961442522431532) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 9372063005305799114848) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 7969930269934786052116) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3506559) (lf 972878685722574886) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 9371927859933582409756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6510223439) (lf 1053968763756265524) (lf 6510223439) (lf 6510223439)) (node (lf 130857656139946) (lf 134703328297022) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 385055) (lf 117656804573236) (lf 8781650087062056714310) (lf 385055)) (node (lf 7449485359) (lf 126450682921000) (lf 7449485359) (lf 7449485359)) (node (lf 119311441649815) (lf 9150539929242110165056) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7231916385199915925512) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832446984211) (lf 1053958868151468043) (lf 47832446984211) (lf 47832446984211)) (node (lf 1107986675685277862) (lf 8855256905078282829868) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 69825498701915) (lf 8265123246295321624660) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 972878683977744396) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682637) (lf 7895981168451274506268) (lf 121506840682637) (lf 121506840682637)) (node (lf 125358554259588) (lf 963870381587218484) (lf 125358554259588) (lf 125358554259588)) (node (lf 1876069) (lf 1103458883646619656) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 999881586957074454) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 1053928081825431563) (lf 7674737340853250474026) (lf 13221568645)) (node (lf 127005875298467) (lf 94561490010152) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839167571) (lf 963870381587398710) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 6124949611188743929864) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731789) (lf 136348770959412) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672361) (lf 1117010363385823272) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882133) (lf 8634085138372831739968) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 7305793433487435923464) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563860629) (lf 1053962166686400523) (lf 14563860629) (lf 14563860629)) (node (lf 532533) (lf 981879282807177260) (lf 532533) (lf 532533)) (node (lf 140202699612319) (lf 8486484176279750525014) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244315) (lf 828747003763834900) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 1026906483658752028) (lf 6375596055) (lf 6375596055)) (node (lf 663623) (lf 1080969471201902644) (lf 663623) (lf 663623)) (node (lf 131407143526599) (lf 1103463281961631756) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490139) (lf 7453232287984164061210) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 125351036780551) (lf 909834889216999492) (lf 1630343)) (node (lf 3288670217) (lf 119852807651368) (lf 3288670217) (lf 3288670217)) (node (lf 48933972254741) (lf 9150566945342316298294) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856716849) (lf 7231799291609604079624) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879587985) (lf 963875882702389312) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564880044) (lf 1053968763756265512) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711885013) (lf 9150666030031676768320) (lf 16711885013) (lf 16711885013)) (node (lf 1720444884563640382) (lf 6493920523659648335884) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14564139145) (lf 1144039658134208523) (lf 14564139145) (lf 14564139145)) (node (lf 4362477601) (lf 9371900847131911159852) (lf 4362477601) (lf 4362477601)) (node (lf 123710025212121) (lf 9372062999808240975958) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162411) (lf 891813891221798932) (lf 3162411) (lf 3162411))) (node (node (lf 123705863954589) (lf 7822284264148849655836) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829174317131) (lf 1026937269984591924) (lf 58829174317131) (lf 58829174317131)) (node (lf 6913040425) (lf 1103489670777962516) (lf 6913040425) (lf 6913040425)) (node (lf 3359083) (lf 891813892027105312) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 7674737337554715590692) (lf 1106053)) (node (lf 12013838499) (lf 8043744272225569259548) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 1144034160575987764) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 1103500666968145956) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95117487743109) (lf 1053936877918584843) (lf 1071965570347876414) (lf 95117487743109)) (node (lf 97318390292621) (lf 963875879145439272) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834326425623) (lf 1035933474257207360) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023651) (lf 7305649318299359805448) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122323) (lf 131948912148491) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 1080958476085526572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253801626) (lf 1144040757645852748) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 7231844329804901122060) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 963856087935942684) (lf 18143888236565) (lf 18143888236565)) (node (lf 5704884293) (lf 8855464070661142249516) (lf 5704884293) (lf 5704884293)) (node (lf 7181492323) (lf 9371981942711529554020) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 7305631311597431685142) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 85765396856843) (lf 999890383050096678) (lf 1089541)) (node (lf 125355869642914) (lf 9371954881531346681884) (lf 125355869642914) (lf 125355869642914)) (node (lf 62128917192781) (lf 1080992560946430004) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929895) (lf 1103496271069052996) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 119852807651339) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 1008922871206674472) (lf 4228243495) (lf 4228243495)) (node (lf 135804653068487) (lf 8486466149786613104704) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 891813890416492552) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777044239291965446) (lf 981902372551442443) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107986125593821334) (lf 7822284272944942678060) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364451415) (lf 8634085149367948017748) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 7969876222341210996748) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084556) (lf 8486276978811053899804) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6912925767) (lf 1035927976698888244) (lf 6912925767) (lf 6912925767)) (node (lf 134155788370116) (lf 1103472077786349576) (lf 134155788370116) (lf 134155788370116)) (node (lf 3391829) (lf 8191246163922941165590) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 1116978478823964700) (lf 936849889374634032) (lf 11074183301)) (node (lf 1035927981061849222) (lf 954857684640038952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430150867) (lf 1116992771199696950) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485287) (lf 8190984947447971807240) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3288473609) (lf 100060658843659) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 1117012562409111592) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510288981) (lf 8486529200181396406336) (lf 6510288981) (lf 6510288981)) (node (lf 206716307161176) (lf 7969885227341442498568) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12416376969) (lf 1026943867054456843) (lf 12416376969) (lf 12416376969)) (node (lf 434205) (lf 1053936877918847020) (lf 434205) (lf 434205)) (node (lf 1144037465621479582) (lf 8634085150467459645526) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211553) (lf 6051252713483388846100) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 1116978477548339228) (lf 14966595743) (lf 14966595743)) (node (lf 581641) (lf 117653516156980) (lf 581641) (lf 581641)) (node (lf 135805726941351) (lf 1103472078054785036) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342687) (lf 936849887898239002) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79174032212100) (lf 126450682626059) (lf 909835988728627270) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 128649974415400) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1531272257522401300) (lf 9150593966940080570422) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16175186128) (lf 8191029983444245594120) (lf 16175186128) (lf 16175186128))) (node (node (lf 1204243) (lf 1026926274868150283) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1080992560946429992) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1008922871206674508) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243271902) (lf 7305577262904345001996) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 972878684649324680) (lf 1117019159478976523) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953518240) (lf 8486466138791496826924) (lf 12953518240) (lf 12953518240)) (node (lf 123710025179297) (lf 9150621008329054142554) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326251) (lf 882786895388983316) (lf 3326251) (lf 3326251))) (node (node (lf 10805813393) (lf 8412580074508629049372) (lf 10805813393) (lf 10805813393)) (node (lf 99740291179273090748661770) (lf 1117009263874179124) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991335) (lf 1103489670912180246) (lf 991335) (lf 991335)) (node (lf 3506539) (lf 999900283084193824) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7231916401692590342182) (lf 1597573)) (node (lf 15235080355) (lf 8634040082585348653084) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 1080987063388209204) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545428901930) (lf 1103489672254357546) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 702640716170477700) (lf 1116987274916986924) (lf 7674755369545411149892) (lf 702640716170477700)) (node (lf 96768634470564) (lf 1035933474257109032) (lf 96768634470564) (lf 96768634470564)) (node (lf 103367511432038939215151126) (lf 1144019866924712000) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 747672309095251976) (lf 1859763) (lf 1859763))) (node (node (lf 10182981046450943836164) (lf 139646433067019) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 819749695282135084) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853205) (lf 8043744303011894837332) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 828753600296828940) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 1035913683047612444) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021381) (lf 9371981911925203976236) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 9372063007504822370404) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 7305658333195195957270) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 954848888546885643) (lf 7969885243834116915238) (lf 4630585349)) (node (lf 125355869642884) (lf 9371972895929856196636) (lf 125355869642884) (lf 125355869642884)) (node (lf 101553901350691461298487312) (lf 1144046255204073524) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826438324327) (lf 1103496271203270726) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302667) (lf 126452897726516) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 1117009263874179112) (lf 11879702695) (lf 11879702695)) (node (lf 8191327264458147414166) (lf 9371909865326282195008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 999900281473581064) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282224791) (lf 1035945568885194763) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 8412580083304722071596) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 8486529211176512684116) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162391) (lf 8191264172823892541452) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 9371720694350722990108) (lf 2214846491) (lf 2214846491)) (node (lf 126457193447558) (lf 105558217064500) (lf 126457193447558) (lf 126457193447558)) (node (lf 1892455) (lf 134702523547656) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 6125039693076896153626) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 100064618266664) (lf 7674737344151785357360) (lf 1105927)) (node (lf 22542605918217) (lf 1035922479140667432) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698602707) (lf 8265105215404137693238) (lf 14698602707) (lf 14698602707)) (node (lf 1144046262788374758) (lf 6124985639985762959368) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5436219409) (lf 1008906381149601846) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 1053965465221333032) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622509781) (lf 9371972915721065496640) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121531563521802424) (lf 8191327221019652587528) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416458901) (lf 1080987064931844192) (lf 12416458901) (lf 12416458901)) (node (lf 69823216672799) (lf 7896161321232462676012) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690018385) (lf 8634103164865969160278) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195173) (lf 7231844334202947633172) (lf 3195173) (lf 3195173))) (node (node (lf 999887088878043286) (lf 7822239228152575868956) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 729157) (lf 126450682921012) (lf 729157) (lf 729157)) (node (lf 1108016365720846502) (lf 1103496267310956556) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490145) (lf 6494001599448057430048) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 139646432772107) (lf 1071965575314260038) (lf 352267)) (node (lf 15772016811) (lf 864791188308672552) (lf 15772016811) (lf 15772016811)) (node (lf 121510599237781) (lf 8855473083357955145782) (lf 121510599237781) (lf 121510599237781)) (node (lf 16174940336) (lf 7969687068957837836296) (lf 16174940336) (lf 16174940336))) (node (node (lf 1812127763) (lf 1053947873035026443) (lf 1812127763) (lf 1812127763)) (node (lf 1499315) (lf 1144046255204073512) (lf 1499315) (lf 1499315)) (node (lf 1558295504352788506) (lf 1008923970718318668) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162371) (lf 8191020978444014092300) (lf 3162371) (lf 3162371))) (node (node (lf 10404098780955983101962) (lf 1117021358502264843) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033746499) (lf 8412697176895033917484) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 9372063002007264231514) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 7969876226739257507860) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454621) (lf 9150449837458353291292) (lf 123708011454621) (lf 123708011454621)) (node (lf 128656485138570) (lf 1026938369496236084) (lf 128656485138570) (lf 128656485138570)) (node (lf 925797) (lf 1103472079396962336) (lf 925797) (lf 925797)) (node (lf 3309935) (lf 7453367399271520305184) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 828753601907441700) (lf 286725)) (node (lf 8265006124671624773776) (lf 1053928081825824796) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 42336231399437) (lf 1144031961552699444) (lf 42336231399437) (lf 42336231399437)) (node (lf 991345) (lf 1103500666699710496) (lf 991345) (lf 991345))) (node (node (lf 1663115) (lf 954857684640038923) (lf 1071971072872398928) (lf 1663115)) (node (lf 3020251173) (lf 1026920777309929512) (lf 3020251173) (lf 3020251173)) (node (lf 9002984002601856041108) (lf 9150666024534118629430) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 811059) (lf 7305631303900850290696) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 119852807847947) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 954857684640104492) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 1035951066443415628) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 828747003226963980) (lf 3318163) (lf 3318163))) (node (node (lf 10537361555) (lf 1144050654123114616) (lf 10537361555) (lf 10537361555)) (node (lf 13624729795) (lf 8412724198492798189612) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976446263456) (lf 9371981940512506298464) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359031) (lf 8191246162823429537812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3408255) (lf 891813892429758502) (lf 1204363)) (node (lf 55528357437477) (lf 8486484144393913319452) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 1080989262411497524) (lf 7449862223) (lf 7449862223)) (node (lf 131407411765419) (lf 134703329247300) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253963) (lf 116557292929076) (lf 7969930297422576746566) (lf 253963)) (node (lf 3288719403) (lf 116553870311464) (lf 3288719403) (lf 3288719403)) (node (lf 135804653084887) (lf 8486457142587358347328) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007253) (lf 7305676339897124077576) (lf 2007253) (lf 2007253))) (node (node (lf 14295408773) (lf 1026937269984591883) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 8412535047308448284716) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008927827197329564) (lf 8855401042256591503444) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260685) (lf 882806691430170636) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230805) (lf 7084324429206577840156) (lf 121506572230805) (lf 121506572230805)) (node (lf 125357547602052) (lf 864791188308672564) (lf 125357547602052) (lf 125357547602052)) (node (lf 15772442819) (lf 9150666053121420951658) (lf 15772442819) (lf 15772442819)) (node (lf 3391821) (lf 999900282413105174) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9463472261) (lf 1026906483658555403) (lf 8781650069469870669862) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 9371999917527620468764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131956429430928) (lf 8486367065097252634678) (lf 131956429430928) (lf 131956429430928)) (node (lf 110621361574202983892762670) (lf 5460866824533992112136) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 783713206245867654) (lf 136347495333895) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1450033) (lf 1035945568885194792) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 9371927879724791709760) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 972852292208803848) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026205551422750854) (lf 1008926169741606923) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1392794) (lf 9371810775139363586092) (lf 1392794) (lf 1392794)) (node (lf 140202833862815) (lf 9150666041026793046100) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326231) (lf 8781325800401094754324) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 963856087936040988) (lf 4228112411) (lf 4228112411)) (node (lf 581701) (lf 1026926274868150324) (lf 581701) (lf 581701)) (node (lf 6912794663) (lf 1103500665089097736) (lf 6912794663) (lf 6912794663)) (node (lf 3391835) (lf 7453223280784909303834) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 117656804573224) (lf 114361557975102) (lf 1122439)) (node (lf 26940786647049) (lf 5100699688) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 8412697182392592056374) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 7674512142180183867400) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 105558217064459) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 1080989262411497512) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885015) (lf 8855491103254022799424) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 6051198665889813790732) (lf 2089087) (lf 2089087))) (node (node (lf 12416458889) (lf 1053967664244621323) (lf 12416458889) (lf 12416458889)) (node (lf 1581121) (lf 8634031084182186917932) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315872) (lf 9371981935014948159574) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260711) (lf 6494001592850987663380) (lf 3260711) (lf 3260711))) (node (node (lf 10625756967207516225552) (lf 8633895967397272535068) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 663561) (lf 963886874261880884) (lf 663561) (lf 663561)) (node (lf 7584145509) (lf 1103472078591655956) (lf 7584145509) (lf 7584145509)) (node (lf 3457381) (lf 828759099197227040) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 882806693040783396) (lf 286739)) (node (lf 2886000675) (lf 8265096193911231774748) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104460) (lf 1053962166686400564) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1925227) (lf 1103489671851704356) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 1026915279751708683) (lf 936857579513495614) (lf 81000833945388945089052676)) (node (lf 3288702989) (lf 1144014369366392872) (lf 3288702989) (lf 3288702989)) (node (lf 52232775721031) (lf 981890277923455040) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 6125057697579801018376) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 126450682920971) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 1026915279751774252) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 1144039658134208588) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 6051252709085342334988) (lf 3482023) (lf 3482023))) (node (node (lf 14698111123) (lf 864776894657396764) (lf 14698111123) (lf 14698111123)) (node (lf 15235375299) (lf 9371954890327439704108) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 8634112179761805312100) (lf 7181475939) (lf 7181475939)) (node (lf 3162431) (lf 6125012669280108625942) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597587) (lf 9060319243) (lf 999900283486847014) (lf 1597587)) (node (lf 125905692565667) (lf 8412724189696705167388) (lf 125905692565667) (lf 125905692565667)) (node (lf 7583965263) (lf 1080990361923141684) (lf 7583965263) (lf 7583965263)) (node (lf 130857655943338) (lf 134704670638142) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 647199) (lf 117653515960331) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 131948912148520) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631495) (lf 8043744292016778559552) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 7305703361494888349704) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256632915856606773254) (lf 1117009264881107028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107986675685277846) (lf 9150404810258172526636) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 69825498701911) (lf 9150566961834990714964) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 882782497342472204) (lf 3260687) (lf 3260687))) (node (node (lf 121506572181645) (lf 8043555121041219354652) (lf 121506572181645) (lf 121506572181645)) (node (lf 5302181955) (lf 981884780365135924) (lf 5302181955) (lf 5302181955)) (node (lf 6778560549) (lf 1103463281693196296) (lf 6778560549) (lf 6778560549)) (node (lf 3244369) (lf 8191237156723686408214) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 1080949679992307723) (lf 882806693846089776) (lf 10000375941)) (node (lf 127005875364007) (lf 819749693805658152) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107603027) (lf 1008906378532192310) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 6493884492663606050824) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288473613) (lf 139647037456436) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 1026940568519524392) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510288983) (lf 8855446067257749012544) (lf 6510288983) (lf 6510288983)) (node (lf 16577781943) (lf 7674728314962298044424) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805764233) (lf 1117012562409111563) (lf 10805764233) (lf 10805764233)) (node (lf 532525) (lf 1008900880974053420) (lf 532525) (lf 532525)) (node (lf 140202699579551) (lf 9150566962934502342742) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277083) (lf 7231817312605183361044) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 1035913683047710748) (lf 6375858207) (lf 6375858207)) (node (lf 5436399625) (lf 1116998268757737524) (lf 5436399625) (lf 5436399625)) (node (lf 131407143526567) (lf 1103464381473275916) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211615) (lf 7453250302382673575962) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122313) (lf 125353386082344) (lf 936856486981271620) (lf 1122313)) (node (lf 1400875) (lf 123151745187880) (lf 1400875) (lf 1400875)) (node (lf 1531272257522516036) (lf 8412724203990356328502) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7583965233) (lf 7305586267904576503816) (lf 7583965233) (lf 7583965233))) (node (node (lf 14027071633) (lf 981890277923356683) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026328720) (lf 1080990361923141672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711950553) (lf 9372026958916594040896) (lf 16711950553) (lf 16711950553)) (node (lf 1720444884563509310) (lf 828743704692031500) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 828750302433935496) (lf 1053968763756265483) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115288670369) (lf 8043744281021662281772) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212113) (lf 8486511200076538052698) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 936849887495585812) (lf 3195179) (lf 3195179))) (node (node (lf 12953329823) (lf 7896071240443822080028) (lf 12953329823) (lf 12953329823)) (node (lf 58829979623499) (lf 1035944469373550644) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121098343) (lf 1103492969312894996) (lf 8121098343) (lf 8121098343)) (node (lf 3391851) (lf 909828290536620064) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 828755801064947750) (lf 1138821)) (node (lf 15235063971) (lf 8265105201110486532124) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 1026943867054456884) (lf 5436465223) (lf 5436465223)) (node (lf 58830516477995) (lf 134702523793446) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293082253) (lf 1080958476085461003) (lf 999917870841004094) (lf 95118293082253)) (node (lf 95119232770189) (lf 981890277923356712) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 1053947873035124800) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 7674584199774221926408) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 131950724382796) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 1116987273641361452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990912328639266970) (lf 1117021358502264908) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 7305631306099873546252) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 981870486713860124) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778626117) (lf 9150611975841031946284) (lf 6778626117) (lf 6778626117)) (node (lf 7181459491) (lf 9150639028225121796196) (lf 7181459491) (lf 7181459491)) (node (lf 3350935) (lf 7969714098252183502870) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 864776899422322716) (lf 1071947978161766438) (lf 872488965)) (node (lf 1026915284114751620) (lf 8486529180390187106332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750395921) (lf 1117021358502264884) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574827) (lf 1103500669115629636) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187975) (lf 119856096297012) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 1026937269984591912) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 8634040102376557953088) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 909828288926007304) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279781031942) (lf 1008923973335646294) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 7896071249239915102252) (lf 12953526455) (lf 12953526455)) (node (lf 69825364451407) (lf 8855446078252865290324) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 8191237151226128269324) (lf 3195157) (lf 3195157))) (node (node (lf 990878240020267148) (lf 8633850931400998748188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 1053942375476805684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134155788370084) (lf 1103473177297993736) (lf 134155788370084) (lf 134155788370084)) (node (lf 3424597) (lf 8781541974282720559126) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 1144000075715018763) (lf 999900284157935664) (lf 13221666949)) (node (lf 1035927981531652230) (lf 981879282806915112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698586323) (lf 8265096208204882935862) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994799) (lf 5534689829625983565832) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5435957257) (lf 954863185621057590) (lf 5435957257) (lf 5435957257)) (node (lf 91882494582086001678942224) (lf 1144034160575987752) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769429) (lf 8634103152771341254720) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775325369) (lf 8191246156226359771144) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563860617) (lf 1035951068658057312) (lf 14563860617) (lf 14563860617)) (node (lf 368669) (lf 1080958476085723180) (lf 368669) (lf 368669)) (node (lf 1144037465621446814) (lf 8855446079352376918102) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3244321) (lf 6125039689778361270292) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 1144000075715215388) (lf 10671579287) (lf 10671579287)) (node (lf 5973352517) (lf 119852807847988) (lf 5973352517) (lf 5973352517)) (node (lf 131407143297191) (lf 134699570151436) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 972878684917268506) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138699) (lf 136348502523944) (lf 936857586492899398) (lf 1138699)) (node (lf 11745468587) (lf 131948911951912) (lf 11745468587) (lf 11745468587)) (node (lf 121510330785989) (lf 8486529194683838267446) (lf 121510330785989) (lf 121510330785989)) (node (lf 16175186096) (lf 5903651732698609958920) (lf 16175186096) (lf 16175186096))) (node (node (lf 1543675923) (lf 1035933476472012864) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1117021358502264872) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 1035944469373550668) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17114775790) (lf 7453151215494289850380) (lf 17114775790) (lf 17114775790))) (node (node (lf 972878685320429704) (lf 1144040758250029158) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953452704) (lf 8634040091381441675308) (lf 12953452704) (lf 12953452704)) (node (lf 123710025113761) (lf 9371981937213971415130) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178801) (lf 909808493555859476) (lf 3178801) (lf 3178801))) (node (node (lf 12953329821) (lf 8486367050803601473564) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385788735498) (lf 1144030862041055284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121016361) (lf 1103496267982045206) (lf 8121016361) (lf 8121016361)) (node (lf 3162479) (lf 882793492458749984) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 7305703377987562766374) (lf 1138823)) (node (lf 12013887651) (lf 9150548916650155622428) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 1117015860944044084) (lf 6375989323) (lf 6375989323)) (node (lf 1630361895557480490) (lf 1103490771766001706) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 774698310208405636) (lf 105562176487476) (lf 7969930296323065118788) (lf 774698310208405636)) (node (lf 96768634470540) (lf 1053947873035026472) (lf 96768634470540) (lf 96768634470540)) (node (lf 103367511405016791359471638) (lf 7896161332227578953792) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1728691) (lf 7231871349203642138632) (lf 1728691) (lf 1728691))) (node (node (lf 10537312403) (lf 963886877550231636) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957911) (lf 7822239236948668891180) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 8265105231896812109908) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 7453250294686092181516) (lf 3293449) (lf 3293449))) (node (node (lf 2214830101) (lf 1080949679992406044) (lf 2214830101) (lf 2214830101)) (node (lf 125908377182403) (lf 9150638997438796218412) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 9150639029324633423974) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 8191102048734865047574) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 963856091224653852) (lf 8191246172719034187814) (lf 1409392645)) (node (lf 30239321546787) (lf 8634112140179386712092) (lf 30239321546787) (lf 30239321546787)) (node (lf 132506252353681) (lf 1144050653250650164) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438324303) (lf 1103500669249847366) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433739) (lf 126450682724363) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 1144030862041055272) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061571222) (lf 8265123235300205346880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114800375) (lf 1071957875511640072) (lf 17114800375) (lf 17114800375))) (node (node (lf 14429708439) (lf 1053959967663112203) (lf 14429708439) (lf 14429708439)) (node (lf 136352328261814) (lf 8486367059599694495788) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195735) (lf 8855464092651374805076) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211543) (lf 8781559983183671934988) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 819740897712701468) (lf 2214846487) (lf 2214846487)) (node (lf 126458200121478) (lf 954868679756480564) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449927779) (lf 1103489669972656136) (lf 7449927779) (lf 7449927779)) (node (lf 3408215) (lf 828750302701420570) (lf 3408215) (lf 3408215)))) (node (node (node (lf 73735) (lf 100059182333963) (lf 7969885249331675054128) (lf 73735)) (node (lf 2751782949) (lf 1116987273641295912) (lf 2751782949) (lf 2751782949)) (node (lf 14430134467) (lf 8412679167994082541622) (lf 14430134467) (lf 14430134467)) (node (lf 1080995317913796782) (lf 6493920521460625080328) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731940489) (lf 1008906378532012043) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 1080987063388209192) (lf 132503030849709) (lf 132503030849709)) (node (lf 136903762043093) (lf 8634112159970596012096) (lf 136903762043093) (lf 136903762043093)) (node (lf 1121531563521802424) (lf 8781623031379431981064) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563942549) (lf 1117015861950873696) (lf 14563942549) (lf 14563942549)) (node (lf 11732417495893667069982) (lf 8043735273822407524396) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018337) (lf 9150611998930776129622) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 7305631310497920057364) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 7896026204447548293148) (lf 1318945) (lf 1318945)) (node (lf 5973254153) (lf 128649974612020) (lf 5973254153) (lf 5973254153)) (node (lf 1071983720075411622) (lf 1103500665357533196) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3514795) (lf 828753601639006240) (lf 3514795) (lf 3514795)))) (node (node (node (lf 614411) (lf 94561490010123) (lf 936859785516154954) (lf 614411)) (node (lf 15771984035) (lf 954863182198259752) (lf 15771984035) (lf 15771984035)) (node (lf 119311307415701) (lf 9150620988537844842550) (lf 119311307415701) (lf 119311307415701)) (node (lf 974947) (lf 6125039683181291503624) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 1116998268757737483) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1144050653250650152) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287405265141786) (lf 1035945568885194828) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 8781316788803793485836) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 1117024657037197323) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 8634058105779951190060) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 8486529217773582450784) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375413) (lf 8191237155624174780436) (lf 3375413) (lf 3375413))) (node (node (lf 12953329809) (lf 9371810766343270563868) (lf 12953329809) (lf 12953329809)) (node (lf 128657491845258) (lf 1035945568885194804) (lf 128657491845258) (lf 128657491845258)) (node (lf 7584129065) (lf 134700912328736) (lf 7584129065) (lf 7584129065)) (node (lf 3342703) (lf 8191237162221244547104) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155659) (lf 3391859) (lf 7305658340891777351716) (lf 155659)) (node (lf 1335331) (lf 1116978477548535836) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 1008926169741606964) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121098281) (lf 1103503965234642976) (lf 8121098281) (lf 8121098281))) (node (node (lf 1155085) (lf 981879285827190828) (lf 999917876880851032) (lf 1155085)) (node (lf 24741897609229) (lf 1035927976698888232) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 9372026953419035902006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 679987) (lf 7674566185375712411656) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 123151745384459) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 963864884029063212) (lf 3557072917) (lf 3557072917)) (node (lf 122610245066955) (lf 1117015860944044108) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326211) (lf 7231817308207136849932) (lf 3326211) (lf 3326211))) (node (node (lf 120407060603027) (lf 774704900767809564) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 8486511174787770613804) (lf 14161600707) (lf 14161600707)) (node (lf 1013430876934635680) (lf 9150639026026098540640) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408183) (lf 8191264177221939052564) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3441023) (lf 909828290939273254) (lf 1335435)) (node (lf 55528894308389) (lf 8855419025868775440412) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712209) (lf 1117018059967332404) (lf 1712209) (lf 1712209)) (node (lf 129207851638955) (lf 134703463465030) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385035) (lf 116553870114827) (lf 8781587036667273412678) (lf 385035)) (node (lf 3288719399) (lf 123151745384488) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881943) (lf 8634031095177303195712) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 828759097586614280) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 1035944471588290644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 8486322023603420708908) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 9150548947436481200212) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 909828289194442764) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230797) (lf 774704902915325980) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 100060658843700) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442787) (lf 9372063010803357253738) (lf 15772442787) (lf 15772442787)) (node (lf 3440973) (lf 891795194289569814) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000343173) (lf 1035913685262712860) (lf 936849888971980842) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 9150666010240467468316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 131956429430928) (lf 8855301946572114755638) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192090855) (lf 5682227753418909384712) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187857) (lf 136348502523956) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 1053959967663112232) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 8412724209487914467392) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783959) (lf 999873890375680008) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805764245) (lf 1026940568519524363) (lf 10805764245) (lf 10805764245)) (node (lf 11946770586) (lf 954857684640301100) (lf 11946770586) (lf 11946770586)) (node (lf 140202699612375) (lf 9372062998708729348180) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162395) (lf 6051225691885624573972) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 981870486713958428) (lf 6375596059) (lf 6375596059)) (node (lf 4765294601) (lf 1035933474257109044) (lf 4765294601) (lf 4765294601)) (node (lf 61029808136231) (lf 1103503963624030216) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 6494001596149522546714) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 123154362794024) (lf 122058139484222) (lf 1237127)) (node (lf 3288670245) (lf 116553870114856) (lf 3288670245) (lf 3288670245)) (node (lf 1744981) (lf 8486484158687564480566) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 7969660047360073564168) (lf 7584211025) (lf 7584211025))) (node (node (lf 11879456905) (lf 954868679756480523) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 1117018059967332392) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930389) (lf 9150639008433912496192) (lf 136904298930389) (lf 136904298930389)) (node (lf 69826438225983) (lf 6124985642184786214924) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14563942537) (lf 1117018059967332363) (lf 14563942537) (lf 14563942537)) (node (lf 4362592289) (lf 8855392013067104190508) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401457250336) (lf 9150639020528540401750) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309863) (lf 828753600833699860) (lf 3309863) (lf 3309863))) (node (node (lf 10805829789) (lf 9150404801462079504412) (lf 10805829789) (lf 10805829789)) (node (lf 729097) (lf 981901273039798324) (lf 729097) (lf 729097)) (node (lf 8121016421) (lf 1103475377126588436) (lf 8121016421) (lf 8121016421)) (node (lf 3506533) (lf 7305703374689027883040) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 936849888569327652) (lf 548899)) (node (lf 11208532131) (lf 8412670146501176623132) (lf 11208532131) (lf 11208532131)) (node (lf 1495237412451287052) (lf 1080983764853276724) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076801099) (lf 1103490771363348516) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000834017446539126980612) (lf 1035922479140667403) (lf 972886377069330494) (lf 81000834017446539126980612)) (node (lf 3020201997) (lf 105558217064488) (lf 3020201997) (lf 3020201997)) (node (lf 52232775720983) (lf 1008911876090331200) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 6493992579054663139336) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 128649974611979) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1035922479140732972) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867210) (lf 1080990361923141708) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3514795) (lf 6125039685380314759180) (lf 3514795) (lf 3514795))) (node (node (lf 8043492070650799079562) (lf 85767007567900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 8486529189186280128556) (lf 1613893) (lf 1613893)) (node (lf 6778806339) (lf 8855473108646722584676) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 6125039690877872898070) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 123154362793995) (lf 1071957877524906022) (lf 1597603)) (node (lf 125905692565637) (lf 8486511165991677591580) (lf 125905692565637) (lf 125905692565637)) (node (lf 6510223437) (lf 1117019159478976564) (lf 6510223437) (lf 6510223437)) (node (lf 129207784521898) (lf 1103490773510832196) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647215) (lf 119852807651335) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 136347495530536) (lf 4228243499) (lf 4228243499)) (node (lf 122609976631447) (lf 8265105220901695832128) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 101164197068808) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777031044682629126) (lf 1117009263874179083) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 9371765739143089799212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701855) (lf 8412724220483030745172) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293455) (lf 909804095509348364) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 8264916049926136627228) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5839052867) (lf 1008906378532012084) (lf 5839052867) (lf 5839052867)) (node (lf 1603336999258325028) (lf 1103464381204840456) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 7674737329858134196246) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 1116978478555529244) (lf 891813893100847152) (lf 11074117765)) (node (lf 819750800901554310) (lf 864785690750451752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5704933395) (lf 1026920777310109750) (lf 5704933395) (lf 5704933395)) (node (lf 132507192058031) (lf 7305541231908302716936) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957261) (lf 139646432870411) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446953) (lf 1035947767908483112) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769431) (lf 9150593972437638709312) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 7969876220142187741192) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458903) (lf 1144034160575987723) (lf 12416458903) (lf 12416458903)) (node (lf 532509) (lf 1026915279751970860) (lf 532509) (lf 532509)) (node (lf 1144037465621479638) (lf 8412724221582542372950) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293467) (lf 7305604288900155785236) (lf 3293467) (lf 3293467))) (node (node (lf 10805829787) (lf 1053928081825628188) (lf 10805829787) (lf 10805829787)) (node (lf 729159) (lf 1144019866924613684) (lf 729159) (lf 729159)) (node (lf 127008828350631) (lf 1103466580496564236) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 7453277323980437848090) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740061023700435124228) (lf 125351036780555) (lf 972885284000301124) (lf 9740061023700435124228)) (node (lf 10994466657705893576714) (lf 125351036878888) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1531272257522515988) (lf 8486511180285328752694) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1657386792661942320) (lf 7674521149379438624776) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14027202705) (lf 1008911878707740736) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564880016) (lf 1117019159478976552) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1117015867454570708) (lf 9372062987713613070400) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1720444884026638398) (lf 666609714825691148) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 972865490509791368) (lf 1080990361923141643) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115221553312) (lf 8265105209906579554348) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025212065) (lf 8855464095949909688410) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244331) (lf 999900282278887444) (lf 3244331) (lf 3244331))) (node (node (lf 15100813471) (lf 8043645193033766928412) (lf 15100813471) (lf 15100813471)) (node (lf 58829979639883) (lf 1053958868151468084) (lf 58829979639883) (lf 58829979639883)) (node (lf 925799) (lf 1103500665894404116) (lf 925799) (lf 925799)) (node (lf 3441003) (lf 936849888300892192) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 828759099599880230) (lf 1204357)) (node (lf 11476983971) (lf 8412679153700431380508) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 1035951066443415604) (lf 6376005711) (lf 6376005711)) (node (lf 1630363545429098570) (lf 134701314981926) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293049477) (lf 1116987274648551468) (lf 7674737355146901635140) (lf 95118293049477)) (node (lf 97318390243469) (lf 1008911876090232872) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426780905495) (lf 1080969471202000960) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023603) (lf 6494001586253917896712) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122309) (lf 136348502523980) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 1144008871808237612) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999919527894007962) (lf 1117024657037197388) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 7453205258689818394636) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 1008892084880736284) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778691653) (lf 9371972904725949218860) (lf 6778691653) (lf 6778691653)) (node (lf 15504023779) (lf 9150666049822886068324) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 6494001593950499291158) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 864776894657298443) (lf 7453376409769309945894) (lf 1409359877)) (node (lf 125355399856260) (lf 8634103132980131954716) (lf 125355399856260) (lf 125355399856260)) (node (lf 7584096337) (lf 1144042956669141044) (lf 7584096337) (lf 7584096337)) (node (lf 62129856929839) (lf 1103503967650562116) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302673) (lf 123154362794036) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 1035944469373550632) (lf 7449600047) (lf 7449600047)) (node (lf 135804116066455) (lf 8855401031261475225664) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 936849886690279432) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159251) (lf 1008923970718318603) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 8043645201829859950636) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364418639) (lf 9150593983432754987092) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 8781532961585907662860) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489035404) (lf 8855211860285916020764) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127008023044291) (lf 1080963973643681844) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099004218327990436) (lf 1103475376321282056) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473749) (lf 8191327228716233981974) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 94560953106443) (lf 1071957878195994672) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1008900880973791272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916739) (lf 8855392018564662329398) (lf 14295916739) (lf 14295916739)) (node (lf 140203773485231) (lf 5682263782215928414216) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288604689) (lf 954863182198259723) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491191824) (lf 1026943867054456872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120901717) (lf 8855464081656258527296) (lf 8120901717) (lf 8120901717)) (node (lf 136905708437720) (lf 7969930263337716285448) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14564139159) (lf 1035951066443415563) (lf 14564139159) (lf 14564139159)) (node (lf 69823350956087) (lf 1116987273641558060) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144036915530088606) (lf 9150593984532266614870) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3277089) (lf 828750302298767380) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 7084369465202851627036) (lf 14966579355) (lf 14966579355)) (node (lf 663621) (lf 123151745384500) (lf 663621) (lf 663621)) (node (lf 135805189808295) (lf 1103489670241091596) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408225) (lf 7231862355198526914592) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106507) (lf 136347495235595) (lf 972886383511928902) (lf 106507)) (node (lf 11611234467) (lf 136347495333928) (lf 11611234467) (lf 11611234467)) (node (lf 117112149942421) (lf 9150611981338590085174) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124760752) (lf 828747002958528520) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1812111379) (lf 1035933474257109003) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 1144042956669141032) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224275482) (lf 1117009263874179148) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17114775774) (lf 7674512144379207122956) (lf 17114775774) (lf 17114775774))) (node (node (lf 972878685320413320) (lf 1144040757645852683) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4765294659) (lf 9150548925446248644652) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 9150639022727563657306) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211569) (lf 7305793440084505690132) (lf 3211569) (lf 3211569))) (node (node (lf 15100813469) (lf 8633941003393546321948) (lf 15100813469) (lf 15100813469)) (node (lf 129207314768067) (lf 981902372551442484) (lf 129207314768067) (lf 129207314768067)) (node (lf 843817) (lf 1103500666028621846) (lf 843817) (lf 843817)) (node (lf 3244399) (lf 891800691847708704) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 7674638259462424887334) (lf 1204359)) (node (lf 15235113123) (lf 9371909845535072895004) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 1144037459110920244) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164155175485482) (lf 1103500667370799146) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 139275) (lf 105557411659787) (lf 8191327254005001420868) (lf 139275)) (node (lf 95119165653132) (lf 1080969471201902632) (lf 95119165653132) (lf 95119165653132)) (node (lf 122610110882003) (lf 8043735284817523802176) (lf 122610110882003) (lf 122610110882003)) (node (lf 1108019663920054450) (lf 7305658325498614562824) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14295408787) (lf 963886874261880843) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 7896026213243641315372) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 8412679184486756958292) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 828759097855049740) (lf 3178765) (lf 3178765))) (node (node (lf 1946329101) (lf 1116978477548240924) (lf 1946329101) (lf 1946329101)) (node (lf 125908377182341) (lf 9371999926323713490988) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 9150666050922397696102) (lf 15772475619) (lf 15772475619)) (node (lf 3195211) (lf 7305703369191469744150) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 963856087935844363) (lf 8781559997477323096102) (lf 2483134469)) (node (lf 56628540153895) (lf 8855473069064303984668) (lf 56628540153895) (lf 56628540153895)) (node (lf 16107962577) (lf 7896071254737473241142) (lf 16107962577) (lf 16107962577)) (node (lf 69826438324271) (lf 1103500669920936016) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302663) (lf 128651921014836) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 981902372551442472) (lf 11745452199) (lf 11745452199)) (node (lf 9076770979996205891734) (lf 8412697187890150195264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 882780298319216648) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 1117010364392734806) (lf 14429905047) (lf 14429905047)) (node (lf 12013887643) (lf 8633941012189639344172) (lf 12013887643) (lf 12013887643)) (node (lf 140202833862875) (lf 9150611997831264501844) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 675621312126959636) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 864776894657495068) (lf 4228128799) (lf 4228128799)) (node (lf 1035945575395639430) (lf 963875879145439284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6913024039) (lf 1103490769484300296) (lf 6913024039) (lf 6913024039)) (node (lf 3424599) (lf 7231844337501482516506) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 5100601351) (lf 107764488110142) (lf 188423)) (node (lf 26940786663433) (lf 1144008871808172072) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 8486466144289054965814) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374702) (lf 828743704423596040) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10805715085) (lf 1035927978913873974) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607919) (lf 1117015860944044072) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564384981) (lf 8855473088855513284672) (lf 14564384981) (lf 14564384981)) (node (lf 136905573990584) (lf 5534689831825006821388) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12416360585) (lf 1117015860944044043) (lf 12416360585) (lf 12416360585)) (node (lf 11732696719620923834398) (lf 8265096202707324796972) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332689952801) (lf 8634112172065223917654) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 8191075026037589147668) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 8043600157037493141532) (lf 53330676293661) (lf 53330676293661)) (node (lf 565257) (lf 131948912148532) (lf 565257) (lf 565257)) (node (lf 1108012517094375590) (lf 1103503963892465676) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375461) (lf 7305658338692754096160) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155211) (lf 864785690750451723) (lf 972888582535184458) (lf 1155211)) (node (lf 8633859947400709554314) (lf 963870381587218472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510330671253) (lf 9371981917422762115126) (lf 121510330671253) (lf 121510330671253)) (node (lf 974931) (lf 6493974564656153624584) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 1144019867529101376) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 819749693805723692) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 1117010363385823308) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 6051225687487578062860) (lf 3227907) (lf 3227907))) (node (node (lf 10404368998033136959498) (lf 1117024658312331376) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624713411) (lf 8855419034664868462636) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714764496) (lf 9150612004428334268512) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391797) (lf 8781532965983954173972) (lf 3391797) (lf 3391797))) (node (node (lf 15100813457) (lf 963856087936237596) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173196812426) (lf 1053959967663112244) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 991333) (lf 1103489671583268896) (lf 991333) (lf 991333)) (node (lf 3408241) (lf 8781532972581023940640) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p32463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x476e0e282af06b945060309140a2b303ec02f9158a237148c88d51d5837647528bec06922f943de04190f6a1eb020c87a46dd8d421b72869c0ed21a5027603f809c8b6b1a8c2da50bb80d242ea127c069049d0fee04283fa84af01a412b425380d2094a128c06904a10956034825484ff020c13f44838d4a120a0a2c0670289026e03f809a813301fc04c45b38d4616ca2dcc6a30b7116de35185b689131a9424444858d4a1212240c6a50901121e352848680e7019403946d98d421b6236dc6a10db535560408d54831f02040c743bd80d60ef28ecc6bf0dad475e1c290dca1a3012486850b580d242d28eac07901ee064c0bd51958b4a00c28b6c0d322d914d615480d706d20b4a298c5310eee04d429a87430f260d8a298c5330a6246541b143bf80d60efa8e9d15b0f1d47462a98555239f116c28a51cd8c921be28e5d15f0f271f443c947a18f2a1e823a3c81b0e8d472607a812ca38f02040eb9164a38b06740f151c3841e08da8e0c137021d46fe1608662a37b019402480728e5b15640f240b18e5a02c28d0c4e30b0d459607780c48e7f459404747398ff21ce2395c05d01620174395880d0e7e468409651bb86d207828dcc1c9235946de03d8776a36b031407080eb036d0fd61bd83f4a2830ab48a0479f903a1e7a8d9c083057203121fec08507f946c617280c48ef702c43bd812e95e72bb4579863b15f546be03482bb018946b61878766a35700d404751a98e321dba8d3c2c10bbe198a398c731016146963738362a347017409743f58c260fd28d0c30b049d1c9e39380b0847708ec1225195a32a02c2403c81f100e1a228cfc05d04b600e4037519d8e321de28cdc0d104be0a9c3b3519986d20b628cbc1b9016e030c373864306c219948a5c36505dd1d9e02e915f0fa21d9c121800d000a452a8afc05d0e3a1d0c8af51958e5a1e463fc8790a2ab456c3a546fd802202c48aa86fc8ee31f443b85193857a198a8c8c21105391e6e3ca879aa2cb4594058518f809e0a548c6c21104611ca639480b0a2af02c48ab817aa3170af4339518981c20ba28c3c4510a5213da400c06910014616226846c84df01ec137518385c608c28c0c0e1052e0ba28b5c07f01c20a5c8b5517f83ea06c2384c7090f5d45f615d824e90030aec400517b904a1f1640f87c4a2f3456c3b74813902a204a397c72f01611ece40f87b2a2ef138c2c051758d6614b4376482190462084897476b90361daa8b9cb1706962d128b8c571097d45be10685c704911d8e40687628e33203438c516d80c2097c8b6477780be02c43bd81348edb1db43bb82d4a2db00dc0374721903a1c8289fd13f05a945ae0278098a2c301ec030820d22c209c43b09169903a1db28b3c06122c14596393881b0e3d1c2605887090e61458e39580b08f2f20343cb5161841a09128afc06f000604b216bc2d701611dde40e8776a2bb021406247038e0602c28adc80d0e7d1dee39f880d0e551c0e381872c85af1cbc16b87058e0a1dea39dc81b0e7544f602f803901a21d3603780b1227a1c523a0c7f90e991c0e3818741025945660e1812c8ebf206c3af4749903a1d228abc74922ab207439451538ea2078a8a8c1e1016244f43a8514f816e0ba28a6c7410ff21d928a5c12d00de452639d881b0e29451e3a98735903a1cd21ffc08507fd45163828766a28720943f6c81f0fd908ee3b380b10e0a1cba119c233003208ea8a0c20d048544fe0588775227b206c3934801841e093a386c70d100144ee00d9139805e08c289bc04b21891e2e32686f48e231c443c551358432086c34f513388de1c3e3dc86d30e1e205a389c713104144c609f832ea25f1aa4376477f903e1dfa389c713101e1b4a896c0ed040944ae35b912987661262893c6a90da5449610a8030a247159422587d922431ed4237511f8d6a1bb23c2c8230f0944762b187b3103e1f5a88dc1f32233048c0d8511788a213da88ac6a508a6137c29181230905444e59d911186962c32887c4270ce54436226846ea2171b0427286d69013202434447b5902a1ed2884c6bd0de9441e3d887c390461f0a882c0eb05d11b5e35086d68e171c2c3c48314a20713dc880c6890f8e205440450ff89321ec43ddc8230f7543f61a18345060209fa87dc5a90d3d43e617382df018916a6015802d0b5143de10f82c104fd43d615f827ea1e7158c40988150fb10c4e35a8357062543c626490ef889611b2876c017005a0e8a875c21304220d1a874c4b5095a043a873c38507f14396042838507fd438e8718ed707963b4a871c3e1079e3b423c6c1d9096a15421ddc2a905ae0d7c3ba881b0f190ee603583bb0d960ee2870c7f90e81085610982150d3d12ee36584bb21bf01ac1dd50dd80d60ee286dc2bd0189436634986990979435e0e985508dbb1afc36e50d5805a049a36fc6a10dbd434e2ba8446a1a301940738072a19f0af433043f9810a0fe2260c4c10d2a12ea866c57b0dc5432e2b686e2a19302141bf83f8a18f01ac1be83baa18b01940748072a187074c2ba8552a18301941dd50bf87da186a3f0c81f0fc142f61f684faa177175485a50b9904620826aac10d031d34966928d3509963552692c4cf09aa349285bc6af0da5116622b8459006142d610b82bf04ad42ce294845109e942c626884d9195d42be65c84cd199d42b621884371a0d) (ReplayFast.packedGroup 6 0x1e9403e8077081d4a36447897700f201f403b928d2532252428d8487071e2434217840a9277223c4bb86a91276255c95cc4d90da54ade3d287d6a56b04fc959c6cf09851fae3f592aca563114c242493b911e25dc354893b0da54aa63f8861ca5371a642da85b300ae0e041d1493b917a131426b84d1125224ec28f926f88a6120a439c60110e54486367813f065922f693788bd12924a6c4ab81110a421b8c352892909ae448245ed29b12ae22f41a992a910914abe13c8346a55b18d430d52ab8b3218a2954c51903124a9e1a1929f8d221b8a94dd29b00fa01dc94f88110f4a1034486529f911e25dc94f892909aa449a952c59b0b651fae3f587a2a5471ecc29692a18fae158a94fc12324dd4a76367813f09be12f294dc42f12194a6629584f8a51b01e403e844908aa4a32890c07900fa1e6422691210f8d25b61c7807d00f60e6430e8963242625b294bc8110da54a5635186e2a5271474940c1890a2149de2ce859b006149a622a850e911f4a043e487f1111e49dc371896d0d4649a2447c88f12ae4a46290926ea51f01f403d861aa3630b748d8528d89f62522945c65101894a2640990b6a50b048c2415281911e255c93992811292489c494888f12ae14fc93b807d00f625b494286310c361fbc40986f70d4e1b1c35e893b12e6132c3695285a50a1bca943c6f7250b1a2c37152838d1e1b8a940c88f12ae49cc03c807d0f3213e427d89290a4e1124228893b0d8e136c25c90c7090149ce03c807d0a32147c939527d80f201f4291851d24e725243cc8928a4bb0b8c1ba496f84f218aa447c07900fa49cc4b6888f0dc61a9434886a3117a24a44b1835324ca21243f983430f9606243cc8948911f497403c807d24fa1fcc3d587cb111e252427c88f78a4e1bda447c07d00ee1474424890d069e0d54933840d11ee223c4b7842724ff0b8c33d527da4e625b492e807d00f6186c31886f4a4f7058c0d852798b3216d2939d27324ef1b8c34888bd06a2223c93ac279068149ce92e86f50c9225bc939926fa4de2122939c07900fa148c28e8929129224343cc926724e31ea43e4526f86a622f2936c2e30ced49ae108827ea4d349944b1526780fa01dc931526580fa01ec92a52638866103292ec6c712761af44b984cf0d4e1a2c34b807924ba2524930d18724bf49643e3525d92760d0c37181890a362124494844b0da620443d9846f24b7045445e525990261b4a92bc43d018949562c6861c8f33113427d479780c21e643cb914522c60024122525380fa107c3935251802e08c2900c37d21b907860f092010115493e028809aa41b03b4906524d83a6492e07680c4a49300f402f80cb248a2034923c73b0e3d49160cd808aa4870aa41b4835ca4831a8c11b523f8b3e18a291ec2a906d21cbc3c9835ca47714840db52398a32063c00b809aa46f011404d52358a123552919c5010ada154c2a892318d8e1bd2917c08b2402078a916c1c9061e04b2915c37d096a43723b6c28304161db2198c2ad041a0c3c198453b891614ea914c5770dc546562d39194a44f1a94371522580fe06d2911c5230dc548861c483870d3d455e03d82af22ad487e1c183a2a43b123c097521b8fea48663e384f4a2f345e41394331866209ca90bc44d09e9485636385410ded454e39d9152a42716642d952118c9218b2907c0eb219a1102906c5750409482e17d8346a413198432f92078b3e18ba902c0570745480e0f1808d24031c843a951ff8b3218ba8fec7370e4547ee39a811aa3331cdc8ad9198a3f3101c04651f7806a01ba8fac02f046d47ce097914d049147c609790e10e0147be1be83a2a3db00bc1d251eb8d421b8a8f4c12f0e761cca8f3c495026947963939152a3c711ac08d51e1a1d608c239cc7390e01477e1be83bea3bb122c2dd83be86630cc43b751c98d8e1bca3b6c2a50eda09c28d5c7c10d11468e38f874702f5458604591610e45466e1be83a6a333046c264812ea32f06ac371438387060e0434f516f80de45248ac51618e3201ba89ec7db0ac543560768440a16311341c9846c86631d8c8a0432986521a5c198472b80d21caa298c1cd0a6142be21291968e7f01dc39f423b80c208ea411c05521a9207e0de913c897712ec25e481d855246621fac07d07e9206e031916e902b42c4857480d837a4722405c06b22c920260de91a2900b06f48cd480380ee46aa3fec2ad22c11fee029823080df0174037417b80f205ea121c0610485023e03b808e812301dc048427180f609c20bec07902f905fe03c817e811701dc04543f380fa0fca1dac063076909260308248848b0184122424780c2091a09ac05f026904be02f812e8263017c098413380be04ca096c05f02590fc603e83f0811b01dc04647f988661022139c07b04e51fd640a88088f7f20543df4789902a1e223f1c8150fc51e9640f87a48dff203437f475d901a1d7239bc80d0e6d1c9e40d87268df7206c37d47dd90361fd23cec81b0f391f6e3ee87da8f971f743e547c18fba1f023dcc7dd0f711eae3ee87aa8fe3200c3f847e990061fa23d4c8030f511f9640187e48e0f208c38347eb90461faa3cac7950ff91f4e3ca87d28f5f1e543d747d18fa21fea3e7c7f90f9d1d5e3fc87568eb720743ad468990161a22383c8050d11004638380108e031c0400846ff8dfe004237dc6fb0021)) (q (ReplayFast.packedGroup 6 0x2fc36088cc8db7211c43880692086019c7db886511561b6c19c826310b60c3c84a4871908e219446a806700d63ecc0348f9d1156171413191d910e12356034806b10ca124481e884711561b6c19c88d510b60c3c84848d98d7a1b5a46ac06900d6098c81e48ab80d6019c0328edb1ce6124476a48658db60cec033884700d61304474834b11551b6e42388d500ce01ac2608069210e41e47d2902d09221b6c35f86c31272236411f886491b7116c25f48d5817e1b6c98988cd8d7a155245dc0b50881218e431903d0b824112431c5c50b8642aa423ce95098a01ac03484eb09ca211c19d86d50672218c45d88d526e217844668631128224d435a937a919b1aec03580690bc218c446d88ff0696233246dd37b11de0d2c45b48d580d601a446d88d911c6237c35985e10ac618c496387d4917716ec805484789ca13ac2628957267a211c46a88de908f3a5499e80bf09ca1554262937f108e419c45d86b907664e0245dc8f506ae25d2423c0bf1d2a13942aa937f09d6131436c86a70d7e4e041d98955124e158c3eb83730f6607d495f8847022a22ea9c0c941126a24e42b187d521721704374537f80d641e29bed3790dd94dee3749379a27a20aa9bbc51d031206c27f0c06b00d219342f04e7f80d601a41e98263207139f673e82611cfd3f6e131826b1fb53a2e7f082631d154dd614882e8a6e714743714e5d9cba098c7b2501f861e4922750c25f04b6402274ac6bd0db2139427586bd098a030405a806b00d2019419d833910c63a5480585e10c9a111c1778ea104d6407a805c5f712aa249c49c88df08961aec2b187d70fb21ecc3df846d078a126274ac8631d2a4dc411f88d591b623649b688d49d2b030405a806b00d2019400980210bc221b43268237088e0bbc12e900b04d63a529b8c8f5069622ea436c06b00d24dba431c06b00d2219c43288630896158c3eb87d90f661efc878912b072e21c4436936f8b2e177a8d5c6b7235644aa9b6c44b2256158c3dd87d4a48706fc921536b8d9e48829b4c2fb06854d9e10482b504894d962918480a6c71b2437a5361a26a093a996c4f302fd46960e682b723491ff60e180fb02691dce02f81cb0e5d0b461c6869e859b0ab412442cb839204d2164c0dd00e509c603e8613041a09c411d82450ffa1da416687950c8109c616482710ee645a43ca872905a21902164c2cb05924cb4320535f86962eda310c62126bb0e341fd50bfa17e4d6e3f887c8a6b30cd41b9535780ce0194100816ea6ab193436286f2a6a7114c367869ea6a31b2437b534d8a564d34341867f269f185c8a186e8a69b14ac33e934488d31a0c23485aea697165c2d953498f561f9a439c5b50b66015c43953478d9e12e29a2c52b09e94d0e31985930c2d481e0428083240d4d0674c9023078e409299fc4eb0db51e2e362878aa67b1afc36c533b87324ce634487b908d93d5e32386749e973d5c7a581951dd94cde03f80150106009c11b829ea66b01fc041829ca66701fc04182e305394cc628f84db24dd4cbe321932d8fa21cba995cf53032a3b92994c3ed0c2d4c9e1f684f4a64b1374991c6c10dad4c861f6861ca63f00540138230a63b490414f4819802a009c11b4711810a020c90843158d5e0c52385c70b104d0c5618a86d30e22206298dc7b92633205c85b53178a5613da8e7c0850102473a98ac1f506e54c4e36086daa6231fd4413530f8d82139436d530d857e085c128530b85764c0a984c05101394c1e55a83951549087610e821f0d3d4c1603d82a50e5d4c0e1078250a60303bc22252ff80c2082437d52fd81d60db417452fb81f61dea97cc2b3039a458a76cc55d0ac23b6297bc0e10526027297ac0eb25e7074c06252f1857218a413f48219042203a977c44d09ed3ed60338fb4a5db116c94052eb8b1a16ba974d17b09ed3ed603584c08d0303b406f8ef686333ed42e18f9a86230c443408318a5cf175412b52e5838603ec0bd51e38086478a971c62b21c94b8607a80fb1dc11dee02f877aa35346a413752df841a09ba96ec05700614b6e2d092d98d9a1a7a96bc1d5020a051296ac4a307794b4e2b187d70f660f1423952d18c324b3e13683408cfb1f2c41587c90fe218d430b82f18cfa1ba2175c2f101720baa966c2fb06814b2696492cba59629dc2fe8c26a597181c2fc8a6ea59330e453a860118494b1e85c86e8a58b0cec96052c3867613ac36f52c189da1b7a95fc44b098e11ba95ec56525231f6c415527d8f6a209a939c4ed0a42160292dc51f0dc525de28f848092af1b0c36c494988b61442494c51d23d5243603e807708621032447c33b0db521261c290de8817223c4bb807900fa01dc92d89571092102c494851b121a4af44a4525ba52221221d5c7e30fdd0e861d0801b075525ce028887386fe0e8a424c87323d625ca205c40b12ae49cc28c85210f8e24344a488490f6a0e4c226925b08e1102e03e807709a64afc93e8849121a10bc1c9840b0f4e1ed492d8472a57f01f403b87c90f522434217839308154af621792990f921ea420652bb8f52103a4b1c52b0ac922f628d8455090521ce45e887312c54a361cc840e89fb14cc27e496d88961ecc236493b88aa121a45ec93b10221f1445e895724e64a5245ec93b10221fb43e287a5117a4a3449492bb121a0e3c2d9858912d94aee486893b1022) (ReplayFast.packedGroup 6 0x1ac75980671cda210476981691d0a008c0098ed11272157c4a886d509d63ddc1d3886d11dd2546032806b1da23acc0338e6d10823b4c0b48e851272157c4ae860b10cd24e60358065091602fc76a86db105a15544ae860512b617cc49c89549083123c26684d10db625722b9c06b00ca15cc4208e7512a239840b18e629cc301941e28e6092a339d4420806b00ca25427bbc06b00ca3c2676c8ecb07ae3b42730c1631cc125464a88eb29db30f2c8214e6b878a39aa402c30f10093a5636584c29ceb0f7c1e988410ae601ac83481631eed396629c87d30e891c26384843a91b701ac03386990d26130a420c84110cb238437148418ae6008c0098479074515ce46d8023003e004c2b985210a3e0e8c4328127108125c635686d290cb007c009812700d601944328e6307ba3dda432c3d1078639822b9c8bb0ae5210603580651cce3e0c1e38f7a8ae715cc293806b12e2219472c815b108139660ad85849caf1c540374e55879e0f6c765486580d6219472a8f8307c63e0272ac3d1079a3e2a432c06b00ca2194731497180d625c472a83d1079a420272ad07707c641d249ac3df07ce426246dc06b0dc6238472a83d31c7a0f7471748419082231e1e9806b00ca438a420c85b0a4e3ed4035806700ca3a147698ed91cda123c49a4573918e0f4c2b945e1841a08ea2b9c5730bc22104463806b1cae39641ee83e3212e236c83a4e5980d641dc85283d911b6426272bc5e11082231c72b806b0ada396471e86e29ccb0ab48b34e5987ce231a72bc06b07ce42a2463c8410bc215cc0358065118e25c472b8ed31da20f5446d8eca9caf25c40328e571dae0f0446d8ece9caf25c403283c907863b3446dc8db02b6161a4b8c06b00ca3acc75c83c91d6d231e2f08841118e25c48658e5580d601946e28dbf078636f249fc93f1da525c62f08841118e238486549418ca61bd2470c02300261a9435183a691b7008c009847f0745231e032806b1daa0f3c76d4841908215cc03288c702c63aea463c5730bc22104032856b02c636ec371487183124da2420c5e10ae621041e383d9071e01ac4388571118d21c603588e0908317842b9806b0046004c42085710ad6058c274887111b641b2485cfef079a3faa420c06b1082231e0b1907890830f34420857709d2231c0b19070918f008c0098871a52a0e9a420c163210517862f086db12ba242c42088710bc215cc4a086db00ca231c0b18951878a3ac2463c95d08fa231c27749418db601ac011801302c63c2423e84ef12820e9a493c25b201d23860b18e949083210443885e10db62574032892309ae2384493893f878a3b3a493c02300260e8a470c3d310e1231e2f988c690e317842b988711082109c36d895d00d6019449184d711c201ac03281631c9121c62f086db12ba15cc420892309ae21c40b18e5690e31b6c4ae8871121717cc4aa48418bc215cc091884106a622da470ced310b70f941f390a48ae701ac03285731cc6216c1f28f8090b717842b9806500d6398c7c280bf016a0f9c7c185710db6257422385f30bfe25544a88939128215522b9c3d310b615cc36d84e18d82138436b457390b601940348e5b1cd217842b9895d0b8a231e2ff8955128225422b9c06700ca15cc271816e8ae715cc2ba88659cce0f24732485b80ca39a40338e551cbe178442d8e5902d2399c1e484911cca15d449a485b80ca39a403381dd02de21942b8885a90cb019445d885b90b639922f0c0b500ca156441685e110ca1104732486590ca15642f0806b00ca231c75981631da521962ac86db0bc202fc035806900ce019426284d909a6133473a892d127e25c4260890b10ca154c36788bd11c2231c74f823f10e9231e36d88c7124d410e1e28ecc924f249c2f0882d016a01940b184411dad249e03285e1105a3ae40348e990db6008c00983c50b8a3ac423e84ef074e25049698926a017165c2da4fe18d321a4c25f4fc18f3e1d827dbc2b32359231e26c84d3125a048c4638353109d39d626c84d3099a24fc49686cb10c921c605f80b500d642a485284471272155436588708bc3178473a882d016a01ac1e983e702c611048524fa588fe1b8a2f0c3d3105a02d403584411f0117762f086930bb93e760de8fba9ed70f4c7b54f0987be0f4c8344e95a0ea0f1c8364e75905a0f4c72bc0b500d6110483a482d80d601941e5882d1c930f9475948e38336238a723ce471f82065c78a4e478336064c78449758e7604b24a0c6cb10d9245e35486e8905b0f9421786db105a136448b482d885e0f2c032806b105a01a474f80671cda10ac21c805b1da6058c0b48e631d0a03d40de89410e060c3c760494180d201ac0328e9f05663b0249cc6c51fc124460e192fa92171b1c43248ff8a361b8a47ac8f51cb239140ca8e5691eb23d472481971ce923d60cd81931c8d238e04691fd023522ae46d8eb290b701ac03283cb1cc5211e035806700ca0f2c73646db8db622ac423885b11c6219c477886d0c062542477c8670bee2552471c437085e24444308fe10bee242a423c8470db622ac05f84e50aa9237e35e86d891b70f341ec906891ab1b0c19b86d8915701ac03283cb07ca3b52423c8ab108e1b6c0358065119b3b6c1e690a8908f0f8436dc8470db622ae42d86d690e302fc03580670aaa236c2a9486580d6019c22984be90b7))) (q (q (ReplayFast.packedGroup 6 0x43d606791f8a1c700f492244fd88a213f2855c2af04dd207606b881c87eb106c1fa481b8562206a809c51d20253e0e28d8f8292ab075c4aa48e183ae2382496c03d125942a619d933ea0d30b0c973506786ae447a82ec51d25d9416e0e9920c901b017c40648038192200a164c0450591416619d930ea097075c91a4ff78c4643da7eccfd91fed41161fe83fb08aa0dfc243504387fa0fec1c59280a02706242894ff7813a3fae00d83fa9fc70624288869d068d3f6605c827f005e0fea7dac2c101893ece25192009f63048c2434faf8866158a43fc34b06a221fa7c9c69706813e2e10085809f0b0d4c4254f83831238027c0c20f049d22561a888949ef70bec1954f77a4be42ca79cc6c50de93b4e15d82549d9700ac00b82369d670db41024ea5841e094a749c69b0bbd39fe0de8fb68a6b0a0c29a4e7b8582189432e42cd841a0b3273cc053024d39d61cc92ea9cdf0d4c1aa8b149cdb147c2414e6b8bf63942731c6cd1cc3165c2ec485ba1c60f4c42d4e518c121814573495b806a256a727d14d0265386606e9236846b084411a4e0188aa14426ecc5a30061257610b90f492b703248b049558a16154a4a8c95112aa268c11389b092ab088c11289ca92a3261c4cc8229131124e629086e29247083c12b484784f20a6a156c2bb04a100868aa817e802700841e980650026019c010884700ca019c1568e6a908f211c73748ef8d1e1a2c26147138e261ba2432c03d12a115ce2b8809989e21542009c0130132008c2b983a308f2219404c48e9836e063a470c50b031d231e0de80d70ef5218611885b6813302642b9802110c23dda45dc03d10cf066c0f0c0cb03c1218605a88610aee1102430c0650dc60f146de483d8aee4a52156c8e105591f4e24588088ae700841e98021118e15cc3e980210922044443088bb0aea4d5c0fb8fb511d20d3c41e4861822223ba3e9c5730222019c032816f0042231c0108573016a110407a80bf016a019400f80130ab215d47da8edb0396108424a805b0e8a07dc3e9883d0a7213c40c78e7b032e026c72842ad816a110449c86e281330f4c010405b839612540974021855a016c0358099004202d41f290750afa1102417c4790dc50ab62b980670132019408881728133008402d806b013220bc15683e720b90ab6417805b07ce0ab2427d0c9108322f41d1482f82d20082416c34d05a90ab6069806b00d2019c7d8903b211e097c15391b88133026415646db87be0f9484b42ad80d605a4907885a813301ac470842c8043016c2b9806b00d200847ef80991fce0ab436d82971fb2096c05a8013013601ac70086e310c214842208867085e400236dc0b50026027236ac46707450ab60358f150192019c7c980f500d23f7c01b80c1016a3fdc0e482b3061e48b48d6874304b61e4c7ec835d06ca0ba414082911fc601a40358fdf041a0ab4064826f0ede1c64131806e813315cc035806700423e4c07a80691fbe016c8b687150e7648b47fb40218db60264010805b0ae6019c0358faf01ea034401b802300260f7c73f909700de0e8c38b846723f50266010805b0ae6034405a806b00d2019c009819103361b6c81c8faf1e7206f404c82810daa45ac14990132096467c10482ad23511b56033806b1f5e01a481c905b0daa097c8d6908c8db70f9402d46d580d60a9c1599058804300840de806700d607047d9857300ca044445d857102dd008605a8021088110b61ef8e2e8043016c2b986db0eaa1b542168719006e01ac034806700423e6c70c80f5233248a481d402181a201940888067233e0084914816e804301ac00980212482383a36ac05b0ae6034401b87550e3201bc088806700ca48ec36a816f09da182c42746db8ab2016c06881e30dab02fc0c8801f00d615cc2168e47031e14640cd806b1bb21b8a216c191016a004c04d405b80d601942b98eb30daa1b6c76989231d0a016c2168ed10aee2102216c55900ca01ac0338e6d037a03d4097915b0eaa36fc05f80b501b2078c0c8819b0326393c73c92390dc5016e032806b00ce39b42b98eb30daa248c74281bd01ea04bc8ad875511763b4406c842d03c606440cd805b1c9d10b62af882c80b70364032806b00ce39b40de80f5025e1d0c38290e100d23a7c05a805b00260264140895b1d4a25541498437085a3ab441782a70161256e032806b00ce39b40de80f5025e1cf48b480691d3e0ab496f4955816a004c04c828100d201ac0328e9f12aa0a4c7498ead04b20a9c06b82d4925b066c4964955816a004c14a8098925b032c046492380d6019436d81691da5247636783328db70194035802300261b6c233846b07463b2a420c06b00ca36fc37146db80ca01ac08886db1082393c05a80130136019403580671082393c262811102de01940358dbf232d2106032806b00ce39b407a88411cf2070c8f48954908300f4032806b00ce39b407a80691d3e02fc00f818f0322046c399873b245a3b0236dc4c500d6019c45e891d0982149c29e86db1246136449646d580ca01ac4208ed10daa0f847694955807a065c08d49398046004c28f83a28dab1b542748841127125460cd92029273008c00983a31eed210636a806500d636fc2b9811124522102471c03d0196238a420c84111df0194033816e9083019403580671cda15d42be8ed5091e3b4a36ac8bb00ca) (ReplayFast.packedGroup 6 0xfa45dd8a63259a2e9485b881127ee0e3c9a585f5277548ce4f891a786962722522c353178528269698a0927b928de1a98bcc94134b4c4ffca0913fe4dc250dc0e3013528261a78353113a2f12502c631221d27fe1a5935688d320a44ff846894072fcc1a98a1093ff187c9fd829126ba16d24ecc02d07f5223e1a589f48c3f165c2d9861b86fe0fea281c5190dc511a613b827524660b8c414861f08d2186c414850325a60d4c2ff8a1088d348cc41482e304ee09d4234861fa3d614149b4861f27f511a630d92331052140c171826d27e24b4c1f4888f13b20e644ff8a43148a1aa42f38a3d14061b4c40887b308e60c1c2344a03898a132ca028a1a88d31b4c40887e10f6611a423649ff90520d4c28149d986a62812447d25506a61fbc3f987e30f565004409858d140e282435485e71406223c4ec82f50fea1b4c224844b098a4f144ff488f866a0dc230dc8290a064b4c30d8353146d186e414850325a6186c1a98a0e8c3748cc414850304ee09d413692d307d2186c8f5850526d2187c1a98a3b13c628d417a92f90896416450b461fa7e2469a30dd2331052140c171826d27e24b4c1f48353147228ec354861f146a186c26284cb280a285a30dc6d310221fb49fe861a8c3f1aa49de861e90534a1c37b85052701140e91982e304da4fc41f49235111e2fbc5fa92550fe220a42ff8bf323d61464281850517d24da49cb93fd8c6219d29cbcba90d6a1ba4296837506e20d0c9fe8be4911f4fc496993ff139e30dc5ee8399280630d48f585190a06141460c888f280d469e35f91a7272d223e44784c70d822ffaa03cc1917ba30dc4e782e327e20fa49fb87d706ea0dc41a181dd0d2e15940a7852d09862ffaa01c3990d52179c6159403098a132c5ff940588b64f12a01c3e9252e4fde3d287b327ed4ffe171826d07d249543f787f30fc61eac9ff9401873239d42078221010e0a829ffc3e904da49543f8882905c609dc13a93f117c617fc5f091eb0a32140c2828bd727fe50045ed53ff8c761ac4374852d06ea0dc41a193fd17a548d61f4923305c609dc13a93f117b22fac6149235184e47ac28c85030a0a30549ff8c2128031afc9cb88d5234f188412791a6a7ff308c136863b0c3e1ac43f888290dd214b41ba837106862fec9fec697029e130a91acc29184609b41f486a909ae0e4c91a53fba37e19d2919d2d313d648cc13692d307d220d41a5835313e627a492a87ef0fc639d4113898ca24714b489153ad9afe131c6ae523384da4fc496983e913d64eb48f585030a0a48cc36084e5097148ce41a923324aa1fbc3da93fb098a0d0c34b86d6a7f74fec1a78bbb27f22efa9fdc9c1138a4fe61cc90eea75b4b4c9d69203069e4dc29fbc473033e103a9fac2fb25b54fce611860114e54fc61c283faa7df1a741a152d38a3a062496953ed86824fae34d85b2a7d33e4c37b53e7899628526a9c4cb1aa54f96371869106814f8e1ef8daaa7c3182c2f98ae0a7bf14cc27a53dda75e4eb29edc52d1a910eae1d592eaa7b31f14950488f898a223a9ebc1f506e94f561a58cbe99b30d2c66c53d385ea0c229e8c34b19454f3e35a83570dd54f362fc8c0ea797079c06252a9984e30f49548c1ca7931f2c9e3c82b0dd14f1636584b8a5f3164c35892f88fcf1ee43f353c38d8a178a9e0c3ff277f0e349d9421f843e08442da53bd8fde135c92c4e618d9639829ddc9cd069e2f1a9dcc6990d2612e29dbc4d50a564e3c22687c70f8a1ed43eb846d07ae158a9dac1d5020a063a880c59322014ece1bf85b2a7631a1c23753af86a60d2c4fd53ad93a60d3c5e65395a72a4a029d5c17926d14ea61a98a46a74f0d4c52152a9a5524e3a939d05524e54e960bc8342a747165c4fb4c0b8be2302a9d0c1790fea4e7e1798342a73b0cec36c539b8d6218e4374539791aa4e5a9ccc35314754e5e12785dc93ef1afc2ec483593ee20d24f7c35313dd4e561a9834b13f127be1a589eea0ab0d4c1a589fc9fcb414c7f2855f20a90c5e11f8316a72707b41b94d1b8a5614b468d53918c6a18ec616538f889a4d129c6c46d09320f042b1538b89a613245fc538980620c0c9c3c45f0d3d441e2268799220e11b29c2c5331aa135de6bb8d86a7070d4c4f94d778a5635da9c0c69706851cfe15b873ea6ff339c66e85f515394dee4e99371939618044c453578bfe27ca9a9c7c30fa94d3600d8236a65b1f0c3cc52a98b1a4aa43e45313839e0dd297dc4d508e54be691c861e90432084369461f8b2618ec30f51338d5244ca976c2110b6d4b9e08a92bea5bf0e5c87852d3a5061442940c9d1069e2f2a939c9d5069e2f3a922c22f0b6d490652381151a8948e63fa87eea46f073c0625235a52e1ecc3f6846d0d061872919cbc5245f0d3c4e549eba45e0d4c1a589eaa45f270c1a78bbc906b273c1a78bc8906320d4418520d8d5a4962901cbc50bfe2f328fec2c10ce939ee37c86f70d8a39ea8fdc6bd0ded47e62ff85fb148d46668cc855b0ac2381a41ac353069620d24fbc34b06a627da8f4c2c10cbd46e613a91a9802603128cfc4d5098e300a8ccce050abe390244ec60114c520c6418834f113945b6065922ea2af07148ab4865819621928b5c06125f145a60eb92329d6703ac7594ed987a63b6249ac3d31269459e31a934ca2c3071c99651558d4a4d4a87bc1f724e5)) (q (ReplayFast.packedGroup 6 0x52de583834d177d3016a5a8c130a523012a5ac52d0a562fda46dc0bf0aa6236aa34c3ed28d152ce531834d149552c6589834d17952f4e5ee8bd5230e42f45e954af8c0a182c53a54ad8c0e17d461654ab8c0a30caa54c6051835529e1a1834501065272a52c5272929528e04080830689528636486f7292e4da2a4fcb81230e2ddaa4ec301060600c2912c0812449526e36986af0d5a30faa4cc3450686020c34b948ea92f06042a85495a7021bdaa49c2b904fd52460eb946aa91f43f41a2948d85821bd2a45c2fb0d925134199548983ae1542a43c3411fee1a7a8a3c11b228e078aa42c3511741520e35183010b3a1a7a8b3c3ed22cd52061a88b8aa8ff0cec36f545f8a46517aa3ec52927b242ca5aac60516a94b462c9863b25a14ade20492b70ac551ee3028b7ea8f307e41ba5477a59a1b344ae9472a8eb14b46565473866a3deaa38d0490b6551be86e85dea8db148c94a546b818643f2a34c4510a6619f427a5467842a08c2a32c35106962ce29efc45127bd517e275945ea247131c89154638f7e1f1a73dce7b27d1518635486af190528de1a58a36a8bf048c244545d86a22db29edc52b27b5516e1ab9174a8b308a41138a56a8af0aec33a5455a7fe2f32a29c229044e2972a28c3531481513e299852b1aad3ec62918fb0a89b25741a0419983320ff2a25c42f0ac551261a88b3ca12f0f841ed83cf212d511e34d83409a9f13446a74199a8720662737ce6f13a551161a989a6a887089453c544186a226ca689c6a90d56344aa1fc6cb0d3d50f61118ad6a877089453654398d4a23faa1bc51b08aa50d602b8053090d4bb6976827ea85b2f9c5fa8be9285a2fb2a19c27f068150c61a88b68a85f0d445ae542d8a562c327bbc4cf1eed50ae2ff8bea961b2c348a19410a8530d2c4dac9b51621353617a933a9053112c6a6455b9052156a3d5c229044e293a2adc7ab0ab520a61a583531051067e1a9819ea84f069c14f542586962cc2a11c35116a52e3e1a88b8ea8432f1c1a68b0ea83f1a5ca0ec24f0bc54bb62ce92eca83730ac2fa8a72940b1ba45028562a8330d445c4541796fa0d44606541586a22e729dec44d0b261ac458693bd0fdd2d0e1a58b42935b0d444d65413905650429fbd3f71785504631d86b10dd1503e92c87a7081150361a88b80a8170d445ca540985ea201c94b540786a22de2a02c35116f54ef69de87f4a8070d445d14b4386a22d0aa00c34b06a22cda9ffc34d16294fde1a68b0aa78b2f041a68b08968b0d2c1a88b44a77b0bcc1a053978696333a9c6cc1526f718045364cd1869633429b8c02b04fd4d5e5c0938f17154d26345868d0bb106660cc83fc866f0bec96686c3066e257419552d3844e297a147c399051d48d600c917ca4670d345dd52038d7e4e722e4c52d0dd10c3618685c8a317462c33d5193a32619ea3e0c7db0f821ee4359844b0a5a4e32824c69b06851436286869e9fd72d0c7f1c35117993d461a88c34948b0d2c4e549c386a22cea4dac34d179126a6367813f0979268e35e86f290530d444d2455b93460d344df4317881e4d242d74199905206647a883170ab626d44d489c290c32d941a88bee8fe7109c31886768ab706647a88317136a3f8c2ad831710c21fca4d3c35113711fce18b81991ea226d47f193f10fe63f8c1a889a6936318c49e749a7948a26e23f9c3511ea2269c4d889bb0d52179c4d987f310221b4c26284cb280a26aa3f9c7e10fe53f8e430937113a6291652291ea9ea314747f142d187160b424dac3531369398626584d51a9d26d618b886113691e16017801b0f092c362c9863b0c2d26d60cc89b5148b14141a249b5936a0c5c8f58e6e93ab03bc17449b5862e29123d5c34f13a9066618b81990f562c344da4b3386a22d92586d2d313530d444d449d9869627061a88b32936b270c28e90428f570d4c18b819906aa2c120ccc31710c209b41f4819925a626d496987ab033e49543f783510fc6269c3f9c9511ce91eae4e089a313960e6492a828f8fde1fcc3f187ab1cea0a3c20749b5939e156e1a889b4833f0d444d84199862e27644308feb04da0644093904906a639841f483551cde2c3458191eb24aa0e6428c85050fde1fcc58587b50f56103c2048199033e3d442ad8472a0930d4c5224e6186aa2c42522c355161a18045254a3786a22cfa504c34d162127ee28c91ea93ab0d5458048619fd60fec0178785871a0dfc4304469809e026a18bc08525a611a4824831723d614141a3869b06021e141fd80232362031491a829c8f0b02dc1fd801b06fe026c14f861f8b6608da18bc31725a611a49ae89ea862f11a49f483168c23179c5e34317862e4b4c234935d0c22187c4fd89f10a061a8c9ab461fa466140c351834b26f51846969846926ba0d3c30885030d460d4c9014611869e0c5c969846926ba291218bd2d308d24d7441a846925a64d745048e6127e228dc4ea89fd13f626fc4c686a909aa1b4c4078785259a275c19e82f50c2227b41a086970986187c094831713e9412605c82dd07f60a7400d809a8c2342e4354844b0a5a1c1c48b861120914d76171928785360a74027809b246b038c33d4e618d3a14341a349d593aa0d2c4e949d589aa0d2c4ea86a90da6203c85c92cd137a0d5c9e791750c6218ec4e28e61139928de2348a0925a60d3c51b835309aa) (q (ReplayFast.packedGroup 6 0x2f542958bdd17a22e1c93d817917b6412498b444f889e2d2c5f783ed24f650b25a5c4d31fed113e6098be7072610bc269905917ee52d488e90f0881b22a4206844f03120d0c34b939c889f22a42069289169651b4227835116d62df45b28b9f0a562e0e1c9842f09a62db688e918496d72d2ca3688a9081a113c1a88b6d16d62d7429583ed161a49ec5b14b6da5f60d4446a8b2117061ad417a90f320b22db2879c4d30726112c3e0852d267243cc415942ea5431f1c3da9184940b1acc2968a04969751b4454840d089e2d2c944c33b11bd2d2e5a59422a20314b49cd4b4b970e05e493d88d506a22d1c58d8b5916964c5c22686b505ea44045a8527b8d7e4d2c93d900a881b22a4944840d208714740c488df20862362206c8a92512113ca3688d9098a0d441a589d9146e2cdc2068b30a51322a4494844f115251b41a8834b168a276451b8b370a562cc41f6938f161a1f1c59e87b523b24d2c262838f230949ee02b929b290608c2694d1871a0253bc694525980ae44e689c83a2a0931f2ca09444f915251b4227949902f2062446c84c506a22d345c48b5f29ca2de2821c16924f5113e2278b87a09251c42da805723c1113e454946d0312519419b941929aa0d445a68b8d16f22c8c1f682f5089e480c5c34bd3831214748218512976b18d435a86e8974f147494a4b2f872643c2454d46d01120624824851d10e64a6c28a48a389aa11344518ba711521abc0bc86d310221f1497783eb17a51ce617c8739023122a69c0948e8e0304fca45463f8422524a27cc5970b6d113e22693bd04da4be2044cb2f28da530c27c870101122f845f98c11186a1036226925881132cbca3684f90e02530c20688a917aa2eb45848c0d072610bc0448c13216e204440b87b30fb643c42b18bf707d7149c18ac6c70ded02265ea842f072622cc98d846d21e21a0c343844f176a0fac35786d31022205c3d287ed0fb610442b18089051214bc30c863f0dce1dec18a4bb58726102494487a6915322a4226839321e646141f687b926322ed27fbc44d072610bc879918507da1ecc98492a0915322a45d34b5389ea529427d48a9a63646141c7934b0be62f6a206cb2f28da13e438094c317a22f9c5f78b05085e0fb44548683186220443d287ed081a0a2430e48a997de0fb4a3e8be511522d4c5fa86c7186220443e290bd02f2523a618d0b717512d4e29593d926891c06a618bd7175e30745f48701180d2cbe27c8191165e30c47fb835116a62e045ce8b5725f711341f684d321e70e4c21790f296a70d2c1a884d516a62d2c59086af072610bc3698811102e1e943d987db08224bec2b18569007a07040f04b5389aa0d442268b530e0211345949259872610bc1f690f388da10245aac7a90f6d2d4e58d8b5305ea1abc3698811100e164c5a8878b16a93fde1a88b8b169a2c8c5bc84d70e030e4c357870098632cbca3694d506a22d945ae8b4716d22c741f686af09b210bc369947d102e2d6c3ed86c711ee158a597d46d03223fdc8798351165e2e045ce8b5729c62e8a597c34b06a213545978b2116962e0c3578393085e1b4c40888170f4a1ecc3ed841125f6158c2b4803d0a5e0782597c4d506a249646188b2f173e1abc1c9842f07da503a618c4d50d5214ac6185259889a13541a88b1b16b22d4c17a86af276e14ac92c86d3104e2044374860f100d50be30786e8a1e751b47fb835117162d345c68b790d521c3e26b83930e031c3c8c2417b82f61d043804ff7a9aa50bc1a88b6b168e2da4354852b09b230c62178b9ba1e61b4a27cc6a309f24da4a4592cd03023fda27cd46d1736530c17d84f929c230c45f08c3d182230d4a71c3ed072610bc9c793aba4e21022618cc3129be4f12618cc310f8e4eaca714c3190261ed48c2838f0da61aa4355934b1861538e98b879917c60fb461b54e197ae301c60c83ed07264eac88344f9a8da2f445fa8be717de2fa41f6852b085e4e9427c4b9b97362d0ca6fc335262951ee0d881b501be027248ec13f12392e6ea6f94e728da4da4a748179259a0beca71835129da02e415c82c1088219dc94d92d928f653842f98b9aa9c31354a7054ef889a42f2a76d2ed04fe53ae00c802f0745538635494e0a9c74b344ae936902f20beca3694e306a22d345bc94e51711538ea6094e31239539ea6f94e729d34b344ae86c928e5539ea36936902f253541a88b6516ba2dac5a3852b07da10bc26c84f8a9bf4da40bc94df06a20d2ca328a3716622cdc26a94e587da0e4c88354e3827e53027fbc6c905f64d449b18ff70aa212bc34f52d98d46165c96c54e1a4be4c5e2269316a9b717cca6d54dfa8da2762a6ec54720b951565a19454a9b7182c55b54d993b2533aa6bd43117e534e626c8d38a9ab0d445af54d386020d02a68c4d91941533e582834d1779533661785f714ed530ea618c1d09a62fcaa61c4d909ae2fa2a35c0bb28d50076040801d294d5306a6184d309b25302a65d49d0681530ea6584d72985532e68e84d11a6d53261a8949ea98f43742ee54c581020d0aa61c4c91aad53062668d2698ff1aa435786ab18fd52fe27588d8a61330dc2958c0ca237148c091911b261206d2a48c6bd0dee154405d9490a97b461c29493d8a9770d3457f5233a4662c0aa52c179294952e62c986330c314d4e35786ad175513e62b1935309f1) (ReplayFast.packedGroup 6 0x1b1c37b87012462149c1a89499030205e404084d5113a3e0c1cc88a2913b22c49c593cc8c230d442fc94b10f16184244bc011066e227458a8b431136225ca4c923103024e2c5d085fd14b922961a688a4913b04ac008889d066e526491881790c620d4461a858d256e22be1f68be0914b0cdc7f1489d866e5374441c35118211ce65a18b14851f2cac3c58b268513497c977428587320a3c30e8285051104ae00886c714125364a4c808103021bd40958883271617e45b3412b86a217e4452938b17e100460088b45113a53a4008812b0e72132c22588af163e0d445914b1f85f21634a0c48af80224dec39cc33707232e2c1a88c1c825700445af80f986a22fa2008c89d29d252640c48b310256135400880f907220d445ba43918b1a517422682f906a22c7a17cc6af281103e626a9499031205e43569261282e112c356858d28120d44590401189aa53a4a4c818902f24d4c0088bff17ee163422692970f8a1fb440384f705e6149c1a086f904da18c430c401189aa49846068bad0b1a112c26a88af116642dc40887b30fda201c95f846d05e60be407c839907220e6c1a0801104da1e8430c861d083e0fc2095cb31113a53a4a4c818902f20cdc0c8812b0e7223161a88b768e73112c24dc49b0b1a505224dc351293e2eec596412b9806304446488c5186a2ee48cf844b0a52461c2c686bb1f06126c3e38391073604ac3da87f50e724afa598c89d29d252640c4817914122cc45ad8b330b1a0d445ae8b1d08a2461c5ddd0f30f8d2cc65f38be508a214a435684cf230e126c3e381291026522c6184a09866e535a4dac35117e5227695e889d0696536444e8b31136a52845049353136a0d345848b071eee0fb49ce49b5869613544da818926d24d4c2c6834d15fe2c1c85b844b101e1c1c17993f69663227419b8b4327fd227644e94d91fd61354a508b3117752f26408949a97772f249a98bbf17823ddc1f68bba913b06249b494d91fd6135444e8b3186a22cd459f8b1916621ab4225858d1a993fae19b8fea96b70d445ad53f783120d0a9ecc6bb05ea1a229c5c65121f24baea3c80c4a4331f9c73a449b893613da1b3c7e725d50cde0448367066e446e5c2835118290cde1b3833717120d4460c431781621f3c29c428985120c5a19bc33720b2446a7bdc35118352e36114943a96df0beca268f7a866f24a41b3911b29222e349c58337168b2dbc1a88bf8866f0cdc2c684510a6648645a293d8a43311441a88b4d16460fb48799218a7b32c2c5eb8be907da0e6427a828f0f8e49543f1828525d54e2ea038c06971b2e341a88c1ea5a715448fd52bda8ca4fda88dc36728ca446a91cc34b1941446e1b393f6968b148c5a250f385ea1aec3fa50a9a80a30225e7cb9706a230a21b3c4dd06cd2d2e95e86ec968b42a434a9422962f2c5c1a89442962f4b4c58b49d98c0629aa454c4c727f1137619d9314881348e45e942f185e218621b3c9d9081222a49ec8367168a4e741a5834d179e26d429583ed16962c3426e91d9161d2d1620493d911520d9c5a2938b21e6446a9c5d38b0a562f241f68b4b161a13748ec942086cf518ca388bcf0a560d2c1a689b5296e0fb458690b3161e1f2c3e291d910561f5c262917506ce1592a38d39d28c551ae19c86d8a8c72d14295938b28c62cd459f83ed161a42cc59e87c523b21f5c262944aa8c70d444da94b70b1a0fb4359845121661f1c3e487f50fe20bcc967861ca8bf05e49cf53d991524f62a17c67f09ed50b61a594b0a78b0d345bf5173a78a2f2a5e7c34d22e52d165a28bcea8531acc35a8baaa847048c2758482a39f14aca3a4bd38b1a1862454c4090312147445486c1239e116c28a93f107f6006c87e947b0172027427281b3028e12fa454c18911522f4aa09c18911524a4a9e2c3511681126ea31849aa77b0b441ff52b78f3244769ad8616a22301ac0625043805e1192204d11d08113e0e95092ee881310244ecc089138510269de9043081227649ce834b072a10bc1a693c5160a062428e94dd08aa3e0c88894b693b34adc4ec83510a462cdc598818929ba11547c1842f072a2cd4888c5150a4e444295bcbbd17822eec29184551f060624a6e842f072a14542938bbf22230fa426692b6881344449ce842f072a0fb420487a30f860d34859834b160e2c14a07c4dd11b14446888911b93b20d4488a945f22362cc459a8179085e1334a5e540187da1022888c6a124462ef24e1d11113862f12821d40f28020d2c82193c4a81f5004a07835120862cdaa07d04317815006879939d25f650a2879d0f3146e2f22879d0f325f60d44598511da932062488e53d9a8024f129deca37136944461a69110a73b0d2c919538b96620d445dd53458f861f7a98dd221077d4c665bd834d197d4c26160827ea5f310c420452bba5761f22951c2c326c149ee2d98057046143ce97d8bba81132e9c04448a9a8d61552206c6ad24c10226a368089081a22a4879911d27ed43ce879911da0b25242879c9b5299e4f1497d92329fef18c429389a297ab0b04502d2310aa21be2227c7d7104a2812044c44f01112dae22e869e889f2dac227840d24652dae227840d28da2daa5c3c4d3254643c25b5d3f7278a2d2e5a594ce889f1034a36844f17ae2fa4603839316d61314991938a96d730641f6910702f22e1a227c44f17c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec0b74b9f82c206ba5cec6cf22612e4675c895b1e552e2634e832a97034ad42774b7d96fa32ac2698cce96fb135ca684b799a8e134c6c54b7599de17cc6714b679a3a14cc6954b65a02e3a847534b5d83b20ca25adc13b03b5040e0d386e282030404081869e8b1f1aa42c74b4583e64f2a595cb2b202e098c7534b3f967e304a5a1c6c328d50c4e11f8312964f10bc5934b3f983e2f8c5fa8c0517052cde56f823f1b052cce3518938966302540d94b2d86962a7a595c26104d63a62594c42f17bd2c9e1c984d321392c8e1ab86109643025414e4883910633b258fccc50696304a55fc181034e031415e829c94bf2e9c13c85990c5e4ecc1fc4a3783020d12457c09505c20a72182c30508e1229636585da9147179c2fc8c2c913b062428a48978b1a185a449c44b157d2246a16917291070d2c61d4861889a112c65647018a824d5230ac9390021183e27691d886cf0d9c8c2459187ca36ca2c7c6b30d6a318224dc60315a10e6e276858687231acc299845125d21ba21adc18106850d6632886f485f3058c2c342f188964cea144c52123d50a1622684511a4d05eea46834081134d6c85e401182f60044044911a802302240bd801117220d44611401185e24454044828905e60a140bd8011179e0be41ad90a9112e14ac226839a85f30224142817b06b602240bd828500220a245e782f120ba149c35486d30d3a14740c48b230a290bc604482890d2e0bcc34e828502f622bc1ac8b1f0a460be48548bcf07221aa49ed86d308a2204440787c50fda201c85c82f121650d660bd808905121a7445782850d2e2c7c5e793db06b242a417988970722112c1cdc6a90da64edc408880f0fda201c85c82f18c2a183c17842898512445404493f7050a05ec1cd84cf07210e6e85488830723228c5b84289a7ee0044142817b01122f3c1ad90a90a561aa4144889686b7135444b43599cc20cde2678d1e850b02240bd8337025505ee142835902f62292142c28506b30cdc0bd8390850b4dec0bdc49b0d3a05ec291828505f31314942428589361c040bd828505f2227417d81910736518451b836506a22df45cf889311222ca429586d3101e205c85c87db122e44bc2b2856306b20d6c06c841922a10e6e24d817b113a1a5c88a8b1e85f30a14380833728290a16380833714be30d20bdc701050a05ec26a886082f7126c17d82850e020044a30819116422c9c1a88b7d173e224c4488b651652113429582f90da6163c2c88811101e1ecc3e290b9230a11bc98b912f0736044c0bd4b2789361c0414280110d3a4a4c29381890a3a145417d94610da62c8e40b87db0aca07741a28fd9036505ee0e2817a96431c041428a5f81124fca380c5ff0e01227634e81238312147428a812311391c063809115050928261db85d88e030a14291858d09360bec179869d066e1c044578a5f165a2ddc5c086bb08a21fd43e38a09293d297e19b849b05e60bec2c682850e021a74457835114bd2c7ea4c94970ded297e2918bb918061aec60884510fea1f1c8c38a0982f2048c8bf48af83125264a09489d8a46411224dc8af113a126c19b9480916f1b2c34f88b18b423762457c89d09362296300835114ad227644e849b26f5227624d83371839226e1a58351149d13de40887c5274a13da441c6ad068605e49304289868605e414448218d52208224dc5ff050a445444184f1066e1c0424d94e9259a4da44ae817928e61b3444d852b113a22943e594c8914b20ac1a88b9d28222e6244ec52b186a300c6179049230d126e4418337068605e444e8179118a13c4228849a913b30d4601858d230e1f241a087f104da22bc30e489ba80630f2441c33727ee178e4418b80881b133c206428f94f20d4452f4285851e0cdc1c8833714120044380828517462c545ce858d113a1a7434b869b05f62cb42f18b81089a1ce43e3935707da2d5a2f1c337173a226c5d181890a3a4a4c28a852707d22c345cc90fd068a0b044ae93f10bc5227619b8b9d17464fdc5c0844d068605e498b87c70f921fc49688b990e7251dc596473985ea1ad43fa42859412004444e82fb05e61a7419b873906a20cdc61a8bb90b1a1ad41428c11089a14ac3fa87c7115e13d2142c337186a16340c4851d0a2a0fa41428be0913b282419b801127ee3d441a88337011230441a0826d115e4aa239cc35118791c0619b88a50e711846295931722f6447a1f5c635176a450c30c40118112004488d861100220224a4c81790312227438084d511622dec59286af24c222dc1f58b708e0353a438048b189aa22c436386f70a4e22dc3578351176122de26a8289215122c64588c65081a3172458c6af21524984451c35117f522760448011112f2d841a88bea8e0300440449113011200441a68700910f0d2c5d8470186a22f12308c011051f0cdc044812b972a0d44613401180221b1ca6e828f112e04ac30894990dee48c404081790302149c380888717122c2c5bc8b230b1a113435782f52205221e2fc8f7b27160d4445b4611a57a0a3e00894dd0d8e04ac44b84d50c222274a4c86f70e0248c404081790302149c44392ef0f8e204c2f386d30d5e17e41474887910e4e2c2fc8b7e913b228c1a584d50e022272451c5e7161e17e43c58b12913b2cfc59b8b190b1a113417c4611912e22741a68610913b04ac44b801129ba) (ReplayFast.packedGroup 6 0x20427bbc96f1e5709e4a234f238baa334244ec51d11393ae606590e2929314644a4453180be14c2757c2b7215d1c0e02f87029d4f06fc91e4e6d837a3e0a724c7650e3601bc0028244922301e44884d2b8c8e0fea694c0492249347617082db0189344e1ba82e12931196636286590de933e602a83a298ff15142c14c6984ea0d12633c6f5058205ec1a2810b031d31962748e6c98bb1bd437b8c1386e60dc45f3c2bd25e927961a989e49777080c1ba4b9da32619ca5c8c29106892de6295911e96eb030c32f493f926a24fa5b5cd1b1b052cfe34a8697021d027606e809c957f166c1ce85b291b7059c0db478598ca16e22e9c69b0d260cb227bc5d30d3d0fc6226847083e71b342ef40c18d9a116475340598b3a08b42da4023a8da4a5402c859726961e14805822f07460df494d822d1fc603043518521004600a49fa833d07e20a745ad867b04ea07cc074824f0bbe1a5c365834309de06940bb43f185ca0a4440085df0bba1a5c55f834280b301647f1926087030d2c5f9405980b24a5208ec59d0b69016602c85210a3a1e1414080c10322297c1c083fd023a13bc2a794c11e5641fc8379087008210140488379083a344c38f86d30f3a20441f983f10f8a13cc7ea81a31fe207048b68b3f1a5104763c2838109ee08bc11685b30a42147434d859b023a531446d4a8180620614a5344f7870216e208ec69b0d32061408e8f7a87031e1452f80590a420e042cd837d09ee13bca6090770b6a44bc86883d31d7113de1c7878514be01647f185210a3a0a0406084f7225e43449858b6722362f9c63f86d3101e42e440887b303222daca6d8a81230a2e441ab86e718ce50446344b6ba9b646145b544f798ba0e061c780591fc6148428e8785050203040c883a3045e012c14f930d173a2de45ba838109de2d9c63f84f70da52e767f1852117761e1406083a3045e0a7c986804b14be14741c780591fc614841408191224e204440787b321720e042778b6729b646145b58a810c623faa5c8cf2320423abc131895a96d74dfc6608f7728212d9e17d8b9c87033ae48088b9104b640aa02cc381254a016259fcb670a5614b41c98cf880b31e1452f8fe3067a0e0429080c100b208bc1168b3f09de44bc17d94c5068643440d281a31a392cfe3c2822d045e3f8c19e82fb298a1a8c94d813f0d9e0bec290851d0d3e34ac46d8163030a043a02cc01300b123363678b6a80b30beca62829f0b6e09dc98686990d2601640188185023a470202cc2fb024201640a9833289ef20443d98c12870313dc7f1833d0a4214743c280c10d46297c1c083a3119a08bc14f930d252e2cfa1c0c33d05f6148428e801b06fa0e0c367854f068606940d18381226e01cc1728e48919b1e1427b838f1fc60cf4290851d01820e8c117804b053e4c3494b83bf2982153c277912710221ecc466834b25432fa48c28c06919b449c40b87db06963014466856289ef3f8c2908b7d16ea449c40790b91fc614845be851d16ea0e3c19e87850d460bec52f84f725420e0c3678861194a2d9ca088ca6a5431e147f1851d067a03041d1822f053e4c3494b886129b54a5e17d891c89ef20443d9846d1942327c29584f6a50b4a849c749498a7a252293dc07302dd4986930834b2999498667085f71541497e1ce8457090d4946323862aa13f1b2c9c3508ba13e422a822c0852089428605980bd05d1427e84f86e7214147462ee88a523ad45fe30585f315e145ce45294c6a2a347442894b8197024d1a8a7c2b9057a18aa3c2c7852529450e1a594baa26302dc220512f96b630c433a4d4d8b3216d48248d4ca237135ca6d4a81a24e536c408880f0f6642e48c293cf0c162a02889c0c3229d1e1628e8521002249e43c2910323193dde3058f76a20716648244fe38d4624e47f150f5808243d27f1c6a30dc607d47f142138d36084c93d50fd805649427f1d25d0022166428e8fe321e71e148c6904980ae16ca822c37f00613fae339844101de19d27f1c0c112e649e40084fd9956608fc6984f8381ea04ba3c2c5990c5e1e141fc497385c60a82081c38b07f103064b9810314be025c04a86a312724d2c03f85b30b721a6c2cd859d052a0a5c1a381850181347668e816f00ce00c2081c6a3127200442cc85b7009e08c408190ea9d0307640b74ced816e155a485c90b1d0103060188441018233b246dc8db00613dee09c810e9a5b117c0874829850a20a46964183830614424b9c6a3244625ca436c69710da52724b9c6a312723dec008897300a235321c0c381067a0bec5c08383064605ba7bdc05107461a8c49c80950b3616d414b8b5b888219ea0f3c18103ce2d6a7bbca970a562a527a8c6cd1d4f346c34f4c138696304a750c1bd0ef5304e5fa918518252d965b28e911d424012724cc310ced30ee61d90829bb30f2c7244d838d9e4e1a6a6c5990c5e46342da4d1b85fa346a69ccb8b09a62da2695c6cf027e437c25f4d1d826e05ba618c0b90cc52d966188b649a370bfc0184ced8cc619e2668c2c304a109c615a82708e271aa43894cc599a2307a2b4c42f0ad12d9e68d8b6698cb0e8c62ec59b0b6930ee84286e720c92cfe1a58b3e9863099412c8e9897ef1b3c22f82ff0d3d2f9e5f38afd0bee368a5f3cb750696182c53c4be394ee2f3e1a58aa096f32de426b8d3897772df41a594c2975b)) (q (ReplayFast.packedGroup 6 0x19c440590df21ba04f42ed8b4d061653b46ee8def28c237dc9248e04a9db1a2c348816b065953961eb94e4a9d30144a3154e58d461a941d083e507c236f471a816b1c49454635f90058c8e4ba2748d00504c609747485005a00a09a474c500389da1b5a7edced3169a3ef278cc1ef0b0915ee2bd90d49c9b07bc2c04e4b9e3239341308e4a9e33098c1358f189cfb3f6c73e467f88da42e433f86e89ecb038c2204e8f8bd22ba272ec55322a2031272dce5d1eca098472d4e8da9ca400c74694e520063a3aa73ca630f562a62a72c26704d2097474b4e8d84c23a32a71d14f0c9619d2a70d1310aa95376a0a8554a9ab49f48c254d1a99e19ea8d1c0fb2345533e07394cd809601ca852c3d72149532627684e50a9d530e43983a0a97713fc86454b7803200bc1d3543f88a650faa5ac0bd016601fc04182ef0539483690687d8a65701fc041829ea23b0fb488e84f4a2a302ec042808122a13d96131826b1ec9482612785da9f731a5c34d85d89ea7482431646db87a61b6a7a3d32b1e8d3c367868fb9032e3d4aa58d2290cf5400e131826b04d2400a787c1971e1d3d2634d85b49c8f391c7a44e938d2e3a4aa52cee50b5a3bc2a50c8d902d6237aa4fc08324170204905549b810a020c3175497832a078aa48c02d04f20c0c8ff8347031a0fe2a47c083010a47fa922c39f2489523613c884729170a7ca40c0e1013547262a391c896c30d2c1a88ca305c62d828d0c6e12341228e4518c210bda3092a3ec39717b151ee07a81cb025d04c607a8130a8b328ec11389a0a87b29b460a8225161547d602b91f5074d2e16a2c943d170951de14b8232a8eb0dd419e54718d46012411b821104660b24868829ca5d73474975546b84120a9c12254658e4224b25a3c4b5168d50ee21e943aa8c71a8c352919aa8c31a2c34781d303a212f2a26c68b0d1e04f425e81d302dd1c2e17a83570e15349e34894c49a3f347c235944c9a3f1a8443a8d1f1a4e135c5654d278d461a8426b86031ab9347e35086a51a3e349a43ad44d09ae21d2a2ec115132d21d6a2e86a30d422b9c43a88798bd22bba43ac6a1098a513453b8115133e21d443c81110d46134c7358adf15f207dca30545d8c0651728dac6e12369518637086a1036e0b240bb816f027e04f419e946121f219eaa30c0e321f203143278674a8bb513408886a30d421a9426b84d307ce309c6bf8115147207dc91d82c9074236f2a26c6a30d421a94a2686030c1634faa26c6a30d421a94a21cab50bfe2aea68fc6a30d4a347c3008ab0a87707fc2c3542f8b3e18aaa16c649221150965818ed30ce9508e0e981cf2929304e8fd8c132211506604a82a0a4471a9491145078946475a1c5c38b0a0e0ffa8f6c01923d92dae5b58030a82f1b1c2a686f6a82b075c1a154138d8a194c2ed541188b6040a9bfd37b04ca4dfaa04d2d126c60dbca03c1fd2515501622986cf027e12faa01c52b122d12262748488a28f03d40de9146a7ff1464290818e813b011404e529d88a64a729fcd3310a3e136c240c05509014fde87790ff889643fa928c451264d14362868346a07f09e41a283410d36042c470862e9f7b167c9284f05a07e3ef478253cd8a46121a851c647247d40fe0cd8f049e03066c0c98f00a06f41842e29020848f0acc1234b898d2a2e22804c287080a16f27dfcfbf04ce097480b4fbfa01209848024f138a5642e43e1942f0dd137e66fc90370b8240fa6fcc5c50b86428a6e7cf131bf2066c6e74f13832e064c6e84f079e0e065c0c98f129e0f3c1c0cd8fbe9e933d247794f119e223b9a7aad0dd1e9f006c0394f499eba06547a74f119e9206547aa4f059e22064c7824fbd832e3ef29d9cb2527662b9c57c85e515dd4f2e5738a77045229726c7c223044a309a592cd8f27962b942f68ae095ff2bfc5d8822316492bfe113822515fd4f2e2f385f915d9363e2fa86010c0e363a9e3c04928cd4ece9d98d970be236429d9c5eb0bfa367a9d2c6031b2d4dee01c937a9c93097c724539d84aa09441909134a717147c913538789e2063a9bfd19d05a54dee132806ea6af02dc2215353a662147c27481770b0205bc241833503b246ae084814496a3005c5a8423980ae00c41ce823896b301ec03c8f0296a300b41d243319dde3b7c77383311dd1187e024861e93c327844cb823f145d2d3610b82bf049d2d2607382bb05dd2d1e1c283be963703bc039400f8016003c11d4645884a1912581c2c304a929465ab860b14a116f62de8a508473015c11c45bd8b7a182c5ab45bd960616f419d94248d8351bc12582308b7b1b7c2de84eb168d16f636f85bd09da2d322dec6d90d822d242258b030d862c6c17a86bf16a21b7c26286a711be2d6429691ab0f8216f49e353478b420edc2ef5311a6221bb299dc69d0d2e12f23e6c53902fa1d243e652e98b3e176a968c1ed06dd4aa602b904496ab131c3fc8b5521dd3dee2658f7aa52f019ca5381050061447e18384708e171ad4385911ea4c309ec13a8010a47b0e1487292e30b3e0efa8f3c083057e03128e0c1cb23cd203649692471019464e074911b8ae21102871c5990c5542be3248674a10f19243154e018a36380283fc59f12dd41de0c493eea0df1a5c9fb5011a0ee1714815435f8f220d7a7f8c44b09313fae17d92749fc719249554fd585c619d27bdd12712da) (ReplayFast.packedGroup 6 0x104c1bc83f2849316ec1248ef7057e3ba403d82bb1dd60b0c77e805f05464c1439387d10ea253cc3348642a9e7030c37286e71df615542ac85751dc60da40f24249857e3ba403d82bb1dd60b0c77e805f0546030c06d84190cd61cc439487950e92190432186130dca1b9c77a8efb0aae13c42858ee125c205fa006c1c900be0c3c8f991630eee1d8c0068248a3e7001c00491f2a9e30a8c15d8ee71dde083418794ed849245343fe54e99dfa108c20f8ef31dea50bc9f84271883e09c289fc1bf1ddd38f603d85d51de6018c06380b7017202cca318e4501d203949048ef71dc63bac20a866d054a0a0c133913f1c7a0f2477c54638baa4c72a30c0c701ce39140758ee328c23b9c05c94e91de6518c12854e981ce391407794e5879a3bdaa31c02f21bd51860de825b289b3edc7774dd7854a375a9f1d0bb263b0f4c77952dd861e3bba923d1bd1dc948d60068244a413019407380c4a38706fc1548726a1a701ec15791629e97434c7a591ad829e3bb2869c1571dd93d2e09f8ef91b96376c722817706460c741e88ef31e0b488486e4e8f87064b72721c0691b964dec0378ee50066083c01d803107063bc271ec1bd02aa3b7a719c20f1dca12a4717c01900e515867748ee51dd60a641418e2e8953372c017821b043212a410b822101ca03a40738eeb05321582717c26714b1158610b8ee905063be477b8ee30ac200bc6e590dd1b9a16141338a56895312a486e4e2d878644dc7784e27879a0f2472281671df1385e18f8eec9c1348d40394e079f023b926fec279071606626fbd1591dc1178603d85e09beb05947764df39df237c60b58eec9bc3142c872406b83a601aca518de1249a031477b80e51bc70f947224de18baa3b9c13082a70b760b043278eef1dd201ec106823b21a63bdc2098ef51dda475c25a81651c8a377e8d68ede9bbb09947724ddb82a63bb26ebc28304dd37467828f4a895312a4250869e9b9b12b4259913498f342dc63c4dc99c2238342038dd28287050c36784bc830714740c14b1ba1ba006c58d4dc18d46470a43acf230baa00bc1df480d80e6006c86f4803808e01ca39fca990e370d2c537432f80aa049a14bc017005a0e9a020c2e529ca010414b832f1c6638ec1e994cd1b850cbe17194e500820a5c38d868d0d161a4433885d90eb638bc1e783d31c6a36f40b582c902aa1cfc197475b8d461a941d0473fa61a4c2c14f471b8d420cf47138e251c520f4c89b8dba852f0104346868b0d420b74171871b0ce20a5c19e8e2528c6431c00c92088e370104a7286a30d4a0e847194297a94621d402086a30d1a1a8416e867110161c6c149829729d237343158e1b1c1a36f471c91d704d238c43098ae30bfe2bd238dc2dd2946202c338887500821a3434582e505021c6c6de9463218e480409f805700aa176c14f880d28991c6e16e94a31016010438d920123ae43746eb8e310e7e200a38dc3e703720c2c02094e505ca0b74140848b02861d6c38d81328e7f0a441f382dd2946202c33880410d1a1a2c17282810e7e38e472190c72402176c0a1880c8e7f1a2c37a80c900ee0174a51880b03720c2c35186a5083e1cfc05887310f221e541d084411c6a3834715857104d238dc75786e71d1d1cfe15b82b51c5638b470b920109562032020c3df0d420b8c1e28041067a389c43a8dba80830f6c1e294e50d1a1a2c34880411c7636fc71e867102d651c416481550bb20cbc986829e80830c2c1ed94a329ca1a8c35086a505ba0a0443a8dc31b8a19c440581b91b9236ac09d804123ae0ef427790dd1b821e2c2b881ef005e00b400d8405046e079c39f81271b5937266e486a30d1a1a8414982971b6e18ac6d985ad27e237043098ae30c1636526e6d4e50372122ca7482c9052e0a4c17282dd0502386c7068dbd1c6601ec134867107ce38e471a82b10956128c3ad8e370e363e0c2128deb103e05746ff4803805e006c98e475b8d1a1a2c6fb8df51be619c4863946329d2176c00c8055049e37346f1471ba1c21c6c1f394e50d421a9417182811ba2200c14b94e91c1a37cc71a803904d21d6c03784ef01a207bc6ff475b85020f9ca7286a105c604a43ad8dd10616200c19e94e91c491d6e3a187d10f261cf43ad94e505c60a041f38dd110060a4c14b94e91c3638347198e350072082c1348671094608ac71c8e370bd23abc7154dd1a1c21c6c39e87210d42032401a808b00de06445b0c60b27b9200e346868b05ca0a046eb8ddb1bba431ca3186710bb6015c406829e808306e42458875100604cc02093e290070f7c6d74041808221d4a7286a30d4a0b94140873d0e42200c1c9839516c22faa401c08f1006032c6e18db103de1102406cb4d1b9a20346e84dd5a48e04ca6e8c6a10d4a480427790dd1bd615c4016801b03ce049a6e6c30b0d421a94406920109de375c6f981ef29d9203627184408e7f0c2c39f8dd31b5637846e68dd11bbe37541348425056e1b9c43d881e8e7f00f439f880d033636bc6f8826912b51cfe7048db11c0e37f402e80c9084a1cfa43ad4e50d1a1a2c17282dd050251c41648073008e0a7c00a801b009651847198dd71bd619c440590df21ba04f42ed88751be62d3471a830b02ce53b69248dfea8c30a0416e94e505ca0b24a38829f07b6518471f816b1c515186039801b002a011c164868d0d16))) (q (q (ReplayFast.packedGroup 6 0x1f44016802b0ee23bf483485bb0b9e4b8c77a86690c261902834c1051dbe072471680f3005a00ac1df848b0eee38ce18582528ee30b0c2ea87709a5b0414016802b1c6641a42ea82ff1a5a0efa719cefd084a107c77d8ef5247a4b8c34d90e88fa7041476f81c904da01ec02f8e2d005a1d2c3a0915b01621d3c77387d31c66431c8608ef121570f7c7224e33858653a23e9c1051dbe03cc016801f004a00ac00280c50ee2175477e84191dee1a047198ee321ba1f4c722477184ae0efc185848b0ff91d3e3a787930ee21d2c3b1820d061e42ac12182c723b54dfe77786691039479e27f86e2a2c33b9c8acc00504c2098c7758f4fa412391278cc01f004a0014776c0c701890416082810706853abe2e785d70d3d393e77b80e922dd38ce00f802501d20312716ce2d28c23bf2716c0250546007c716802d002e00ac6e5949d1c66094427bc5cd09ed38ce0168025003e005ca4e8e2f821a0d0a716cee705663bba15ac2b5092a171ca764e178832108c20f8ef71de63bd4042880a86c31b9477181bd061602cc775800500da03c477794fb06c137ce0e4871900be02fc8698ee90e2a001c39382b305523b9c77594f51c8a4c342ea83cd1de534ae0e4805f017e00040018039025a3b948ad930b079a3bcc2ea8efd08320adc8b14773800a0af4a5192088a730a9c06b81bd041209143b291450f9e34ac77d84170ee6157c2f0807d1dd23bd431291d721ca122c27885389a573ecc2b0c3d71de1097612e837d1de253cc12e80e91e9d097686f90dd09463be412e8ee707c2158477b4349800a0a8c15583488ac3528c032800501d244dc8de91e7235e13e4a52856086934824775425d9bea3b8c86e84b51dbe06f424590df0b7607447778247861e393c12341d184ba098477290d11dd505068a282cc800b050472280051dee02dc776816b1df253341ea8ef08283001407dc3e51ded035624590dc817f035406c8348800b00147228df3000a391489b83db1de1001607d8ee704c600140688ee303a23b7c777830f02821d0c8a281db0b76091a051c671088d001698e8d2b1dea01f407d8ee704c638b477d80a3037202fc05d8dcb000a3bf41f38ef91c2e0f7c0378ef1006648041be90c70d9612842e5949d0d3d385e03e80fb1dce1c648b58eee9a57472c8eb884922624fc4998859f2985028e07d8ee704c602dc0518e171dfa38b477d8421083a3bcc77a8385109234ac2214e2d81f63b9c0dc81d9289a3b7a70bc0a3015e03ec77381b9084a3bec0ec8ddf1ddd37de25583bc9be3035c06983499dc637d4722421b81a64dea0edc3df07a63bc48638ef2828307440e78df71dbd03ee07d81411c8a385c7174141828203ec0e88ee301a201740ec8efb1dde45840dc80b7018601bc38a871d0e321dac38281db049e2d34103820f1dd23b9429a90d321563bac212841705020bb477e86711ded076e70b80fa828303ec06180bf0176372c01c803b1dca3bc41078251049e1b3419281411d1d03ee10d8edf1c8a076c07d432187ce3be210dcdf1064103ee7718eef03a63bec0e78ee101860d24128824f1d5e16ec1858efd22b2109415b874301f61e4c3e880d304350d2677181cf0432085c1a443219dbe38bc1858df51dc645840dc8dcb02e20c6c1908eef1c5a38cc7578efd29ea0adc77580d70cd20da416c877922b63c1424581329c5b37d477c8edf1dc64584779849126fe3bec260855d1c5a3c64560537f9c5e4bf60eb93689c5f030c12780b71c5d45868b080b729ea3bac1339246a2c339140dc80b70186372c9f1826904d63bec7728eed1dd63e04981831f06360c2c1908edf03b63b8c0e7836d25fa3b8497082ef052245647de873d0e9245840bf8ef509e24ef2757cf231de64dfc75753e383b2074c76f81db1dc54dfe6f8916f87a63912757cf231de60f3c77c48758846109420f8ef31df6141c77a421b9d5e3baa005c00b1dd20ed42dd930c83b739140ed8efd10ea09a410d8ee490eb076c77e8e4510ea0c2ca318b0290eb076c77e8e4501a206e49bf8ee5007245bc0378ee10e2a075c39d8efb0266122c24a88751de54dfe0ed8efd1c8a086e10d931c871739147778369055203447c08ee526fe0a0c9f18ee883b739140688eef0372030ca3081db1dc2075c77d86e707163bac334826b06c2207418587791f021c649bd8ee48717391406881db1dc2075ca3080c3017e02ec6e5838b04d23b94776820f1f020f4c985832106363bcc2e7869f021a3a3c8e5c3df1de10e2e77d842507160c2c4008ee5103f207c72bcb4d00f63ba21c5ceef1df61b9c212863101a206e48af87930fa23abc2dd86f9261621ec40f8ee486c303441b4826b23960d8210dc0c30baa4c0a0edce45263a0774094817903b601e4a3086311c8a372c72b802f0436083c10b8dcd1dca0efc13485d7103e44d420f838b1de9395ea3080c31c8a03ec20f8ef51cae0e1406180bf294639146e58f8107be3bc402b90c7208a346c2e78d8321b903ee07d80790372030c3955461856e3bba72bcee5007209a48b7823b8616093a002c05d056a170c11d8727000a395a1c5c62b071538f61588efd054a3bac71e9460a9f70aa477594f981de46baa7bcb4d1dd153d6073846580e6119477654f387ae3bda232c04b1de205ac1ed8ef8821301a4192869f0706042422c846486f3) (ReplayFast.packedGroup 6 0x4934a728e44801b09bc11d8ee700d63bcc0828edf1c5a04d4138800d1df904d6137823b1dce01ac77981051dbe03cc05080bf1be23bdc77582c7057a0ae409a8efd1dd21d0c2e3814084e309bc11d8ee7020a3b7c71680f305823bbc77481c9061e46da006c5c7001a3bba137c23b1dce002c77d806b1de6041476f80050916124477c826f017e37c478c8ef71dd615c416382bd0572154477e8ee90b8e0b347e0827084df041476f826f03923bba137ceef020a3b7c245823b1dce38b4079830f04de3bf4156870284df09bc0828edf1c5a03cc381806b1de608ec77385c70c62002c77d817f1dc200b400f8025000a01ec03e840b1dd23bd428583ff018a33b431393c284df08ec773800b1df605fc770806b1de600b4002826f00f601f47748ef50582142c1ff8efd0aae189c2e393c3081509be082826f1dbd08ee11d8ee31bea3914035931c847708ec0058efb057e3ba41618efd00f638b415d8eeb1be2041476f805f1dde072439887a104e21c9c3a880f3000a0da43bd81c909161cb42a8427182fe3b840358ef309e2142c1fa8ef4847708ec035824987963bca11dc00b1df63c640bf8ee100d63bcc0828edf1c5a03cc00f80250056001477b924d1dc603140de80e91c8a08ec24584911df215c42a8850b1dea01f4395423b80163bec0bf8ee100d63bcc0828edf1c5a03cc3bd807d078e3bd4778850b2191002e777806b1de603cc0828edf049247043a2879b22b608ec77381cb092a017c71682710eee434c00542719be23bac15d8f18849308ec77382711dd637c418581051dbe072c035852702fe3b84086802b04a6093c74a82488477041476f92dd04763bac0358ef3056a3bf42e38273020a3b7c0e584951c5a03cc78c91f30eed09ce0358ef3020a3b7c07982b91dd23bbc187827323810ad611d8eeb020a3b7c0e5806b1de6125471680f3057a3c643bd82ad82fe3b8401682ac847708ec7228df51dc601ac77981051dbe03cc777830f2382474c921423b9be2041476f81cb00d63bcc24a817f1dc238b4016825f001e171c77e823b055b01ec03e8ee91dea18940c683fe8477041476f8e2d039601ac779849501e61dea007c797001e0ed20bfceef055a3bac11d8ee7020a3b7c187817e855b0ab477e823b1dce041476f81c300f201ac7798e2d01e6007c0128005057a3c6406280ef1dee105496e870282ff05fc6f8823b1dce0d740358ef3020a3b7c00f8025000a10540628ef701d21a0472288051dc505fe6f882ad1dfa08ec773810502f22cfc76f81c300d63bcc71680f3005a00141608eef1dd20c3c3a7835d02fe108420d841509e23bec77a8ef707fe195c2ab855308be45c2156c23b1dce041476f82ad1dd637c41b142ad87de01ac779823b1dce171c0828edf038603cc00282b91dd23bbc10694f1061e0ad4245849110360ab477d8ef90ec202fc3a48ef70ae605fa1f7c01f004a001477681051dbe08ec7738363a5ba0ab603583631de508ee015823b07de37c41568eea87df05e411d83ef005638cc1ae43ef80d63bcc0828edf003e009401580050846108420a8efd1df63bdc161924b22ca095c06282ff01d2043c722846308be0d84676436388460d760828edf00f2070c137c0f31c5a1c0a11dceef02f201ac7798105003e0094002826f058608ec20a8e4f018908ee082806b02f209bc1618f190b9a3b7c0e180791de6017c71680f3005a005c00f8025005600146e5872f01621e4c870823b23821ff477d848b06c61b942ab84631ea2093a137cb3f1f72176434c810e80d701ac77381051dbe4b74137406b84de0c2c015917d169a3bac7748df100d63bba198c0e904ba3bdc20b8efa859746bc77342c7820a3b7c012800501de3bbc8d7830f1dcd09be00b82c71dee09bc8628e4484df09bc775802d21ba117c24590df020a3b7c079832109463bec0e5813521c237c42dd81051dbe38b46e58e491dce3abc2ea810b1dfa3b842128910858f00b486e82c71df6128c77c825d07c63912163c0bf005a437c2dd90dd08be122c0828edf1c5a03cc6e581cb082e1ddc03c91f31dc23b9c0858eae84df041476f80f304de0af415d82b91dfa3b9c7778ee90b860b348a28743245909ce8a682cc84df0094002880b2412378c77b406b80f6041476f8e2d01e600ac00281c900d63bac1378ee7057609c43818e171dfa17541284271857608ee015823a84df041476f830f041a01ac77581c900f6017c71680f3005a0094138876f0f1e458c13983630c7a3bf415e87731c8a061e8ac876680d7041476f81c900f6017c71680f3005a01ac770826f1dea0b1c773830f04e21e3c8b1835d06c6490c209841d06ca1b947718ef71df6416c0c390c2858f372c0358ee102160434757802d21bd09be0358ee1021a042c0168dcb04de3b9c75790de84df01ac77081051dbe072403d805f1c5a03cc016820d061e09c43b7878f22c609cc137835d06c618341638de122823bec3b2853721c20b2a138d15b0ec604d48ee82cc80d7041476f81c904da03cc3e9817f09e21dc4773806b1dea43943068261066101ae07981051dbe07243e9817f1c5a01ec27887711dce0c3c2988efb041a017c016806b077e122c3bb87fd07de45e2035c5bb04e20b3477e876500d61e449218ee28ee301ec71681051dbe072402f826d02f234b405890e1260a)) (q (ReplayFast.packedGroup 6 0x41477580ad001604d477990bb26fe3bf205ac1051dd6002c05f8e45016a3772056c00b015a05fc76f8021018e02e405980bf1c8a0c2c0a081871dcd050618581351de602b40bf8edf0042031c05f8e4503923b940348ef70d0203bc7718eeb04ca457c0a08705042e08247918efc841300840348ef701de3bac340937f1dc5072601080b9026a3bcc107817f017e09442ea8efd083221d4340816e826b05fc76f8021017e105421184211dee1a04006cefd001a3bea05ac20f004202e405f8e4504a202d41358eea816b008405c800501de385c77b8efd082a175477940398416375a005c17f1dbe008406380bf1c8a3bbc0e4800b026a3b9a005c17f1dbe02fc722802100723bac0758ee300162004772881f017e391440082691dc900e600580bf1c8a00e4132825f04123b941078ee68073008406380bf1c8a05fc76f8eef039200e47db8ee68073002c05f8e45016a00e4772820f004204b605c824e816b05fc76f8eef039202fc722805d0042031c05a874c807702fc722803b025902d60058eef02fe3b7c01080b900f600040048ee9016a3b941088209025a1c543af823b1f023b9a11dc30f0485082601080b9017e391412f824f1dcd04b601080c7017e01bc72240b5801605fc76f8eef017e391413280b51dce0c3c42e40b59cae002e0bf8edf1dde072401080c7016a02fc722800b0616076c773820900f601f40038ee91dea085c11d8ef125523b940348ef701de3bac096914926f508ee05f90aa84130c2c0348021018e02fc722805d1dee1a040778ee31d4e3baa0edc17f1dbe3bbc0e48021018e02fc722813584c63eda082c021017e04d47224025899e135464e4021804a008477382a7017e391412f8df102fe0414777417f82fe3bcc05f8e45001600147a5814509560c820bfc0bf22dd01a605f8de28043008415f8ee905863bf40128df1017e3914135866900d23b943b6860d0c263bd430d91ca80d3083c05f8e45004202f4034800b07be3bc402b803106fa4c72010c069000a0082035c2a5047500960128eea80cf0ae49ba4025817e3914a51817f004a528c00285c30b8a3bf477982bd2221009601280bf1c8a01a4773826300ce01ac77782b302090096a5180bf1c8a00140128263059500961048efd294602fc00281db048e3b9c2ee91b3018a3ba4012807b1cca3bbc3b180bf1c8a0f7c1f38ef11df23ecc43a916b1df5091ea518005235d05fe0bf8ee6841b44d412841db817e076c7224209a946082205fc465017e3bcc07483cb1ded082600290da817f02fc10680e91dee092486f40bf817e3bf43b98eeb041a03a477b94a300ca002c2dd85d51dce0a9c13082470ef21d8c122820704123b94024803104930df42b04247848e3ba405f8efd0ee63bac2ea8ee704c20a9c2dd820d01d23bdc3368df11bea3b8c6ed82d51dbe0a041248ee50a720f8477c424980924632123c0bf1dfa1dcc77585d51dce098415385bb041a37c46fa8ee31bb63b7c0de83310bc1083605f8efd0ee63baca518df51dc6019400280c505460b0c1608ee71dd23bbc130820d048e16ec12287630ef214d492342479bea3b8c05f8efd1dde06fc1608ee900f61dcc77582c31dce098403082a31be2074477b866d103a1de43ba87630e4e45042098417061e3bd477d8b471dbd02fe05f85bb0b8617047738ef3048e3b9498180b91019091e05f85c11de6170c77385bb048e02e42548250848f02fc2dd85c1101a3bca11dc28305a90746074880c817f02fc77981d11dee44dc1e28ef083a3092405fd4a300ca002c05f81d11dd609841338ee71dca0124107803106fa0e2430f41d1817e528c00280e7235e074477340bfa946001405f8ee704763bac07391ae847708ec33494a3069237d47718eef084a1b9c40e86430fba1dd205fd4a3069237d4771825d1df6070477780bf1dd637c43348247103902fe12e8efb1dde1b9c6fa8ee303821094a51834900ca001407391b31dd239942f087650ed202fc3e787951dee190c32286650c26111c77a85590a76475a123c0612946019400587790eea1d8c929824526ce3bd41038ee5070a0124018423b84ba3bea0bfc005026a46ba0a0ceeb1dde482c89f830b1be2002c17d92430f1e1e4c38c915f1c860c9c76f413581de03ea082cedf0392377a050c5990b6d01aea518df11dd602fc77b800500da0094405931c804b391498e8e4501a23b8c8d68edf1be23bac15d8ee71dde098c15e8efd0b860284123848b07be48047784021a9460312006c01329460014006800f857a4592006cee31c8a3bac0078005018a0034773806b06c2008492b94630cc100861858ee31c8a003c05680050aaa154c012848b09e24b847708021026501ae722800f071500960028dcb0aaa255477a841b1de617546e68250803f1404371400f85863b9c006c8051ddd002e016806b1de605fc770800b0842106c77d8ef50a160fe2005c17f1dc2041476f8e2d01e6007c012800500163bec137800d001e3bf415680c5026a3bdc34091c71dc6231c7754135828204d4771414180d6389c7794135801a003c77e82ad1e3209bc0828edf1c5a03cc750400f80163bec006817f1dc201ac779801f004a00140078eeb238e3bdc1e68f4e801f01ac779823b1dce171c0058efb001a3c6413781051dbe38b400f802504c2003c0de8ee31bea) (q (ReplayFast.packedGroup 6 0x4b609680728e5f067c3978bd88753012c1d4479788b612f23cacda31b5217946cd43218dea2f9c37b430586420c123c8c0d101923c523c7c27921c51dde246848f1f4d1dce34b869b0bb51dc607291bc8edf17cc3058a708edb4d8c668891c8ed7158415047698a86050a3b3cabd09ae2bf2093c02d0036049a3b2c60b0bfe2a623b0d0df1fc11d7e74481531f291d3e3a7814902be39c23a7cf4102a6399a3a2d0ed065d1cc606491f68567114c4bb408f8196023a157c2b3055e4052397c3a1182a2c9c5f5472d8c924722395c6af0d52318a393c58f0d76322238cc34b03d51c56294842f0075047e08f8125006113860dd84e08e0713243e045c98d661722340c6a5287d19a610093528c97030c5ea437988020de21fac68d07e9028e07780a281f71b2c07d464581ce3822321c56d1ec918f62cf94128c4f137ca0246178d964d1a309c33525a1178628d92688b8f01dc5ac457388a64fe22b0c0e3249d14ee0328d28893717ec24d45398bfe4f8229bce591f0514d642491d709423abc8b945318a165222273c053224913860659496864f0c941939220895301441bf83a488cb2524220441b839a1b9c9974419915641d21fac6930d364c6a1f7c37d074907ae0f583f518690cc614182a083d70cc441a81eb183224a45ee9223181a2fbc5c185270a5647ec61b438b8a5a4df21c4c52322310cc6198838b18690cc61f78bff083230dc0f58c190a5a0cc41c48c3288330e2c61a88bf11820cec60943ff8d3a1a5437b850906850ed69068562871752ac198c1eb066249741f78bff183222fc460838b0a4e14b461b94950df2073ca03438b83d60cc4055925d03ba0fbc5ff838b183215943ec881312e20ed21f7c3ef07eb182c53943efa0b230d21dac33b18690e6e35f93a326de402c1618f80871707ac2668c18871307ac60c843706760e244159101267a30aa1c4c1eb1832133489e436385f60d04986891c83d729cc0f5860918650d760fb852107350d2626b90b083d707ac1a4835d11b230d21aec36306930d240f59355185613b42f98c3483d70e2c61a835d03d50d8e1b18349071216021c5c4ed28fe0d2487b8834871307dc0f5c1eb10690d8e1a4851f0a322fbc5ee8c0d09ae0e4c8c287b9102e17cc6159355224e30da0f5c38906c6147c2908bef09ae07aa1b1c363069213147c5436386c60e240f5c9cf06aa07ac588436386c60e261a4935528350d8e368835d80464fca0f5c1eb05c6010449c883483d707ac45f88c10cf619d421e85f3018a193c61541eb86ba2fbc28f834903d60d86274858083d707ac0f8883486bb0d741c98bdc86bb07bc1ae8bff186e1aa41a486d310221ecc8c28c0d0a3245da1aecf7b186d0d261a48c3517ba0d8c5f7839306ba15142a1836086bb2f741b18bef07260d2461a835d181a14fc29e8361986e3dec5ff435d918222fc1c491b117ba0d8c5f7839306c20d2461a8527230a1ec485c835d186e4ff448b435d86ba230445f8389236210f4945867487132f741b18bef07260d841a48c350a4e2c441c4854117fe1ab49fb83b30f1630aa1c4cc350bfe0d546118023139d0d8e35290cb06b90d861ae856d069230d426b922717dd0d763398349186a149c318836106ba13141b18349071630d21b0c631069230d428f852117de0d845ff84cb07120e2e326941a871330d429383638e2630da1b0c8bf1182150c33d90f910690d762c3820103ee20d21a4c4e10a4e2ffc1a4857109ce2fbc1ae878b0ce630dc31883610f624b7c8788c23071e4d2a1b0c6b3258d0d765ff834909ce2fbc22584c50a4e30ac89587bd0f662cbc5ee43498692236461b4349a3b21b945ce856d23d50cc658883550022273a190c3211b3e18ec6d243218c6a18e46ce43059b4636a43198da6859b1b2c25f42cb8afa4352163d0fd1cf10afe34b8b4d068102261f680890c2d0ad62a386f6855b1ecc1828806854b04dc19942838466464411b4273a2160cf2138c02f28dd09be0de81e284930924554825d87264c1a124c397260d091e31a8bd284871b1437b41b580a6013c0da423ba37e0d02026c04d1435082e32492308413432431741db84f20a7a0e4d3ff0dc5061e881927882ff192437a414182760bec19641358c8e41fa082c64b018903ee2d08a0881e30c6c1258d831d1d02fe28f8586816b2e845c5843316ad02be04292f2815b352c2968d6c81570b8c1b840699db63b743738ec480770fb49d59250807350ec062402189be49ba006d4dd2525002e13c862e800b1a6c349832a8007001418581db1dce05fc76f80030042002c4008ee51c7a53da002c0050017002c77540059dde00840778ef703b63b9c002817f1dbe02fc7228003015e02ac06382b71a563bf403787151be625d2002c021017202cc8b08003004202cc05f8e45000a3bbca7d80fa8017000c1548eee80070084005800300d21a02005c1051dd602fc722825f016a3b9a001c00b017e041401080f1001a3bd477181351de605fc76f8e4500723b9c00187150e761d7c8eb8849091616ec91a8808801b05fc76f80bf083e107400640039dc600e4773817f1dbe02fc722810500423bac00581351de6031c037803b00063bc486392010b76122c72490e1101100e605680210172381c05f8e45020a3bac01080c726f61c543b5814100723ba20a0c71d0e0a) (ReplayFast.packedGroup 6 0xa6c14f80e105dd327e19d8c1298c7528c1ba947918c607a48378bd50de9318ea51837528f207a45ea8a048a7f412c0c78303290d072629f81c8821300442ad401380260422045c01301151f0600987c08267004c09944638026118a2d6c0130b5922fe00988be914b004c45240c580260312273c01309cd0c860098320823f004c08f4c138026304a62ec01318b902be00980ae81e3004c07848b1802622c245bc013116d00e60098038820b004c0824c378026457261ac0131d1d30ce00992a8801f004c0074c2b80264baa611c0131ea1307e00992769833004c72e4c0d80264e22602c01323692ffe00994088473004c11c4bef8026532a5f3c0131a392f76009924a97ab004c9454a8180262a025a2c01316892f4e0099044970b004c68d4b6b802652725b0c013294d2d6600991b296af004c97a4b47802646c259fc01324ad2cc600991c6964f004c8b24abd802643e2018c0130061116600984588de709e455e43478c9225bc13c869b0d2648441a385310de52c4e2008b9a962310f40ff8584958313b446c4abda42216948434a738c9218a4349817e94670fb41cc844d11b213148c287b70f621fc43e188971fee13d2510c02b208525063628940943709e4a23800a942b41dc44e4a0983120d124e7c0132329272e26f88bc937f194c83f49b78a6218a24d1c6570de916962d283f883931bdc3459495031a062c0e449758aa21bda4a4c50127d124ee29286e291d3146c49d487989e20fe2404c6a321991e8681a85c5212512462488faa8f27147c2bf476789223ea23afc1f916611d3e13e83468e5f4a7c95743ab84420eaa2efd47325ad175e4db8353162516b6a518c5c88ef11dc2fb86031b2111de43c8ae688d71a6c34b869d0bbe4a8c7dc429987d242ca062c6a329064e22045c6a5020211dc27340718b3a083c2da40658116175403286450ce901960458071053203a4039801500ca093406285d702810a662eb85d50cf2191403280e7057601cc00a8141018909765c2943c8227044c7a34219944228542998a328267020491b412d97d60e4c5ec41139e1a066c0c98efe812330143d08c06811f023c79480db1e3d023e06680cf20a5022e060880909f201c486e853d09ca1b72038c16502d601c432291d928e901c610c80710d3a0d02038c339066a093410c812d00e200cc00a82c902d6054c0b2815f0bae1754060880909f201b494186f50b5a1cbc1508b490ce64374405848b256212b40dc88e928860ce40458a6f0bfe29da045c67306720c2c047808b022604c4099916d012104ce099876708d60a6479b86e71e5904ce1248f3282631564220409182660244391873722b604c43af91e31f2104ce12e844105323f5c7ff8ff50a421b9ca2c408b86720c2c001874f02661cf4390808b0122032c12e8f5a811f0ce41858115000637f43a781330e7a1d0c3908793129225d48d28f591ee6023c7ba497580060a647af808f1f0d25267c48f7f1ec2023e202808e8e9f1d3c7a28f431e7e1b9c3b348e98ce611042908b608e5f17544ae845f247d16b62ea84f905020ba433a853d8a7a17fc728860b15c914f673593a515f112ee6b8852b1afd117ea0891d685333cd47d68ffd24923df210cc21902d605942eb8eaf0dae0c6c322947484331a441a082c902ca057c37081b70d2204b400b816b02a617545a68335043225741a1923f11c212ec8eb421981820a840208b48825b05ac0a9816502be175c2ea806500e602cc05b80e921ba0864015845f025a12f468d810f1d5e46849b1818d0aa50866404816b02be01cc86e92b10916175407480e7016e02cc164815302ca173c2eb80c109f201940188219042e0a644a484bd11d218ac29e8eaf0dc206dc9f889751a3e1cbc71a85ad1c2523a614c85cf0baa13e49718eaf0dc223a40d789751b9e347c4a88e1292eb379c6f680031bd640246f24949842e0a6410c90dd0b9e175422d84ad0c5616140088d55068d20261be90df009603041be900b0749187e80583a681830194024820f1b8201cc09680b301724c0c06085cf0c3e0df468d88bf21b917361e290a481830194024820f1b8204b403980b301724c0c40485cd046e187c06086cd10630bec90f40c1873a0302084c325027e20c40844809841e0124096807301722024981491180ee01f478548c1949228a42998a1c8e571ab439548bf919a2daa248c491092a123c8474491a122124484a48ab8c662bda452c11f090921d62288c9e90631a7c231c46308c200c2413c4d51571187e02482370b2e187a16bc36905ad207e654834b17e1206e26584d5158120261078e63046d2016219866f0c6223644d184c50a4e3eba3c4ce79065e16da375c3390d864cfa189c55b04f2511c189855b04f225bc843865310110c4e2ad89bf04f249cc40d89bd06ae1ad440f896f0c621bac413878906820bcc4028135139a0c4c4c448058ab609e41a083010606207c0058831250220144e580a1255216ca41ac5050dc520264049280903f3cac2ad481b9fd6156a406c04f046d20264e685f1131120162fe89888143211c0ed80a101c2493a3fecd251b1235a42638d448fbb0ecc72347d38fa606ec0e18f8e8fa73e747c647d184f20a723e7d0d911491f060418fb48f7b33d41cb8d08888f02dc22347a1983e14cc5fc45e1833217823cdc2190681)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a40118335015620bc1638137023a375c19580571b050cae55f94a30b661a642ce88a4823b0cd4055811d2276084c19592050b650cae19a86930b3a0caa08ec3350b6a047434d869306550b1e19a86a3058e174c2d985b51f4a33d2163c33501560b1c2dc87850e8a012c0b942c7858e33d2417c069066a02ac6e786d109de20bc0a883729baf528c2dc85b5073e307a417c3350d46375c109832d0d2620bc2d94dd78ba616d26e7c3352242368e34d8da29b9b1a8ca518c1f186a16ca195c32b04a20b7c1b84dc18b3a0ccc668930b0ce9368e10985b49b2314a46c24d83a31a4b326a7cb87158933d60b9877102e11d862cd87608bc3008c2f04b8f85764e722f0c60b0be617844cd4b818c1617cc56c4b3f8da201a4011934b20162dbc411c0570b2e1b34a518b3f00ae165c36686a3294653ac1d1929b09de0df49b780c125b2208c009831b02e52dbe03485972696402c02b86a329462d5c55f80f1970a03c25abc0692696402c02b86a307464a6c9fa40f1827e1b3489080f106652cfe55f824ba8de092c22b4a798d9233d24b6c34b2841203632493628ee7528c300406980d214e2380ca9b069629c2300cb470cf517861a78a9a8283050457485f51b25168e30085f5171e30820a3c147065105062f3860115e101a66968069066a1b340a080ab0b462dba2ecc17102ea011c86240bf89d2080405f45cfa8ba2aca2d1d4a30c8e2af433a4573816e155227bc9a106a629e2241c6a508aa1a7a22bc6a508b2308a224c6470ce50cde4b68824864f0cdc69742b39562133c55941ff869629a20f9ca7906962a8a07dc56d0ce501a617d8d2d03fe1934075863103e603ec35280690d9a528c19385270a9e1c4c22a851b098a0acc34f43279a5a07fc32686470c6207cc07d806901d634b42f083271a9e1c4a159c5a3056507fe17d81fe883353340b742b38d32168408f848283ff34b40f980fb0d4a01a43668f050bba528c33a8673226253e20f9c0fb09d203ec0348d2d056611240f9864d01d507ce03480fb1a5a0acc0f9844903fe1b9417d86a509ee115497e855683e71b34a37841903e5112636685d921ba106622b837d12ed0ace28f86990b4212041d2897683ff147ca5185810afe07fc32781ef17b907fe28f8b110b021b34a5181ff049a07bc8d440fb80d234b407d864d05650c9e075860b0bfe4f6c56b42b39b4603ac89388110f66182c2ff8ab515522cbc56140fb8d9a01a415981ff0da203ec2778d2d0f16153c19385d91f721a643b2800d0f9d0c9e86e8d830aaa006c1939221016e074c039831b02e90ace696806901f64d5415980ea859b0a6c406829c85671b442778da3074215cc84541e79db2106207dcd2d0d9a01a40ff80fb0566437207dc1e71a5a1b342ec8fb90d1a0d0c07d86e283cf34b4366806903fe079c2d085d905670e1c6c193f483cf34b403486cd03fe093486e8fb90566079c19642b3a94619cc09d8b3e83cf1b34696806903fe09343b294a30566372c0b48583087a46a40f387ce85671d94a518b112352393429087ce83ff17743b985db0d1a3c1207dd1690ce501a603482b31a5a03ec318864d01d61c4c293929c81f701a4696929d09be2d5a034c0690a4e0acc69680fb0c62193438980ea81f734b407d878b01d503ee3b287cf027e370412680fb294607fc7dc8b85063601946e641ff80d21b34224813f1b8207fc696832d059a05a40b186e525fa4ddc2a944498d3212b42ec42cd859a173c6c1869e80d30bec696806926aa07fc15987650da236442ea8b810892373c38040eb8c1603aa6e7d12710221ecc30585ff049211b455a4d918d9a04fc19940699a5a1d9436694a301f601a409f8dc1049a36442ec84a100ca360c6118eaf063637343e74d839b0619ca6e6cb45024205b26c1d4a30cea53e44d4c04122251f3e1a7834b0c162622075c5ff15d101a63e78069064a4cea034c13f01f61f3c2608065056607fc69689a90d1e528c12590d9117e09349aa83a100d205bc86a867901d604cc1a14069824201a482a8d828f9f04fc3e741ff89c607fa380c34b1b0507fe69687010c9e04fc0ff84c10baa37320ffcd2d2946150c59f91a903fe161c290867b168e156a6e6c13f267624726e5c5770ce51c0627187009b231a642e784c280d3422c1ef80688e0334b438082b30eca1b341a5942b1b0637342a18dcb049a17743b98d909b9b04fc07d94a3162226a426087cf0892093403291a903de2eb408891328ae7182c12442b39b9a0acc26c938c856713146d186a508a64fd42b982b296af528c07d813f0c4e3704126824b00ca047c0b78b570ce9120624084829b9b0d2c3b24dcba9462cfc3394dc18ee624726d1c60b0bfe135c55a4d9d8d522e6e2958b9a85670e941594d91896a0cca243c4e7090d360e2ff8c289a9f13642ff8d4e9adb08041b94d2d8da214f2695c34f06a62f1245bc45d116d28de1a981ea8cab41fc32a8a37235134a67ed90049a4b2d348e84d1d8caa46a24bac17f0dee25d486b81d724ba52624dbc4512435082e324820b02fe473434b8693136e0d0a5ffd351066a152c55e8bfe9a37192433942b58d8e0ad262ec6c9066a3172684c65d0de928260c08be683d307e40f490d70f822822203cd09080e100c2008f24880f41ac2038f269a133ca483e840520d933d62a286f681c3) (ReplayFast.packedGroup 6 0x2aac97d8ace88eb00e429c42fd80721dbc163c0390c1617cc6c1424d87261ef20c6c4db0b0d037e06f829c823b0b1c5ad406983ae14fa01cc0390c0a182c08e94af06a6488c4ce4039823a4e2c01c878b0c16047436894a300d2165c011900b00b22afc92282fd10da0934002878b0e561b4419e94a30062047c1a192d7031a33d426286d3101e42e423a86311546245c048834b239e2a5a23ad4a317de2d34a6342fd807203ae93f90d524b901a6075806884971b6c78442139bb23adc1e9907480d317fc03440eb807249fc213811d28721e2c2ff860b05fa2b5c0758acd0d5e13645cd4039800a047401c900b26960e7c55f8597294621b434084750c9e49ac1a0403980724e2c08e4039802217fc01c411d8496165c10994af0c1618142c18ab9165a00145448353133a07d42d9838f06a62674357811d0da6044440893770f664614568450f8bae143c1aa89d08427084c12586d10f16008c30587cf14c614ee1a9898c849b402c9a580570b2e1a8c365824c89070d541a78a4e88eb19d4400832a8427084c12583b58d4649fc371857b24b90cae90085dc8427092c805934b00ae46341098340849b0e0c606424b84961b4429e85ff049a01a6034876485fb00143058a84849b528c7ea927f05c6193c1ba81ed17b9092e30585ff027729641a88a6e80d3182c38d40398c16004e53783531331001629d94a30026001401c8069157e1e2c12586c90d4604ec02c822f1bc611645c28dcd076a1a7a01cc6c10a3e29e42748038827701a400986c9000a092c87e8213049a1b043c582fd02750a9623a929482771b2419586f702761542126c51b090616c4126424b800a0bf400986c900d2528c2dc839f073a092c5c285b526c6375c2ce8cd105491db65f38bba8ed7013c02981b68ed32d140db4005800a14eea578013294631741a5853a8bbf165c9b7837d28dd14ee30285de86574c0c199400580261b2400280690d460cac02b8830800b004c19580690f160bf46fa929b00090b1e071829c800b0bf4a51801300d21e2c2d983f50b361a8c36482151bc61b0400282c7076a14ec0ab893e876b1a6c152432b80d2004ca5185b50b3a1b04406832b14f246a421e877304fe4b32195c01305fa1e2c6fa80130f160bf436486f70a4e182c2f98b8106560ed456245e18062307c46641a9a95a06a217ec01316de1b2403486a30dee1dac3b485b117ee178417e820f042a12bc1994769802601a43b485b28ed7004c5b780690b6a1da634d859d0ed9178600986c900d21a8ca5185e08d8319449b145e185f630d22efc60b153d143e1a885d688c7118c2874587961e0d5400889cc89b70d441a980111365004e305801288e71b4c40887b30efe4ec4184411d8da620443d985b3071e11ca009c11d00260cd42c34013823a52bc0098d6d09b5161e26d94ae8b07181426b8ab889b70d2c3028a9e835329c42f68a748027047400981a8890f209c56e4469818602dc1764457947e0d4c616432594ea0ace1a9899c83df02e422241a98c1618142f98aec81e3206c159401380d2165ca5180f100b216cc0098143957e07ba009c6d116de13bc07880690b2e16d411785b300b21b3435194a302860df4411936f0182487c009831b064a05d40d4929482871b445b784ef00d2165c07885b5045e050c36686a3294651bc5c280c11e0a216a125c5970d9a528c27c839f073a092a192c31b064a05ca0f7c597073e115a078c0692016165c2d980570d9a1a8c0788231227611a2078d4a32276015c0784143887e047608e80692946050c28f8abf090e07bc02c8459023e31920f7c11d00d207bc3398631231619eca518143157e147c2438b85017e0ba488285830b0e149c26284db19da115438992d922fd121e00b839f049a375a234c07128dd07be08e86d100d2008c0a181ef0bc1093655f86a3294616cc34c8693090d07be21e8abf29461b349a5900b0b2e015c12691a90d82114c26d8768828701a42ef805916ae2cfc0a1867b05ca07bc117806708d243b45e991ff173911a62ef806903de08bc5ab876a83df01a40a18b5724f22e720a1c11d0bbe1b44034802316ae1a8ca51843d028619d40f7822f08d246f43b58745175a04144048dec975b46fc14e476ba94616cc3498c1f026e0b1a0f7c76b0b71050e08e843d0bbe1b44034802316ae4a6c35194a3168e07bc8de920f219648a40a183bd1bea24fc3a28bac83df0474a5185df168e01a435185b90f0a44dc02a81ef1bdb48a45d64b3f866a02aa2efc0691be2177a2f0c60b0be6296c1aa899a8bbf01a43688023167e37b42f08df30b3a378c349869b0ab6177c1a14df58c1617cc2688ac49be716746f186930d360cca59fc13f167d37c6017801b04621e1259fc069023a37b46f88b3f24b249e259fcb3f173937c636785b3058e16e259fc6cf25362cfc2b892b321be431c9524deda01644ec2cb85e099f713542658cfa954726841a78aa29bcf2a5c1a58a6c9bc709446689456800b167412880049bbf538c8d44ddd866a04ec194424d8d9a193c12685da804b009465784cb194128369f38a0c967f4a6c3b084bf0b660df42f0c5b3240a16d208ecb3f023a1b442f080689bb744c48964dcf8c1617cc6e0ca711b070d4c4cd493b88d20a72417c6a312750cae30585f3170210bc55542c78d36370208ecb3f0da2)) (q (ReplayFast.packedGroup 6 0x53045d6909c8f7b16ac1ca87bc975b42b45d68d88939b33ec4e648b185f622c23d5c5ab0f553a869c881ea9d2b09dca694d338186198a52cc4770baf167c2eb4a09a5920d4452c471b842a00c20bdc71b1a65036e1ad817a81a7036c0698eb68fa328243e84e8f805e4d324d6c9ad15012c2e119813a935b09f44c3435586aa0d4c4d68354942714b45094a4583e22c2a016c02d031d0c4e1a783128ec317fc7228a45027639142ff876088e30e642384b8f85be00e2598ca2d06a63052356c48b0d591db6059876c8ed348943b446538d4a3aba17ec2b705f915ee2cb857a87171acc1c54333971e0cca31ec6d1000a00e416f93b30c7a194c2cf8b4d0c550b7e857864905be19cc37a91cd0d2e2cc41a1484784f240fc9f4413b827600e45c98e450da204ec01c94a3108e09e4a4682e305c2006c9d9859f20fe296c68e8e4383160d125c9c84703b601fc5044a5b87f2002a504c27914120d123f9d4030fe6367209dc0051c8a04ec36880390b3e390a52cc5ff14b2181c5c945a389b2512a09dce450b4604ec2f38a5a94a70d445294e8981d22d6a738cabd06e1399e04080850a252f4e00c825294b7296c1a88a7088c72f4c2314e639c2e1f02730c4df1cc1229622984df114908262cc8208945f0d4c5174b85873e0e745c24e618c4e04fc86f8539073a16da3c4c1010f1139763648d089cb31a4c2da4e5797ce0dd272acbe917ae0e4c95048db82c2236a4edcba906a6276a584c2010b090d565848355138d27861a989e09ca30d4c4cb4e4f8c92438a585c203020927264e4835506a62c2a726c545235139260eb91a8981b1b2c6064e45a4f200e2721c5d70a7914de0e585369c7b35746b88d9524a2342a719ca21226938b632990e29c4f523c32b4e17816e1542704c4df2561381e6aa93b5097937ce2988e7a8c7b18f45924df18ad605ba32bc6572351224e22688929aa737c46834c599aa631626b1d3ad1a7d354e6f98c6098fb354c63086b718f9354e35c86bb1ac534ce6a98d329bfb359c6c384c71a8537d603882529be7131c63940f181e22b7c56584c7157537c62638cfe9bdb05140b74dd9946228442638a1c9b9f484c01c4dcd9a6e0e646834b818d661ac46ac42579702095a2d2c62b0b4a18b20c1c54b030536861c983971401364e06194329a9f18c49a74d0189922842611cc231d7e0f4c8444c2387be0f14760424d8f9e34042f9824c939f273c6a780831845360e0c4851d08c20fdc28a4d6da1260f4c7644d658b8617048184661817219826a7c65b139e188c05e8d6491b7027446d40ad815a353a680c5f30bfe34ea2e6d0970b9a42741e590989907522c14d47cf8f9e34fc1c983971a151f3e1ca839719ed1e563e7879498973404625835719150c3e1878c828f9f1f3c2f685f91b25051e0a3836e9acb198461140ad815a35d42948d649a9f02b46c24d39a44212fa695d0c710b51c1e22687069a4b3e8c832830f2051348e1db846a91eb03bc2204113822623d267acbbb15e92fe642d91ef127f2fe41f383db07c23b3249ac93f126a3952679c59f116d33c672388f5078e3c1c0018cf1032a3d3245bd09f116e00c2678cf5b078e3d72676cced085e10dc5564ced95ba2a9e2188aa699a319648d44c9d872e2e1a5fccbf907ae0f7c76b4c678a460e82632ca5d0c062e522ebc647214634947de425b8b3a16da089c11304b6175a62fcc5f1d31318e63185c30b8a41ea631d0250b8240ba62fd025079a40a2615c6610c55308e315862d010a273a5fcd09d07ca3b3a56cd17d06e901be153806e85b32b6455b8d4f15e101be069825f05b246740374befa0360f1c80e463f852218fa01bc037006a000a5ddcaaf07da2b4a5d6c42f1a2d0af615e865c973741ec2e2902e970b307c5c2915491634b6c4588c2297030b0c37a4b6f85920a825abc68308e12cfe1648e9896334cac5a394192351273667984cf19e121d61a789cc88af115c5f284cf17d121864308874961f2efc1a88b3496030d3c8d34aed86962fa24b6d14312da2e92551c34b14c129e61a589888d03165c3404a45869e2912527c34b14e9292e1a789888f571eaca738225160128362a691a88ec34e0c5e2472786a62f6a29cc5970ec111de29c84768d5b1ab4393491180f2244229ac3850a691d3602e874c941707148d149d18186319a3e6c1c70f9926ce06b91c29323528c94b493b927634e24c3d4a317dd25b61a88b189277135c26c8b5e922f283426a84cf141521d643a8c9c9137226ca5948cd92da5124a10488f97f60d2c658486da7a22faa0bdc17b1855209e886896323aa4c5a411ccc70696305240dc6350b9119a689b86688f9f36642f38da089970d4c4c8445789aa132c5fc41a98352115c2f686071b05115e22b85f505651d963b28cb68ee74eec1a9888e8edf34ac52289f28ecb0d2c60043bb86d20eea395c35714c11c6e26a84cf1a451b6e14883408bbb0664289446b8d2211aa2ebcf111e023c3c7dd43279cc20c9a163c6ab058d02b6056852b2709161e22693268907120c4c6834d130d160e20d8475930e0d444c4441b86a60d5452542fd884a106a163c6ad0d5e317a01cc0390ede0bf4163946d08e915ee09c87608a7f0b8c63144db92760a6a17ec03905fa373c290929508e90bf601c82fd29b600e423a92950a3a17cc3058b8115d6) (ReplayFast.packedGroup 6 0x13847ee815907ce3a6223ecce10cda408c23e8c2e9e170f9474c4f0987b2408a783c5072059338667090249e0b2fe470a89389dcb533474c43d187a240921f7d29507dd3abe8148e9907c6317c255902a9c0f0f0c812445788ae3aba6cfc2a323512fe66cf81611d322fe42114803a056200c0ca4d9f97f2200c811819520552fe65fc874da04a01543a6902b19c305841e98e988e9b00d41e8874c97f32fe4617c05523dd2fe65b2902917f230bc8154803806a200a617c03507aa0f8c8118e9900aa01ca5fcc47d20462d94814816117330f6474c4b65806a11023a6c0731d311c5e1e88e988e130f0c811466d82c2187e1ef8e988ba33854371455d8782408a250c66d2051040627890c881bb122c9004035806a40a406e83e12055037601a902902020f941eb8e992046039c06e80e524023ecc80b8f1b1fba122c255902d0cda157c0e08f9900be1284273c2a92041128601a9029082e01dc0638709062e100c27890e7204d0a360cd91531cd9040601a902907964092059c1551f3100d607780e301d2405c78d8e99006a09ac3984035806a40bc0748e9901da3f740718f1b01de405c0598e1507ce40ac1468f6709ce108c23e90c706fa480402a85d10b96187c250810089cf3a64256c3d320490a3638b8721051a3ae201ac0e91d3200d4211c3df204506561ee8e98820304042734035832a409421180ef202e0aac0748e9901c63c6c01a8077018e12b4135874c895b03b47ee81bf204106560779017055603a474c80e31e3600d403b80ed1fba031c0598e1506fa48041dc848b032a3ecc25584a1205a3e6421281c10e9a231c5b280f3042a3b920cad20106fa0ee486380ef202e0aac31880e91d32038c78d803500ee03b47ee8e15032a48ac7cc84ad083e409c974861a895b06f4245837d018e02cc3a688c716ca03cc2568ee4832b03a474c80ed1fba40ac24580ef202e0aac02e80e31e3601dc06380b7205a157421281c123ca0c5c0c8819509e2381c7e4472f83121cba5abd1e90bb52c261a9899e95df490461c47d9a29e136a244c51f09111d9e67087670fb2497461781f528a12b8e13a829c92e309e47bb8a1b207e39ec3308813a19e136a3eccd9f0c122bba3c9c5af0f722d5a3b8d4d516f11d9e6178351173115fe0098ad7158613345728ad7158615fc3eb87d90faa1f1440990b9103617248808ae30c622b8491f83e921662b3428e91eb12e22b9a2bfcae515ae2b0c2968faf15510db635c86b11911019e2c2857f0a42019c3b087710f260db402b8bf886db16142bf852100ce1d843b8893e80cf1d9c584858500ce19ec1b686de9a5734ac49f4067962219ec36b869700ce0d02584c57f0a422c2277fc35314711d9e2bf85211dfe1d9c584cb0927b91d9e3c983a10b0a1b7c0b2893e892312443b34effa01619ec2dc94cf1a553bf601c93dc9df714b49bc85c88e4b1c941a88eb8821f1a6434d810e9dd711447754e879df60f4c1e58e869df740041f28e849df313c42a74edb84f60042738c4f30f9934466888d172736346258acedb162909ee19a827b05f653149b48373039e39c26c7cd8f279509ee966827b1fd60cd477d4d8f9df2363ca298b149df70dc417681fd26b13a36746858288d311a49894ef995ce363c5ca4e6fa88a39ba691c0291a4622da2f0c6a30bc13aee5a690e29d531144299921a8143297c0504e9f8b2e1afca378f81058643749d14e9b94be211a6ecc33b015535ce351937324f2484c0c3820890633a3c52d41438d9a1a8c0a1883094f34efc53c83f896c308bc116803094f329e45b043338d261a6c19985d296c335cc2da8d7316c1245e48b8dd89ae74efc6b94b61a77e2d842d94d539aa633da5b0c05716c129e62829294931b29e44c64e779cee09ac1308e9e9cef3ab4131901c948340ec2478f9a93a71a7c10a810b186526e64dc826b04c640624dccea904c23a6a3eec9b915de267c3ee8aca9373044c4f389b913a628745208223076608fc8034d738b320fea3d5c7ab29ce2f141118b3a9163527c458476b9d6a3aec2798e76846b35cc635823f15a5061e0c38521252a08d40fb876a9d07437c49a4187830e084400892231d06484c1194e83a1da0e846198a730045061e35082330c2a488c90981872271343674183c507be3a123e8c7d1108d199e1a989e689674abc34d800a8113163485e80890f921ea43339400818b114c1ce839f018912b625984ad0429313e6868c4f06ae32423bbc1d323f50bbe06182ee89231ddc24842ef816e0bba741cff907a63a0a760c3e507963b0277bc67122113bd62f4899a85a30b441fc4ed99db22a62763d03304c63b1a6c9cd93031e0d0a779c0b908813bc6581910885ff0bfc87d4eefa61a0d02509c52b14253bb62ce822d0b6d037e06f84da9dd714a488e4ee9a226155a615c59918552d2e3588b4a9dcf1154352943728cd3b9602b80309dc714b42b14ee187ea477c2d945638ac64a449cd4edf8e0620aa45fc5b30b6a015c45f4a2184a228841064edd822a2aea76dcb69022a26e276cc39715213b5e2a893509d9f0e5c5e84ecd89923b3267dc43f074213bc67d4337866e1722766c44b0d6e4ce2764c3b30a5a4fda762d39718393386670834b185d0e061c08caa99d733ac1a58c389d7f10bc5c34eaf983a467c5f94ea79a320e646a34cfb8f9e))) (q (q (ReplayFast.packedGroup 6 0x32481681dd025e03cc814412f819240ac1f38e99025e44dc811412f819203fa08dc40511c50466a32872881e740ac06a83d50792408c812922b02e1032681680c901e6033c0808c5e821b20744d9877482030b2478d40f3a05a15c45b240cf81aa3d9c0cd80ce8193077401a911b094604bc96a933d094643741c3801b006a035488d8fb309de23a49e6878d0aa2026c0b681d71e36374408d404581e601140808f06808b011478d81191fba03547b3819b019e0324079410182323f740e080451e3603547b3819b019e032c079803523ae122c2558f9902620a3204ec05f00ba3e640aa8e98808b05f48148101204603cc099804509460f048124045821a04cc0798e15008a018e2b586e2808b065474c809d050238640c8804502fa40a420a8063026604647ee80d901aa3d9c2988fc9036201e407b81bb0a3a0ff48109157202a189497b902f202e0adc33582d6832b05f481481011e1104ce08c8fdd02fa40a406c80d51ece40b40e0855f238a1d44099810d020215720bec1191fba03cc01a8e1506fe0322099c101204603cc39d83c1204a128c1bc902c823303cc0b381010c3e408a086d1d72049040607980d51ece040478d813323ae0434067819b1fba059c62f410d81e604cc8eb81a08203014401a809b219214742e840f381aa03cc78d82f7008a065c0808119204504060868191032e0e140808fc9032a40b40e380d51ece03dc81591e30e661d1c43c817c835710848144197a056409417b80d507860ea20cac197204603cc78d902b035601140ca41ab832e408c0798f1b006a026c0c881cf1fba06ac2e841cf81aa3d9c81581011f9203dc8f18737062d065e70a94bb0dc504360798f1b07d238641bd41019c2a20d481590c921ce381c81140f381e609bc7ee40f3a05603cc74c83d101e63a6481583dd0202408a079c0f307e603cc06a8f671c2a033c0c881971f92073c0a6838523ae0ee408688e10f2e063a086c385077221248eb80850056005c086810b097a33cc6f040f381aa0ea4079902484df0fa41bd80d51ece40ac01a8e150336033c137902307860dfc81243f39c2a00d41bfd0e70a0611021bdd02705ef40ac74c82f701aa432430d88bd298616641d042f787ba408a067c43907de03547b380cf01ea3e6421c8c5f1d5e480208cc37f1082439a067c41720523c2c2628439071e40a406780d51ece012c0b38fdd02aa3e6408d90250232409c1bf837b02660bda1bdc03d0daa451a17bd029019e15642af902d0a623f2421780d51ece00f40468a0b2041046620a805f019e00f403b840306f6023447187230e3e1cdc8ad86ff0f3a046473682f707e6124c24b85952671046e21c81671fba05547cc81bd205203547b38fb3023640b48eb855f204e100c4324439a0520f5c811442187aa408a20bd02b07c240a208dc0d51ece00f425184ab205a3e641bc80f50e7a1c8439a90f50236408c233804b23dd104e0b38fdc87df00d4a66437981aa3d9c24584ab28f63e62099c101026640a40d0c0c905963f72099c37f084e40941e48c5f2056012c26f83a2820300d409981011dc904ce01a902d026653341bc413386fe0ee442491d701aa00d470a90e727e2117c27885050b3e274c09990290882402c99883a08267122c06a8f67006a109c20b83ef1f3214dc21c855f085e04cc7ee8f1b0342493a1f7c0d509563abc937804b074504ce03b80d51ece00d407a81cb0ef63e0c151873d02661c844968fdc86f33a64080884906fe0fec2cf90e71c02530a080d1d7006a141c81583e320524324285846481a303547b380f5033600f4736873d21c21cd439281188193409401a8e1501a212b474c9193088240b40648f1b12723862068d02503ba03547b38fc901ee064c0dd837901a21d4c3a4817d02024d02068c1dd204a0de474c80d101aa3d9c7e481bb032600d409881e286f33f2406a803523261104816857706f23c6c02281b101350ea61379022862f03547b3874b23a909be1bf804b109d033606b91ba8193156401a83ef1fba15f40e7813320560a8c06481cb1f32053438b40c9a05601dc04280d5006a09bc06480cd1d32405c0078b590786408c1bf90c90c3622f487183a884df1234210806304de0c5a1f7c0770842018c06a8f67006a0704065819b23ca078c1518755186e456c0ea8f99092a3e0a1bcc0d51ece15640cb8379205615f47ee84e10ea61d248ea437981aa3d9c07b8421091a1f34137c4f121921c220e1cf9901ea016a059c48d092a02cc81541b98cf643442da412fa40204ba0acc4030746014478d412fa052408c0978159173206e48118559205203547b391d7204e01f4209840102ce3f740aa80d910ca3e6478d805f1c320644290826f23ca31fc3a987590f3e1ebc1bc843b0c1a18dc3328b75205d05660979023205205641ec81671d310566097902320523f745cc91d70166408c81490270802104c03e80d90ab203547b3803500be06f44328f1b00fe38640c88d9f23c904be811902907aa40aa07fc3db2055035606a902308fa200a079c3c3205503563a680f308fe3c1406a832e81e703fc81480f3204a11f481591370e2d03fe079902508fa0f2481540f380aa0fba06ac03501aa3c6c7728f050ac240a423e83e3205503561be80fd1f3203fc7e481c301e611f48158bf90ab20354097915b0eaa) (ReplayFast.packedGroup 6 0x140c03140678db619d2031c2b100721a8c031869301f613a42d994eb062e24e417b84ed27b9018e07d84e9022616cc18b94eb05ee03ec274811300c613b494d86a30d3e0bec19e4063822616cc07d84e9062e0e8c1be90ed0b6a4a6c27184ed0116018c03386a30dee1a7c0118e7902da0bec15886a3028a11ac3718d331b95044e2cb80fb0226022c27486a30d36487c27183f52452092a17bc4e90f0a1a8c8c194b083c70bd476641138b3a1a6c1588017022616e41178b331b25044e351893900ae01442ce869b0562044c4b981e30681044e07d84ed0b2e015c722876700a2166c2748cf909c60fd42ce808b00ce0bdc0b693b51bc6044c18e42f781f613a42cb929b09da1a8c0ab82f70cf60ccc19e431d8bee267a17bc83d01f703ec18b86930dae03ec18b80630036165c86f93b900ce160400c851f0a421614213808b05620c7472285b9071e158467c816f02ee4ed4191833d276a0c7c089935111820bda191c973066a378c3ee431d81f60c5c031869b00ce160400b80190a420ac41178d92862f41242da40fb80c6019c2c0851f0a42022c351878501f616cc18b80fb0b66018c03385810a3e2c4429086d70e8a1a5c93d93b506850c5e1d194eb04621d140b7817724ba0cf4191831d070503ee033808b00c6160428f87850b36165c86f85b11269022e03180670d46022c2da85b90d361a4c025921f0a3e0d82045d0d1009219ec21e807280c7018c04594a301f6155c5a386750cf610f45ea40fb80c60ac40eb854501f60db45ce8b91201503ee35190cb0cf5018e04580fb062e018c3c591d91dd20de62b8867a80c703ec158808b062e018c77485571a6619d218bc0fb06f6515207dc0fb01160c5c158855703ae34cc805821106890c5ea51831706f10dee94a85210ab64a542b6867b1c8a0ac410894a3157a075c1a2437980ce0dd2045c5410562528c1bc808b06da2e72045c6cb2696165c805925926622afc04543798a862d1c1bc843d0cf50de62a18b4716661a8c8d484db0dc60b042b6867680c71a8c03188d886db15b494a40fb8d4603ec37143178a8a2af217bca071486287401d8a2880cf0bdc35180670ade1b8a033c80900cd0bde2bc929485af166c2db42cb817a198a089c1130556391a158c2b1291e19d41658a4506e90b2e2cc85b3252a148428c90c90016156a158c5990d460ac42d9850321910ac693c85990c5e0a446a642af95162a841ab8afc85571d9c1d98aca842308440f1422995fe2984526822915090a3658b8ae9172e088c614426f9b1e382a112c95103cb09740ef87aa83c709fca4991fc83ab41fc0f541cf9a3a41fa0e3cec1211a0f4c76141c39dbe516a0e0cbb7047e29d20ddc599001608b4117949107ee00c20d8c23f001d06aea128b2a8343165c2d992010735065e02b83a4832744dc0dc417da2262d62064c0c915e505ee04b829c82b305ec6fe41339d7a097c82b412f97d248e407cc19301f22d7c0ac8c550266065c7ec812f05c605f414d8b4d02e104be0cb81a1025e34ba0d0cc55032e3f6407c8b5f0266056419d800f00b2094a0ced34b20160e6c02b91ee832f04cc9018158832b08bc2f0417d82fa064e46a815882fb31547ec8ea502b205c619d800e82b334dc07c8b5f156600e430385f51a6a04d4698413395da3282098c51d0e5d04be69885e51a69046625791aa821f29a41128b0682032824a2a40ff84aa1b149b040f79d4a03ce98692cc81bb0d4453b40d5802239ba068cf631ed2099472f40cb8d560db2022c0cb0089033e82085c5214d032e2e18b9a819318e431a8aea81772a54059c34b14d502767bc8ffb03363cc202dc0bb03ae043c018400f808a3a640078fdd00b640a41f382cb2055016e785804587de016c81580450355016e0078412808b003c7ee8167226e02ca01ac5750881003e06a8f67006a03240e0800f2052033c06c855f1e360274811924f0322078c3aa915b008a409406881c2808b003c81480cf1e360274811803500b6493c022902706fa488c0ac405b801e033c78d805b00ba2cfa02dc0c9001e40a42af80d9008a409c20e81c100fa03547b3805b033a479202dc00f019e3c6c04e902300a201fc70a805b1f320344065902f0556037480b40d1801e40a48128c5f079204c2065c37d218e437436585cb09622dac34f405b8546003c06490290abe03640e080350196405c068866500b6456c3aa914b03c9016e06a8f6701ea0274811805b0191037600780cf1e360274811805105624bdc80a40d181aa3d9c07a809d2046003c06490290abe03640229027083a0342065c0d51ece03d404e90230192003c814855f01b20114813841d0196034621d87ad22b6016a065c00f0941027600780cf1e3640a41ec8b3e801f0374811861f0202034400780dd2046011481380c9083a070403e80d51ece032c202809d0231034606e80b381fe408a007c035001e122c0978e9901663d5481240b381660322007c0d11f3203547b3800f01ee3f240ea80f2801f003c1579020801f03447cc84e7202e020c007902f056e4082098c1552055003e02290270192107406a8f67001e028c0ea85591f92064c73840d1825e3a640688100825f108c06ec1dd01aa037489b816c81bb44dc06e8e9881e7020401a8d9e81bb0f9c1e9902b204a12ac900405b80b639b406e90248193)) (q (ReplayFast.packedGroup 6 0x7a44af894500ea327c4b088d511ba0dfc82c893686ff1ad4a3f84c500f201f4228853309fa1f1c3da87bf09d6126407c83b321e24b7c205838f2696254a0f4c1e907fe1a84274837f26e612ca274c6a109d247ac9b9850b10aa20e482c8417107d142e28e851b107513a6a1c835309d1141e82c8393120513a646788a71142416420b88ac87ff13a44bd84e110a214744af81e900220624634875f07fe25f437185dd0d22505460c43ff93060ffc48c44e99192138442880751b0606241a8889904f22e4c95785c7009e2daa273c1890a3a4a9a271c35111310ffe03e807700f61fac93141e9a5120ffc15a84e110a2062444e906f2526060c1a286f50f8207a43128d1289c30d4c46444b386a6210a206c40d216605e41f484b2817b0d3c41940858106021405e8f52804f445410e4015802a009a209d223108e503c20944db9b0208fc6384413807244549ee83b78d8e0c542a3854d294627445f38a0d03fa0dd2016c987005a0d1210ec9ff27b9085619e8767080e2abc0d88c52804f009ca4784da824b50d411b411f823e138417d81250c4e0edc36784530d4a085440c8ecb186a2292092c6270d4a4dac86f411f89c6137c88a813f05f61b3c22986a5256204949958c830826087408f44e38c4e0bec229837d21be194c48e44e185f6455409f84df0a71136e11b932a87f30fe431744b1802e015ca1b93cd031d0f5e550899f03be2b7a12dc25b0a8e4d4212dd49f04b612c41eb84db01de038c27184e100ae44ec87e8b850745138e35182a1045a16c417d88be89b7527ca0b8601293e096c26d84b109c31e2c7308011105d136ea0b86a300ae16c433d8bf7168e2e1489c44b18e5a43247f1425b8d821e2c25882512606096a258d3eb123912be74a8010895b074c8d444ab8b1e1ab46b5446789160864296846689432d34769829a890f1adc35d8a868447089c1118b4e838307046164309844e0e6418487810f061f943c9410f890e043c5fd4487844e121a24ec85b23be24fa141c2a100920a0a24bc3531325124e1a989dc891b15fc574402586960092243c22316e111f63649369259a4d440eb8e630de9119e2948a2a88cb249c75b4463847e313222fc98f085e265a22ecbef1d2d10ee16e86510ce910e62cc862b185619843ec4421a3d614741fe4337898e0cda1ebd4170d8246a21ead00b07e60f52037c4371dc500de5a182b309d60f5c210848b098a068401b806f0b661a6421c8a6708760e4c53244398b661624262845d069610e222ec34b15220e4c547443b94c229c453386bb07664fdc2938529252629aa21cca63152229ec225843921dd01be1c7848b034213140f9942d00de298c5488a9b14f62a7422590ef0b2610e63dc93d880df01bc186c34b14cd01bea16838f089643bc3db87b10fd21eec1a58a6114e207ac35d91090766164c318849d061a4ce201bc2b307ae10840f9848b05663b84a1288df02d205ac0b18037131a077c1a98a62806f343474382b30ac200dc1d98dc0806f3f7c7428f15006e1e443988ef70e3a3f9c382806f054e20b21ebc3d709162d0c0d043d7968613ac21084390d6614b4262844f0f6610ec22e844b21de0e3c2d98589100e0bd454383d726d9117653e8357152110ee359852d0dda20ac381834b152110e65308a6309d6070c5334421867613ac36c80ab064b1a4c2d985b5062e44e2159c2b324460c92159c42115f20acc0028a8885672ae4159842115f2121c21c8ac914ea0d4c4ce843b15f60acc35786d3102e1f6c56e8aad19da168c6ce852720ba2b4221dc2b30d5e1b4c40b87db15ba1b1c55688f70b4510e62ff8ae50d5e1b4c40887b321de108e1c78dce88432ae42108ac905662b742118afb082e2ab2211ca4f25122a7a210ca7520b22cb218ed48f063903360df80cc882f0e4c75f403581da00d2163c2c718f91056a578c388233076408c441388ba34e20f4c1fb03d1101673384628807167c4e743f5816e1db2159ca7505660fd41448af887eb0acc29085ff252a2b921f9c5970d46016418b8c0d116e0bec69143ef94b214f21eec9bf231a38b21eace9f157e06721e8c2e304f249d41e4c30105990ee61f68b7922f64e3a1d4cc6f1b0a0d5c66443a585224fea033c23b00cd0e1e2cc800b292230ca1c1cb3718e50cce17193d6830f164c994417186fe30740b88091030e306c17183331eae00e2199ca6d06fe0ccc60e437f8122061c60d8dd902e10dee23c83a086db028400581bb21924d2a0c3c60914d9024653680910c12306a048c171030e305c09a836d17862c044948091244604ba048c1eb17ae301c1f68187182e1e2c8ec84c508ce39543d887c3242e442c048436d807230720c3c5f714d905c6536817118360dec2f88c1682e34af41b6837f24f2061c60e859929c60dec46a8923175e305c536823f02e10dfe536837b182e17ac60a437ba57a0dec0c3933d18390dee0c3833b1839061e0c389c886c30cf40d8418786c2306c9c6836d06f6393c0c38e4486c30d842f68c1686f70d8460b837b0bda306a1bdc9c90da217fc0118c1486c34e341b0894106db00444e4436193921b4401194a8866717d460b432385ba2b8a18fd0bf24a10c760dd80a085ef2bcc06488aa823b0b8c08e927e856308fc00782999da60dc2089c6351df503ee14c86288117115494d40638d46) (q (ReplayFast.packedGroup 6 0x7c0c741838c0e037e36286bd0be21d9a05ec6bd2751029635e8e6e803f1b1400f80a5017a25c4052801f017a1b14a51818306ea037c0fe81ed2371060e16d82e10cba46a42a586f8817b528c34a93d703062f9a052c0a50153007c362868b26e606a2053c6f923ce4aaa052c6bd20de39ba00fc01f24ba1a2c371851d0d7a2e3c737401f803e4e0204fcedd14ed007e0fe81ed29462f5437c868b003d02466be8ad7047e31b203ec767046a0e0c2948c6103622b2a03dc5c520f100b60c78017005901e65238a430c6a292203ac7d104f24fa47bb8095068a075c32b400984f21952003d35b26410006000800505a6000400385ed0816167c03c8e45062e0f74004809f10f5002603d800900ea01e4115809f104a0b4c9e786310f1e215a03cc22b000e000403d800900ea17b420585f9104a0b4c44689bf20fe26c44b54009813e2172003c09f10ba027c03a882505a601ec03c8357279e419c318800700fa1e3c0d1400780ea204400090b70f0e0b4c3068009000e02a405280a70c821fdc8ad8763048a4874188407d8002179c4374079800201e42f9840a80f3027c159809f0f1621ea03bcabf14b501d6149837f00ea1f14169807b06ca00049c58091017a445409888ad081a22ca03ac3ff00ea01dc03e80790f8a1e64169890511420d4c098883880ef01ec1a6888080eb01dc149807d00f21f141ff879900ea0b4c0008e450ec204c44a3407580f60d2c3e282d300ea22e40dd825884570d3403d40778f4a01dc3e2822b05a601ec1a6834f110a04c441d43ff80f60d2c453437f869601ea149c07b069a0d2c43e422b80f60d2c12c407b8002181403d82b3013f182c000407b8002001403d809f00c608ac00085f50072175c205422b8002217443486af2571027e00085ff0c1621ba03dc22b052601ec04f83ff06fd01de03e807725190ffe2ff800086ff22e41a984e71089027e40887c5000201e403e837f0bfe027c4a3437fa44600042ff83fe80f720443f687a506fe01ea207c4ff03310dfe03180eb05a60db653c8d4c85a700e4000407b9186225403e807700f60d4c4268a5f122625e4207861d071e164c9a5840a84b301e403e82588527204411580010bfe0a4c169836d06fe3a6c3e287a500fa01dc20b894b039210e220bc07900fa1e6427d84511256104c49e437f80ea25940d3c7d104f2211c1a281a727c90db6408829305a600042ff87a500fa01dc1b6896507fe0dfc4a9926312110ffe422835311710db640887a506da2434450436d87fe105c351829310220b4c3d2807d00ee0db449c8a5f08732564931890e86db199421c8f8500ea0db221cc65b084309e421c43ff882e0a4c40882d307fe108220bc0010b3200e21ffc6a307fe24e420b44218f1e07aa1ffc8110f4a01f403b83ff24c6108220bc353082d10864b7890e882f1e3c42543ff8f1e2562169c0010bfe1fb403e807b255a1874a5c928f0d06102c3188f3912d6233c35187c500f201f427d894f06a64dcc42a4293800217fc149888d0d460b4c444888100fa01e440887c50f3222143d2926724b6222a169c6a310221e9444092670a06222a149c35110b2181c0004259914e1e64459422b800200e4000822b0bfe23ca115c89f04b220dc52f887e83d34da42809350800300040f4822b106e09661a9889e845700041a580bc8003000446481e900020d2c47e400183d20a2400041fba0c63fb41b4905083470d3442b40018002068c1a6887f10f9068e000887f113d0006000822b03f6068c488818104b2442c96942598a9e532499141a3845647ec0d1422b83f600041fe81db14be3ddc31088308347000403b807d122201ec78e8f2f030209e40fd80750aa608ac79d91eb168e0ffc0d18f211e2e0da4476852b11e108ae03b807d00f63c748f485531e7a3cec3738417130107ee000807500f201dc03d851d031206cc78182751689027e3cc8924800307ec14086a1013e002400080a700f201f403d936909c24dcc1fe8fcd052a0a4c21091971f8a402c7e785ab1f8642d47e5825904561d743bc836b05a5108635081fb08424dcc24c84e10d42488c8cb84b289c309e41a244b380f201f403d83fd1f9a3f0c1498fcf06d6239447688e7146623ea210c1fb00f201f4911892907fe10842598909120e239448292990a561f243e587f110564994833890f11a60bec95744b389661262210d223012e01e403e807b14be10847e682950f0912ce03c807d00ee12cc4a2812f0f320e6495d44b3896623b41a588b2896701e403e8077253214ac3e487cb0f521fc4415840f24ca0e64473892b20ce4abc17d88d6893323cc1a588b8882f01e403e8961129e246c20b9267222a1e8c99689308807100c005441780f201f403b8981129e250c9319271230d0ffe480834b119d07ee0d391ea83d307a496281fb09c221420fdc8c903d214840fd84e324ba4a544be88770bfa259a1bfc9390d2249d20f4c1e906fe0ffc464835310a20d4444c81e906fe0ffc0fa807d00f2253420b892f0f321f243d4807724ba2464931897c882f07a41bf83ff1192488c1a9885087ff01d419d83ff182651fc275892120b224cc4a7841712090ffea3f84eb20b2131403c807d07fe247c283910687ff14a4228833b20b251fc27583ff0f8e1efc262933d2256102a1ffc07900fa1e64859891e86ff) (ReplayFast.packedGroup 6 0xed4014910b006e149c02c86a300a2019c19e807ba93e0bec45f813f0a71019e5b3817500722a2c0948a7715421c2c57e4051a21600dc2938029076a018c26284a50946129c26f81bb0046019c08681630ba600e45458aa115fa0d5c0284067806e129c0b68037094606ec88583b506c60cf2028c76715be2bf41eb8b4a806f0164351805105f600dca4f88bf0b2e166c34c90df2569014601b805900a2094ca5183f280a30ed401c803700520164033900b0b6a16e434c86930b3601440ec90df2772130c88581570ece3a44157903680a30a8486f80511322130a033c039006e00a40318067266a0fcc8974067845e0ed4031829106821a7434b869b0b66019c4c3837d03b2130c25c8157261e05440118767001e318c18d80a31215019e30b8986806f0ed403d85b50b66022c01b85df0d2e1afc3669201067a003c01c86db17c62cac130913720a60f2c827403780f6022c2d985b500520ed403182811dc2019c01c80f3157e06ac1d28193225e0d041a282dd0d2e4b5c36c86d702c605a48c08063007206ac0cc80370e021dcc80981c7015a3a2c0f081fb07a63a8a0fdc2631ca639cc80f8e6883c340f41318ed4806f018c01c81ab006e17dc16941ab867a13bca6090110ecd03ce18b85b5074a261a033c2fb00f616d401480668117016404580f304a5022e18b85b301162d341a0898706fa11aa045c5b50b660164351949f05f61b3496c8e2f186901ee2cb80290d3608eca628063173a19d48988b46805300a403d869b0d26166c37b94c50d461b8c02c8063282a2d1c2a8867b0826190c29282a1045e2a0203dc029076a096c01c85b300f609cca0b88df27820c54918864d29462d1c0c9867b035600d40fd407b805200e42d985b508760ed4031878b01161bdc8ef807a8117528c2da80631c2e39241a2829116b500a604582b50051022e35186e30d361a4c1a185010ded00a612d843b00b2093c2d980290c9a0caa014c5b3071e16d418b825b0876016435186e3174e093ca1c840f076a0a0477e88d90d7a237ca50815701161d141d1869f02d200a417982d305520ce428b87d30a962d1c1a28e7d1372396c14a8f011c963ae401e81e10e3e0da43a38fc725ca3e5a19cc33f12910b4e16983530a82264a169c0630cca0b4c0b842a9867207ac1548773047e164c7668ba886731dcc11f89e50696164c02d8ecd187d047e40a811f16f90c6e1eb8767070608fc62481df13cd07ee5508cf503f50b2ea4782ca854b245c1a9845684132e9c031935d04120b04779926c84134974031933324fe44c427e41c38b3209e443991fe831b0634659834b17f906360c68d610c122b120c6c1c3067651fc27682091ab22ff40558353143235cc0c642098c062b120e1c767038617fc6ac41c397fa070c6a886a306a624e450c41c383862ff41a992231431070e5fe87671a4213540e18d5906a22dcc00282c706a6286467e8e45044211cc0888a5f1abe07d49bb92fb1a95070e2ff8766806f4fb41c780630bee488c494834104120bcc34b86d722161314152803711261ae499c8593153a2bdc56381c315b5071e18d942500c60ce40e38c23084e19c41c78d6d2446442c6b282d886735094031910b252a14742a78ec70bee02b218dc063109247fc47a8b9c84b710e4031825a85a3166416842ab855600e202dc05b1952182454840718b2e3aec2ed405b80e2016c65242ab94be27aa038cbbd00e2329c09a89c08423167c8518fbd0c8e1a848ec933d22a227dc5a6831b0a6901c63068a9100e200e46554071a3b24cf419c84e50342180c651405b8bee2a42016c0630a1600b4084403780c6199453f8037150500b6944878b005a3b84108807100fa016c285806309de53041c7854300722b2c155876715162aec53b903b0b7e078a2a1c0390bee1d9a016c50b00c600b2108c5b90a1608446d183408a83018c3328037132d0aa65d5823f17f903360df82a9019a1d5c058450782d61b5a169c03714d101c6038878b1bc501f63c5805b00c6096ca5186a300fa1b043648bff26a20cd45108b5d1dad0a96031812f0cca00dc5584215807208520ecd0d1299e16e202dc05b00fb142c169407b8d8a1af43b386c90d8e0cf47528c63001e1bc403e807a837316d403190d11d1206e202dc05b0d2616d4285869704220d0202dc50b00c600b4a1c850700c60a941ce839f0d461bdc2a881d928ce16d42ce8fa500b5141e35188ff00c6142c28392ed005a0d0434b89748a6f463493c450b80c6082a283c0c30ca22812168c6a304f2002c28682d089ff136409744fd97ba49fa016c6c7062a526415a801113a215340c793710059043635187888003000408644fb800247c217ec00105f913a600086fc89c7000446344b380024bfa24dc0010df502c600080b089333ef493c847688e310dc59444518732089c18486850d0e16bc3f384708873018c94a81e908f9105e75284a0881b50bc3b3440b85760dba1ffc3951d9d0e260fa838887bb126c3c586030bd22b3a141c2c905050dfe9ea8c0886e348644544311a8460dd2169c06302110a4e52f803884b3528c03a8038848b1f5c3ff856703ba19bc162837480eb01d44df8970846b1814608422b895e2a020f6cad503da182c6bd41ed83da480c58f41ed95aa17dc6ba41bb8d964dba0d4c37306e2528c0f68be68347))))) (q (q (q (ReplayFast.packedGroup 6 0x463428690c881e300e452f89bf1649037e01c802502fd02f609886f2814b32441a58bd8805b135c27f4025804a1a2c49c80a500d200b434b92750ab50296012802d0d161a5c49c9275014900b63648039017a037c35e86c50ece02bc363802d0f9e17a463b81e31ab9037e35e80390d8a1d9c05e85e9184d02f606f80250d7a018c20a8b330179037e01286bd01be07ac59993a681bf1af401281c90d8e20a436287670d921a9c06f85930392049c5998666805b1af401694d7005a01a4a6c402d805a03c403482aa81e300940168b330d7a280a016c6bd0d8a00b43b38d3f0bd62aea016c5ff00d221b2012c02d00d2009402d834b005a1af401285ff00721b145f58bed0a1617b420a4025805a1b14078866501f6228c01680690bfe03ec4118025005a17fc07d80690d4e1b4c40887c50f661b1c0869185069603ca086c02d0bfe03ec1a986c7021a35248378a16821b00b42ff80fb0d4e00943698811021a1ecc597410d80d20d2c64840fb805a1a9c362802501e21b4c40887b30d8e03ec22585ed031903c601685ff00d200e401286c701e204a4086844b02b2142c3b2415980d21b1c225888e825301a401c94af0a1630245e2906f245d0436012802d0bfe03c41a586c900d21b1c5e480690f6611bc08a810d197e41bc4f9410d80d200e42858cc320de27e2078c6a7089a03c436988110f6603ee211846c81e3113403480390d8e1a9c36988110f661f1423680f101e61b1c349834b295e2fec32480fa81e732446588529162642ca078c0691045039600f8374815f162c2c98d94805b1af405780f3082a00b407280f1184d039635e80e514ed00b635e86c50ece29dc2f5802d184d03ce35e86c50ece02bc06fc5f114ed02be35e80af01e6037c56f40f3815e1af401280f306a6269c35e906f281a199435e86c7118a1a5c1a1817906a202d4a5e40f3815e1af407980af0d7a1b143b386c90d8e1a9c34b927520de20a408685f115e904363198593021a049e17a87f50fde4d0c2f88bba821b31846358eeb18a503ce06f8b08815f02bc35e80f31a8a142c35e8037286103ce05786bd0d8a1d9c01286c90d8e1a9c34b80f3190a35a417a844b021a36942c987f50d121fbc3dc846f24820d04837826d1af24c8468b410d8d7a1b24642897f05661b143b38df503620cf403a948481e702bc01680f18d8e0d1c01b40af8d7a02bc57386c50ece03c42f88d9681e31af40788353147214fc66c40f18d7a502a057c0af01e21af455d86c715960bd40128aaf0d7a1b143b3858b0d4e0bc2078c6bd01cb1b142f58766815f1af436287670d9217ac54540258d8a1b1c35e80af0ffa00943b380e50bca358a072c6bd0d8e115c01280e5118a0d445c584c716d1039672c80e51f260a449eb86c70d7a0a92072c6bd0d8e1b240128c590d8a1d9c07280f3045a094c1b080f081e7039435e86c70d92009462c86c50ece03c419e84a10361039635e9455004b1b1c35e845700d20092057c6c7015e00e42ff850b064d02be36386bd015e082c0ac40af8c1a02bc01b802c815f1b1c35e80f10d8a1d9c2f58d62814f27346a940a39c66095a00fd28900d2508ca51820103fa028c15a801f0b5a1bd40b4815b0f822f5445e8345068233ec19c9294803f007c051d4a303fa07d4100942301461a5c1a0864b2351028ea5186f713a212b2041c9410106028c16f93b28147020c35e877711aa528c77886f502fe0c8432b807501ca07e41198e8c810707f404194231c4d020e10086a3014e142c95590e30c9602bc73d40698c7a01a41da825880d318f472280f300d200442cc808321e501a631e8e4501e6028c37a86f729461a8c04180690686526487583030dc6149411c921281e7028c37a86f7294618f43518c5d01062ccc90a854513a201a48d4834321d6080c34e83030ff64f1c0a28df10dc5028e31e869701e6018c722810d0686028c23480170345043631e8b3301e718f401c850b0d8e1a5c1a18df31a99033e32c824329460fd472640a98a96062ca4a408381062c2ca5180a90dee152c5f393d7108e00e2041c0830b320c5c06780f323fe0fdc4c340f38b320c5c29b40cf863a020e0678209252a3914041834106720d12041c291010609d41888375015234240fe8cd0819f1a8c37194990a024fa437c821f261102b605692c300ce0cec19286d8815b019c031810900ce0db2051d18d068101ee248818d1aca1e8203bc4670432284c50f406780f61a8c3718067006e146c03b408ba446019a03dc599006d019e0e1803680a3033c2e185c1207100de014803700ce014403d80a30d36022a051c06329b901eea51807b0d36165c777407b8b6a0fcc07b4067a9460ed403390c3174e416a033c1d300c6154c03381d3076a018c5d38b47040a19e41f98c3080cf074c031855480a3018c014803700a2019c03d8e9329b901ee031857308822e72033c06329ba1a5c34d85b30bbe3b82028c03700520ed4885805100f60b240ec806701464cd414e833d096a0fcc8df85d90cf1028e0dd8029006e442c03d83b50592076403382a100720cf48de87671862318a03dd10b094605ac0dd80390ece318c1658d33186246a4164832280a3442c01b805100f6128c0dd854280f70144885802900b20ed4033833d1d2205d40bb822f13222afc011812680cf0164351807a80a3) (ReplayFast.packedGroup 6 0x2ec046860700c902360a08077198602349e24141828205262ff806482830dfc03bc0650bfe01dc0328607028229aa03bc1410006019403480770046303a0a0c35100ee0194090800300d22954011860716fd04fe00089388243019401c808d94be000a043c867082101de8548acd00ca01dc3038d6e80ef0ccc001406d807201960328d710c062b4a032cad30bc6000c52f80370c1235e2020c6310c721032001c00306a60d3c5e08355008230241da8c0f046a0ed460788b511aa0f546058a6a8083000c1a989d88007271c4f7804114520cec4e389ef000601045148065267a2892032c9df132a0cec093404186aa17fc5118067144e181c4ca4003938e27bc46a80051451000600080410cea064a000c001008201945b7800280cb51c4000400380020b24000806502be054c0b5807700da1b8435086a5036e021c001808d1bf6374c709819b1a02347a046c06d0d461a846c74003808237946f4828b0005021e00086a30d161a84352868f172a2da458a83971bde37ac264804b233612fc5bb407780ca0594000406d80ca00040b2807700da149c35280f30c621a8c04387130c0a00e42ff81410c8e3662043c4d11a3d01de032800102d6057c6f784d70d461a9430280390bfe17cc69e86471a7501b6032808700da00043528121005a057c6f7406d80da00043708111059206da036c0870d4a03cc03280010dc21a8c345868f005a01b40908e411c7e02348cc8e35025e05c40258297074e466c197802f097237bc202811500ed04860b58000811b1a9401686a31c7e46640978397166101b60368000810f019400086e102d61602036c0e90881019635081770d461a8435283a11c4a09343e786470071000600083e7000213143ad806d1b7900060328dc500020482032c6a30d4a01941ef8001074238d2000c001032601041bc86a10d4a128c27740658d461a941d081d880030004032875b07ce0722000c6a30d4a0e840328193010e02341ef81d90002109420e8e391c62212432393f0800305a46ff80411c420174332826b000238aa046c0650d461a941ef83a11c6d021e03286a30d4a0e841ef8e2480cb1b8434586a10d4a1a3c6e3808d1b5e01946e284bd091e347c6d694c1010e1602032c06502421a940c986a10d460e846de87cf077a475c851803880cb02346e388ef091636bc6dd81cb008236e40b481631b6236b406b8f830e861c148a280411b72064c332867502ea16ec323864f0baa36d403282a728d6399416a8db31b6e0a0493541218d461a941d081aa811b36ec37086a10d4a055c0a781491b8a16046d68d1f09165302043c15b1b7501b61ed83df1b890196020826304c236e2020c065027e1a8c35084770a7a0104323803918c9019635186a108ee01b404686a30d1a1a2c35085db2692475c31480650a7a00e402082331b1e36ca032c0e700e6006c032406d83c2349c04686a30d1a1a2c03680ef21ba0ef40178443008219c42ed82bb22fa2754585812080db01b409f86a30d4214f402085bc80db1a8c35081bb0d4a0234350806d0d460e8449f84ef0466071c0438dc91b1e1d840d186e103ee0be491d41e183c20f4c1f28e3a83c31a8c35081e10a79076603681aa827f1a8c1408233027d07261ef8e34835706ac2168dbe83570f141e98dbc827f06ac140813f038f1a8c350853d0392126401c8d8f1ba638441648590827f0a0404686a30d42071c0ba853d093219c401c93491b1e480458d813e838f1a8c350847701de0ae41768671011a1a3434593490bb6475c10b92f083570a0435186a103560ae40ec80ef038e0bb40f0c671269211da0ecc2810356072604686a30d1a1a2c350853d08ee1124a49895d04e1071e15c8d27011a43748eb880b077a00bc9ab90a304fd06ae35186a5074206ac046868d0392071c8eb862f0d461a8435280390f9d07261e183c705021b8435186a10d4a1f3c3b081c9050e384c46d8db283931b8470f88db1b6d071e70782871c3906ae70682871c35048619a81ab27262f9a046c121011a0cd409086a30d4200140d581bb808214f20d5c6a30d4208cc137412183261a8c020823302ea1a2c35081211c16363c6948038824305d42eb80390d460104119868d0d161a843528d8f0242384433885db22fa1914a75813f9b660f7c706412187ca0f846d9816b1c25023604681210082064a090c6a1067a1a8c35282331c16363c3d5822901e60a341ab8e22811b02344d482ee811b1a4404682bb12390236185848b0d46064c02089d5231208cc88282e921424824063813f234204846d58db31b6236bc6e1803f04ba07940de842f1baa0232090c1930082275488290a1241204fc0d191890dc2048470183e31c0a058c3b4855a82431a8c11989d50d4a048470883d907423832090c68f220a27548d090a10d461a2c35086a51b1e07940168951180a04840b18e3f097e0f648cd8e3483471a8c3528e291b760f641d08e2483271a840bbc6a30a7905d635186a108ed001e0039316818b165c35f839d018a3a7a080c52b020105663f78129889a1ce2093c5bb0561043652f84208203113498840fb88e205c2079c03901be01a4368821d01e6037c034802506020b442ad40f380d2037c2cc92790b660e1c2ad40f186021d3a06fc06901be03c43688101007200942cc86a3242649e418b8da31a9a)) (q (ReplayFast.packedGroup 6 0xa1e0028ec4850b0014737427f800a3732138c005175909be00287ce84d700144144263800a0c1205ac00501690986002828484b70014a2a4259800a513a12bc005275d093600293dc848b00144654243800a214a11cc005130908d60028d68845300146ab421f800a300a10ec005199d08660028cf6842f0014629420d800a2f82105c00519fd08260028c98840b001468b4203800a341a100c005133d07fe0028a0683fb001451841fb800a291a0fcc005179907de0028bb883db00145f941e9800a339a0f2c0051891078e0028ade83c3001457e41dd800a2da20ecc0051741072e0028b8a839300145d141c7800a36220e2c00519dd06ee0028da8836f001468c41b5800a35aa0d9c0051b1506ae0028c88834700146a3419b800a30f20c9c005190906260028a4882f70014557413b800a2972098c00514ed045e0028aa08207001450e40f3800a279a078c005142103660028d44819b00140788003019a369c06c813f1b0e35dc68a842f1706350c88a8d67099a52f40bc838881e307ac00284e7274d03660028a371485033600281eb019a4e9a06bc6c926a24bf43c582fb068600a4032904b03d204c40c740cd827e001427380031b0e34549118d43004a1bdc2938b8280d32d343cd8252807314ac097402d81ae0332009d2070b3e3a3c52d82790016004c16680f10a0a0192009ce4317cd0036046800b0206002c13c8116800b182c0028013001a0a3a009c00d00d2226a006c0390026297c00284f701e63fac016400580260034002831d00710016009800d000a00e4001852b0f1e18c426c8712801b001400684d5224e204440788170f661f1485c87db0276000c2959185104e4c5c9db8d9d2806258c4108741038a107c20082b701b2217c058413b8026391420d817b08e900360098e45083600344c4817b0276000a0bdc51d031205ea006c41b0276000c52980131c8a1b940028559005a115477382fb0d9e00342c1413b800a136489388170fb6004c2ac852b1b3a512c22f946d1549004e00985ff02762ba4034873e8277064c00285ff224e205c3ed819b000614740c481ab0aca068c0ee8a99068a06cc8c7813a8357149c296905d1585068e0cd80030326449c40790b90bfe419c4388a848337064c89388170fb6203c85c88110f8a1ecc2ff8aa910d600142958d9d2806258c4108429086a06fc15b80b10e82209c9118ab4832700142ff84d5099e2ad488a8ac2802717fc009417b836a4782002c0050bfe064c537817102f62ccc2c1417b8bfe05ec53741938bfe064c56b813f0025064e1a8817b0b062ccc52b417b805a070c01c417789ce000a0abcc210696334a095c3c507a63a741308eaa819f3214640916718a502a66138eff015204fc0ab40a9984e33640958969019e02a400f8e56819f033c6bf817712d201d46cb8d0b003e10cc1ba82e105b62b9c2f887670d8a090c37a8527141a18c412287c51c7905de09582e301c9055e6cd8d7f02ae342c273800324462e0c69f4175a6ee000a0adc18504f2100c005862d02f6167c86741578ab2149c29684bb20ba3572067c0cf0ece007c92e8d970be22b9a0a7c6030bd22bc20a1d47f0ab502f60ff80a3977e02f465a80a3028602b46588c8b06a627b4273813f2446000c657805b07da0e645198cbb0a564a1458684c523b2063205ec0a3028602b46588b0f191608440c6858b177e0d4c4f684e7027e02f413c9223000621846578cbb00b614ac35883990b4a18c437488250fc20ab42d74143828632c465b85fd1525050e65b8b0f014623ac06285ef031903162cb900b2696016418b8143018a47bc1cd40a3977e32e42ff835119622cd45df8cb906a60a4c4f640018002028a07fc00101fd052600088b082830004691413180020bfa090c0010419045e000850c81f300048cb40df80021852052c00124510236000869e810f0e4c97c402d805a00e2036c001027212dc38d406580021b8a016c02d00ca01b4043948f073a16c45b59275231a50e41fc40879b9e00b2036c02d073e373a032ce45005b17fc0168065244627fa032c02d0da203cc01c886d043a270c26b813100ca000c40887b306920292032d12718f100b658580650bfe0234016806d09b22cc2036c0690bfe4e642ff828106ca0d4c89388170fb620443d2877f0ec208844f18a2d14024f4c21785a30ad204446ce852f0a5a000c50b89cb141e368408b8086805b17fc034802d00d902ce0c4800280db182c574402d811a488c0168001011a449c40790b910221ecc2ff8d2d00da4dcc68180f90692000a046c0011272000403285ff00d24e2c281800327321aa40468a0f0e1e2802046c35300c901b600082e30fe64dcc00140658bfe182c537400380ca02cc0368003015a330c3048a9480070194059806d00060234213835d197a10bc646408d816601b465f806d01662a54032808d00b6442c06f408d80da02cc03284eb23b2023206fc001016601b465683dd03da000c64e8939197902ee24a90748167000c26e8064811b17ac660406d869601940368c09015a303c3048a6a80ef45d493e88a880db180c0594065800601b40f680652446037a036c0770292000c03686e5011a0a040119318811b052403b80bb27aa048404640bb811a052403280390006297c604408d82921b94036800300462dea036c06d00ee) (q (ReplayFast.packedGroup 6 0x7b608e8284817f04442448669017d074684184f31fa5073e9618dda837f17f4156419b882a0d4c09f81fa8333071c8598234831f0d4c8fc402781d6009a0c5c7a92801061e0548603023a00da0bfc4cd1df505960b2817d8bd217dc5424165950e180c63a41538ee6053e2f785f7056504c612c81b30a5206d2044c44d011104ae2788552824713c41fe40038a22000a090c5130005042e28a8002820b062c001410187ee000a07fc54b000503be2a4800281db118400140db8a3a000a06bc51b0005035628c80028193116c00140c78d663aa2057c34b062502ae02984b0814b481c0e7405f80be13ea04ec0011739021e2dd82f681031b940644067a98a036a005c6090261001e03384150016001a03ecfaf0fae1f543d9867e80cf4b2c03381310c12105203dc5930d62061c1f6844d0fde4e8495b40758be20fcc14b40638002008a01bc0dd0275001e08e824d023a07e4000819b027e05c409181ed00c628540018007068a0d040bc82fb164607da003c063142a000c000811d03f204fc09181ed02e2033401b80a90b1a066c136800703ee1ad41ab810128be1842003c063142a000c000811d03f204fc09181ed02e2033401b80a90b1a066c9b48179000e0832031c13f095e033401b80a90b1a00040cd83e907f606641c683850a4e25545868343068a4da414b869724c207dca0e86b51a9d002e12282790016105408e824d14363ddc1a2862103022d1c590807c801704c400580458be20a5a005c2790cca091403d824d00ea066c020827b03ee1ad402280030b3e002c1f48063104a1ba42938533043e0d143659411276a439c261407b94be4b2a031c665048a018c0cd89bf00ea0a5c12685e514be02a2031c7c5008a000c13c806302e24a640bc834480c71e949c581ed010e0832022c31d1cd500ee10281b70a5a172440d82950c6241fc0664029805201ec01d88cd00f62d0c0228b030ce218c4074910b015a109c0008063098a05ac27691bd1f7e17a40408ae91df62b5a040c5f70bd22b0a031c0450bee00ec01480630512120a031c0e90dbe057c89b86d70d2a1214349869700f600a400094c50686019411d80630a4a062c082407da9360412031c0810302377c008404581d22d0c03d8063008a1b5c34b803b005219d40be8340808b0744074816b00e62f4c022407ba3b205ac99e4063807600a4466403ba8fe05ac0b38372805300a4055816b28fd00a6885802901d20294220402981d21b7c0af91370dae1a542428b4323b250940e88065015a00040b28153237a0b2414181db0ce20b4422084270ada27ec1448003005201ec01d8063189e17a4393406380c601f41f6809d0f7a055a03ecaeb0c063632031cdf910c60ecc1f6853306320c3c520403b989606346fc83ed158e180c6ad4029856a00ec014818c807700ec299814f147500ee4318a3d146a1ef401d40298bee264a000c00101aa0194169867b168e00a428d854b056100a606a82d3000219ec5a3941700ca1e2c03e80ff005211e41de824a8053000406a82d30ce619ec5a3941700c611f417286312316346c014927f0f16009406386f705e639241a2826d01ae03b203ec06301aa0b4c00086730cf62d1ca0b847d05ca18c48c58d1b005249fc3c580ef004a031c37b807d05e6392436c8345019a09b405740ef81aa000433d878b00c60b4c5a3941708fa105c172927f1a36488ca5f83fd1c32533410a40d581de018c00086bd1a36035207fc78b1a55035e36b86d901ae09cc15b40ef80c6000468d8109000219ec1ac8d1b29321bdc17394a31c91035ea5f83a0818f1bdca0a8bd480fb141c19e40018f16018c063800101ae1b24360807d05f620349a8834300224bf408585090241035e063878b01ae0d6412a40d7857e031a000c0c70876000434a86c901fd0006000843b018e1e2c0bf86f501ae19c485a89230535000621d8065018e1e2c031851d24460004a0b930316310006012847d000103b606680af852e02a405782c704d61022063c0c700c644c2063c0631de61e2c03194a3058203bc0c78281005201945938b5b018e03b407180e908ee1e2c35e86d70db247ec96a812b06f60ae416f8501021504ae35e86d70f1647ec96a80630dca19942738c6725a63434611812b094e06fc22e82cb1cfe0b320dfc1bf07750ae615c876e85bf0b7c1d0816319e10b7e23d847919e103be8578a7301de30da160c01f157a0dd20c7c0630211042e0c78d5502160b02169c71100524cda168c40f07f90b361e98f9e85973aac1e28eac858316a404642b7877a0ada15ccef5025704ac73b42b782d6092a15ac98f0c062802155c2ab03b90ac601286f680c72b0403180a90bd21e2c14b42af9cea4d142c3426fa84e01920f8c34b0389047608e813f26660b8c93f8fd5250e10f416091a903e20dd208ec2e30cf603ac1da826f01520b8c15780cd0b1a3f5408e8b5b0c6209b40718619075625ca075d38b01d50abe1da83d083d3163413693208247488c1b2824c819f03341ca87150006115409140cd819a1c640f44005800a033a054c0050151037600280dc8083001402042ad800a2f3a057c005015d0aae00289b481ab001406a4079800a01e204fc005013d0aa600284aa854b00145774297800a1d9a14ac0051a210a4e0028ea68523001467d428f800a33aa145c0050701) (ReplayFast.packedGroup 6 0x35c26f801d26624c94229841316c2053c09c82970d9612f409580b703a6106201ac4df0b6a15ec6eb401f80c60a1200ec03b1c12137c1cf8abf000200ec998926f01ae01fc2d881b9003e1b2c00e812b03a63a0200ec03b26622afc93780d700fe114c25e84b9003a01b200fc03b24de4cc455f80d7264a01fc2d881b900c6437c00f816f02e6130401a81d31d6619ea00fc03b26622afc1cf926f01ae01fc2d881390106523c00f40838002027477988f50cc619d203fc001201616d486f8539277204f4095403b8076019203dc35303f500ee23f803b0b6e0b5c34d859d298a229201dc03b01fa11fc02985b30d36531460f403b88f611fc29c85b2804b00941424031804a00ec2cc8003294605dc93c8317006208c201dc00301bd00c6015802f0b4e007a012c009000604fc0088edb07dd008e1a8800c803f00c413e88790c5d003609f800300220034213801f0046112414b40238006001400f8023015217ac09d401f801a000c05a400d800629440018005039205dc91181dd03960034054802303b2007c2958b6d0ac60e3c04b401f8006488c49d400d8006072c0bb8005039214ac91181dd073224ec5b6400582ee00341f49223004a0014001813f0022096c37a86f713460194a51808301ca007c311803b06860d6c04681a50132482408c849f02dd00ee001803b1b4639aa00fd4470c5d00360019223003e003414b813f004a000412d86f516a618c43e480e50e1a0b1401d866f016a17c406e403b8002085200fc44d05550036001813f12820042004c00304b5001600194df04b5000e001800500121bdc91180248013000c07282db05c204fca518001003e28349118290800b007c0548003000e00040df4003827e05dc00284e1000a000c00f80a9019a002408e8007244600341f68208801b001c1a2826d26d2163403d925503ca056402d4009819a00240028003038e00349b48192801b14ac00f80a90b1a1ad49cf803a8013000c002801f015200240668635001a080c1f69469112e08a43f791150fc61ed413f812f1cea0fc41838006801b033400f80a90b1a14ac8b3834504da0fac9b4821680131384002c00503c6007c03f8005038e17f4054400580fe05e4001801f01520024003800d019a1634066852b000a1ad417a803b22ce18d45da8391104a082c3e2911525de086201dc20507da486c063844d046a445406c400d800e0024001852b030205e413c8a1b1eee0fa431892990f960d2c41586e901961ad414b81e5115e0292004c01f0152003400487c90fe200ec3e287d7000601fc2958007051e0d2c08f8fae80774b3413d81e88013003403f817900064a6400483e902b60332006c0030a5601fc0bc800d222a082c01d917b222d003603f81790006007c05482fb0a56086497787c90f961fc441582950d9a0224066859f0019022610292cf048d01fe0bc811d04be0474001801f015201ec10e807f019a163400487c70f921fc4990826d0682001c91182fb051604a40f2407f8a5604d450d8f771fd60a5c1f4863101964f2494c400987da4a649ef94ef045244540974003814e022c04a808901de08e49f780db18d21d7c03f800926d2042c00193f10cbe0fec01785a1283e537203fc0c900fe000a04ac089036e044c00f80a9012a03342c683ed26d206ac00382f5019e44540d18293089a50043d387e30f6a447c73a40cf826206d415489b6812b1384044c0ef003e0604059808904f2167c052862f012a21e474781da811302cc0bc81b7037606cc00f80a9019a022488a80cf036902260db81a305260222077c01f0f2a029e08e808b838a01ee1a58006803f297c0458007003e01eca51826b014e488c0f88007019a03bc14b826300720822077c0070412033414583ed07e604c4147867d0b0d029e135801f011601eca518a5f019a001c104819b0696071408b946900ea028a03dc07b04d501fe0778c1880f7488c09f808b003e297c03d86930b6609c4066838f014e1b2c10f407b80fe297c045801f0b76098c09f80cd02f600e40dd85f103c100e61f6807b00722c3203fc29729be048c03f4113837610cc0d940a78282081410181b7014e044c105414184c20fb4a0087a30f86066427a82590366068c5aa81b4824708bc116859703ea2b642d98597240a05042ef407fa0160a5a00fc0652446036c012801f0ded019e0e8907c803f022c03f801f071e149c09f800714be0334911820907da0a3c14592170f920a1c3d487f8803f297c91180e5003e0094a518be700ce08ec7a4407f8116297c03f922301ca007ca51820d17ce0af411d84f8812f4d2c14b407f94be033412f83ed1dda048c09f808b032a01fc04b8095088a09c484d8393051611647d8419584be297c091813f000e0334045819503dd097e0038209869608220f7c3ed03dd0656776813f011652d419e825f05f64da497e84f9030a065404c425f867a4bf41b1809883df3bb420381ef260211149a5825120a203a40078eb504be0ab2135c0db2529048605980db024109160548245066a4b241a9931523f1091696480a9037f06fc14740d581aa01920bdc2050be205ea11dc1d706ea18fc1a2421f829e0a5a10ac1d906a21052106c0250de907a60f480cc83f347e405441f789361c7a05fc13f017e4b1404f81f70c120a920fbc13f258a07b204fc09f0401)))) (q (q (ReplayFast.packedGroup 6 0x52dc00f40958502403c0468eb704d2024e001808b09d601b2046c02b011605540b0816716923e8c7b68fef1a4a4922045c0030dba000c045930f0779022e83a83cf2101021e2969082810b01bc304802b11050206272800280f700ac939406f805607ca02ac02b198900ee2ad802b80060cec001931500764164037849700de00ac98a803b0996000c03d806f001a020498a803b28fe131402a8085257e4b9c056808b1342266c77182b280ab000c03d80550d7601bc0068081262a00eca3f84c50f621eec1a989a1133614b41d98ff080f7000c037808c80ab000c03792c500aa23545414055800601ec037800d01024c5401d947f098a00ac02a8a7d151a2a1c4c584870a5a0ecc87f92e6810b000c01d947f098a021a03dc00300de416446a8a7e80df000c962905900aa0214037809318b501be001806f001e0154962800d262a00ec03d89e0810b000c03792c520b2003498a803b0362063403d8a2e80df000c02a806f001a51fc7528ed3010a059c0ae80d08127000c82c800d00f6063402a8127000600ec82c9315092501ee304800300aa01bc04980ad001a0a6404a800320b200340409315007651fc26292bf08961ec43dd8097190e31ec03d852d2251025e1a9809680df06a40374097836228fa04ac00d005635040938c5680df00ec02a806f022a0d44006802b16c6049c58e406f8006024c962905901024c5401d947f098a025404b8351135626ec03789ae812f000c05693150a1d02560069315288200ea049d3150076180c0d4819e811b4c5401d92c51ca1022e05f803b00560acc21b85ce81133dac72f4087a1de4b9c1cb8998810b102c12a408191be000a03dc6b10d660632036c3a1049241b202ac8d50005013686f81e680830b245cf403b80060cec01d80ad267a00d201dc003258a05c419d802b0742013402a803b08e210fc836403b8006013401583a1258a05c419d803b000201045e88be517ea10bc296906d29c241c2020c00306764cf4000804d258a05c401d947f098a180c020405580060cec537933d0bd229c2026c02b00970ffc0964047886e14a49b640458006000477881c1001d01065fd8c2118522e04764403ba0b2000a01bc5fb0c1229ba01ac14f185a18245384031886e158a015d2c3000500961ef83c51da1008e21b8aa6803f0efc0f3401d84f209bc1a2401784aa094c061802b0289003699e8002801708fc03d40098102021c57840078006002c1d0400580061b5c34a801f000a002400680ad0d7e148c28f801d28fe0ef48f68023046e001c6ed80168047000c01494d10b990036291800c8043331c54b85eb1991007e00185230285005e0068009000a005c2b094810cf5005e00182a10dd60034056800908fe147c00e8b51299e05bc00391310289003600191d9000651fc0a9400992ee12149b280050012003402688f50661004e36f8002801b000c005c0ad087d00260018485003a1b7c36b86bf02be1272002c009090a011c002400980061204291851f002e007423f804b0012073c89886d70d8637b2004c04b003a001e00186d70d7e1272002c003003601548ec8e8280070024001800b2716001400380310016007400f8013004241fc318800d06a600ec0c440218042001200fc00b01d6009400580eb003d004e009811d043d008608e8007001a0d4c03640138026002ca3682848027061c9d9400b8026002c0424013804202240428353000601b40e18037004202140448353000601b40118009006a027c0098044806f0084042808906a6000c0368023006a028405485fd013d00d60018009004200dc011835301e602240fe8243010a1994036818904f2010404582e10402011483f8d1d006a0d1414f8179020a0884789877d27a5022e0108085011201b401182790cca00d414e4089800602240048021010a199410f80bf00460d4c0788243031203cc10082f503fe0c2405480d503860334a3483f302050226004803700410216018800903da003620a835306a200340fd4083a536018c9df810a80130024126402789a61dc200ac18b0f6d000e001800580620a12001c005019a001c013835300060edc07282db05c2528c00081fb03fe040c10081830dee1bd429386312352075c07f834504da0c7a002c005000e005412b407f8726134c8c24015802a069a033c0670ed60f3483c8fd109e641ca03dc18d0a66364203cc3d307963ada03ac6090bf6123201bc8d504f601e403a88d5006d01e614088d5001a09ec966827726d20cd498680791bba2e241948137270e00dc06b863f015604940a3925f132101e619a88d5023a4b3413a827b1cba098c32d8281001a4c34194800f026e00dc31f8e7906de3dc40a68133013d01d601386cd259a18fc001827726d20bec08e8613066a0cb409b938700ea08bc1224075932203b40a4406d8006009c08e8079031200ec0018027023a07e4001824300ea0802031c3fb021500de013811d000e000c03d8027000e047400180372016063c054403b83fa040c21b817e806f17bc14b403584f2286c1a28085006a00dc082809b003621e201bc2791eee0294409403584f20d041818345143602dc049938702022daa013c003049900860118284803b4c9400e80a90c0600dc992801d004e14f200ec03500420074992814f052e368c3404021a94600ec704839d0042) (ReplayFast.packedGroup 6 0x52c0aa810500f237dc0568001010e06bc0268ef9006600b4338842718c60b645708397156d0136001801302a2052c0ba4033802602040118001020a3be400192d702a2052c0aa800d1bee02b40d7802d01c62d6a016c1e70952019a011c0130102000c00981050046111c0a2810725ae0d0a011c00d077a084c00181550025008621b842f01a5007e059806280330d3c03280db1389000e006800300f6051c00c801f008202b40c88281244601941d082491d6200840d6895b1e490086758819112b605b407c8f24803f051c0018019015a007c01082331d1e2cac056819705ca11040264021828e000c00c80ad1d22007e12a82531de600bc8f6804c803310fc00f802300d2003a001c01300f2051c03d808102c2059c05280ad0742000c09780190172039c12a800f01220e5c0bd80208033004c03c814700f602040b08167014a0b2405683a1000604bc0c891bd00e600640198253001e02441cb8fa11fd23c9480681bd171a45b2001c003003e0004217802d00e6006c1df8003003e00040ba8ef9031604e402a9079078241c2016c01f085e10ac0c880b901ce15cc12a83bd1fca062c007813900c205d402a802d1fe5029605280b901d2095400f800f004705cc0c08023086e118c68241818566343c11f8c5082e710bc21884db0565029616481af030201cc00c8253237a0b240d780a51f7e008c15940a5814a2d64137407b80f602b4055c1130c12021a03dc00d010e045c2f58136808b276c0b9817117662eac4de80ab176217940ef8045224601ea0b9c353069603f20b2c00f02ca08fc0b98875019105ce1a58172831f221c054418ba0be0f0483041898696027a0c3c1eb069603ba0c1c17102ff0d2c0494023804610fc00f417ba0be41341b48fe882e7016c08a80f080ab14a42998054810f021c52580c282df17bc555415f80b6055e1cb839301a10336612802b86960332010c02b004100a60158156800700a4001415d9582000a062c0c50005056e015886c815f00ac05741598422000a0a9c60f000502b60568002829b06840014149a006000a0a3d2c10005050e01583a882830674001413d9d3e000a09dc02b1db104e60158c4a826f00ac3b7413592ae000a099c02b296904c6015896c821300ac084412d80561d92095c02b103d04a601589c2824f00ac466412580562242091c02b1bcd047e4028002823b0e6c001411b805609ca08cc02b2465045e0158772822700ac9ca410f91b2000a085d1d900050416276800282071afc00141018056326a07fc02b14f503f601589d681ef00ac4f840f580563322079c02b19a903c601589f481df00ac66e40ed805627f2075c02b1531039601588d0814700ac05140e1805623e202dc02b00b5037e0158c8e81bb00ac64a40d9805627a206bc02b151d03560158c9281a700ac64b40d180563242067c02b134903360158cd6819700ac66340c980562f1a063c02b1795030e0158a62818300ac5e240bf8056332a05ec02b19c902ee0158a9c816f00ac66940b58056337a058c02b188902ae0158ba4815300ac62140a78056311a052c02b05d502860158a96813f00ac54d409d80562cea04dc02b167902660158b38812f00ac5a0409580563102049c02b1999023e0158cda811b00ac674408b8056338a043c02b069614ea03cc4eb000501d6885800280db00ac3958a6280bf26b4115405d8c2202ca021c02b00b60d5c5d4403f8a522db201ec02b0e01007e001808b09ca00341de907500f2000c04584e500ba010c00683bd20ea02b4007806102aa05841648167010e3e8c7b68f29011e3fbc82980f5007a06f4153801f00be0eb41d784e2803f000c04581551f46059c7f781611eda0b24794801f00920174272800d001e081c11882812492090411e803f0319017e27483b100bd010e001805d001e018400f808b09ca13ac8fa8e8f046641b486e828120ea079c1bb815502c20b240b380491f463db47948fef046e03d40218eb9040e07da02ec003003e03040458eb701ee01ac400905301a616ec02e820f09da139412780c305460b0c83291090aaa42148418c3b084a073417e806f01620b3c1af406b9686000a00fc003003e02b4035806d20a6021c2328075001d021e01582eb05020b240468f2880eb000c015801f267a02b4036905305d60aec98680e080db01ac133900e80d7000c015808b09ca02f4001933d007f00ac3808003011613941d983bd20e9007e00f803f008300ac44d403f800600ac807801f007e3adc04584ed04ba1394232810f04ca003c82982bb05d60ba40008573010e0a3201fc0030056022c27684e509d605540b082c902ce3e8c7b68fef01ea089402083a100da043c01f853123ae02ec841403fa0da3ca483e84070236088ca3e401fa01e022c140801f20a600fc794806b1d6e05540b081671f463db47f781bd06d622ea035c265012500fe14082c91d6e099401f82b30006022c27684e511be01d201fc0031d6e086c38e870504ca034c332933d00d60b5482382a7261a003a00fc0030116139401f8f290592024c232800f0576019499e825106f600bc00f403f80060a04807808b09ca00fc04a933d05ca0b7404b815502c2059ca6780731f463db47f7906d0032006c07a8eb904a20efc38f800f20ea0ddc25940978006022c27284eb012611940078251005e)) (q (ReplayFast.packedGroup 6 0x4400d8087003e004c32d8ea500b208bc014859b0b6633b400391ef00a2062200fc0110081006e008801300360434020401b803a004c11982791eee433c1e483408023001400d806b003a00440068e8f0056005c01680210be20d2c08b805b016203d435a800e8037004400e800d046600840168631004e18d47bb8186802300740068233002e0084016834b002218c431a907f0bfa03ca008c02b002e00841a5800d002217f40654011800a005c00e802d004200441a5805b0d6a0034747801f001f003c05981790a564f2498b4011802e0d2c035800d004217f4054400d800a006c01281030056005c016806b06a20d2c02d800d0022484c0388075071e18c4017c33701450046015801700220d4c067401b800a00ac00b802d0042004c00d802f06a20d2c2f8805b013603d408680ef06a603c401c80d522ce036c041402f805e00d200dc06b006600dc01d8131000a01ac072802b012a016c00b802d00420074117835301fa017c9df801b09a600c201dc34b002d00de0198035802e01ac1a580b0806700140158017005a008400e806b00260d5c1a8805b005e050c04d80e1021a08bc077863506a603c402f93bf01aa006c269839300f900be2f880208057019429081490206008408b85f1010d005e00b81710292040c01a40178042005c01d80870be2045c00f8025803a01ac9a5811d02660df41f9813c803f17f409b40178ab2007400b823322764c7c084921300ae017a00bc02d004201ac00994a3002e01b4012801f02f202cc98b852b0f9620ac9cd802f006e1ba435a942907e617f45d8401f80260074035800f068a0d0c2708e8f0b362d3434b8b570069005e002802d00420074035801714c22ea42f88bb3006e00ac007801f1d1d00ae0bc80b3262e14ac3e5882b0ddd005e00294a3004200740168017001e061401c8b6102b617f4533400fa1d6003a00bc01d1d1e007c01a400f8052014c027804900ae06bc00780171d0500a6a518a80804301ac019802102e200ac014403982f20172015c00500d600cc5db802d018e0d5c5f88125005601dc5ef4033800a04ac019812500560acc1a580930292040c2f580b4806701d4016801d024a00ac14082210696028c069839906e20cdc31880328057033400e801f0056053c616402b803a007c1a5814f0169007e002822f00d64d2c8f7811c803b0014021803d0226049400e802d005630940f58bdf201616d45998c2d1d421a642cd801e80570014021803d0226049400e802d00560d2c80585b5166602f406980b50d32166c013801f8072036c00f4043800a00f40898125003a0acc095802d00d6010c113834b014e02f435a82f50b1a034c2f584511cea02d408887df001e1c1c0ba4043800a00f401680c7056601ac5db85eb185a040c0a4818306ae04ac5ef8077005100f6304803c807f2e1c03a80a2807b001401680870bf600fc1a580eb24f22ccc05d80d7007a028201fc00514de49e459981eb14ca05c401ed16701b602cc04140378c6218d40ea402f97660d5c064402d80260212012c00500862fd2011c0050095008609f81128037149c2958120802700843048005021e01d4009801b004200dc262815d02460d2c21b80a300b604ec01f40218566006c010860318490086002812b0046006c009810f098a05740bf8529004a0d2c0108b6c804b0e5c015402380ea04b200dc005007a00940098075021e131403580230146016c02285290d76006c9fb83b3029a02d2011c005007a00940098075021e13140ae834b01f62fc4600803f0037057421f8025021e008c03a838f0726092c48a83bd21ba00bc00d802c807b00940ae8182804b1824002803d002601d408784c502ba01ac01280a30142011c0a0809e804b00140ae8013007a043c00b802300ea1314035843f19da05041de8e87004a46143db87b30e1a1f5c0b7812306d6047a01ec00500b618241864013821e005c0098175015500b627c80c50461001603280790009008601080df0862024a014c0031801006601686310052042c0a985d70006131403c804d00aa0d5c1a58171007a2f941cb877100310156051805b072e112c87787b90f66015430180c280ab4f642c6844f017d01360148153021601e4001802d0c62013406580a300b6443c0ab8b86809b042c2628357069605c45fd803da21e0e2a014c0270052009c01e804d005a009c318811700ca3ddc09f922301b601541ab834b03d62f6c0b883b917d9015606480ef01aa03d402d82270a560aba026c027024d00b60c7802d0c0603fa016c6031545009e035802d015a009c0be402d80d6009c31c935f0059011603580a6804f009c016c02d0c72031c05680c10bd6030a013c34d005a18ec31c863106ae07ac0578f77024a02b4032813f244604a408c80db02e22c141cc8026805b17a40164033817a3ddc04b402d86a218ec31c8631069616ec372802d015a02f40868096805b03cc7bb809c8007046c001402382d6000a00bc1690005004e0b18002801f000c0b4810a801b0d4404c400b869603aa001c1350046003400180130102005c0aa814b00f237dc056802d001602240bb8164801700b4011800d0006004c0408017001e4b5c0a8814b02aa041403c80ad00023be401981af02ca3dbc005804480673a44a3b8b2a805b008c00680030026020400b92d702a2) (q (ReplayFast.packedGroup 4 0xe5c0008003000e002400684d3085e03540ac80dd06a60364002805b02ee035c1138366801b180c0504009800a002c02d83970002000c00480f501be042c0ac84c5017e003407b8177002a4612006c00500b6045422880a080130014005805b072e0024006800500b600fc080400d80060d4c002805b072e00340ac800f02ee00fc076400f800a016c269807f0f6e1ea4a00800f01190036002805b0002022c5c380750319002e0058009011d002e00080b7000a01ac02d80070032054c03a815f005e032a000c00d002617a4005800500b6001c0008177011e04fc06580d102be134c217800e801b005c005c0ad001a002a00bc5e9026d004e1a58002801717a40018007015a002a001c003002604fc04340138006001c04380050006299c0b884d3000201bc0568a6f072e05dc2958b6d085e2992008c0ad000d000e00385f70c0602b46108103000230a40358149003205c40028603000e00046148beb00062fec0118336801f14ac5b640098002004a003c011010e001c008802b002e00b4010801d00120d2c02080251d1e007c318863520fe02ea004c017002201ac1a580fe800f0014008802b002e00b400e806b0026006c0048087000e3a3c00f8a83150e29f4358800e803f001435a834b00b6003c0504007800a01ac00e80170056) (ReplayFast.packedGroup 0 0x1100060d2c002813f02a60004001835301e10016002800b00b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32463 : (runProg 6 (evenMask 217) (s32463,get4 s32463 0) p32463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h90 h93 h95 h100 h102 h103 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,Z7469,(R u1 Z4 1)⟩,⟨(R u76 Z803 76),(R Z5006 u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1925,(R Z5387 u90 90),Z1925,Z1925⟩,⟨(R u52 Z2681 52),Z6322,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4211 u102 102),(R Z7759 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z5094 u84 84),Z1076,Z1076⟩,⟨Z2183,Z5504,Z2183,Z2183⟩,⟨(R u57 Z2941 57),(R Z6783 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4467,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5195 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2325,(R Z5724 u102 102),Z2325,Z2325⟩,⟨Z3323,Z6919,Z3323,Z3323⟩⟩,⟨⟨(R u93 Z628 93),Z4727,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1694 65),Z5290,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u128 128),Z5844,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3568,Z7153,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,(R (R Z7588 u28 28) u95 95),(R u65 Z26 65)⟩,⟨Z864,Z5029,Z864,Z864⟩,⟨(R u7 Z1995 7),(R Z5403 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2757,Z6502,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4271 u90 90) u102 102),Z7814,(R u7 Z304 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5125 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2217,Z5610,Z2217,Z2217⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6813,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4559,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1376,Z5214,Z1376,Z1376⟩,⟨(R u126 Z2390 126),Z5756,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z6986,Z3373,Z3373⟩⟩,⟨⟨Z680,(R Z4920 u84 84),Z680,Z680⟩,⟨(R (R Z1759 u100 100) u102 102),Z5310,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u121 Z2547 121),Z5867,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z7249 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4094,Z7626,(R u1 Z42 1)⟩,⟨Z932,Z5049,Z932,Z932⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z5436,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2848,Z6690,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z328 71),(R Z4300 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z5158 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2240,Z5627,Z2240,Z2240⟩,⟨(R u121 Z3047 121),(R Z6849 u95 95),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z531,Z4618,Z531,Z531⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z5244,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2433,Z5780,Z2433,Z2433⟩,⟨Z3427,Z7049,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4941 u90 90) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1819 36),(R Z5344 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 Z2619 52),Z6006,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3722,Z7300,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4146 u84 84) u102 102),(R (R Z7734 u28 28) u95 95),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z977 52),(R (R Z5073 u84 84) u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u121 Z2126 121),Z5479,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2876 u103 103),Z6740,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u71 Z363 71),Z4362,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z5178 u84 84),Z1222,Z1222⟩,⟨Z2274,Z5645,Z2274,Z2274⟩,⟨(R u126 Z3205 126),Z6885,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4671,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1578,Z5271,Z1578,Z1578⟩,⟨Z2472,Z5808,Z2472,Z2472⟩,⟨Z3500,Z7081,Z3500,Z3500⟩⟩,⟨⟨(R Z779 u12 12),Z4959,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R (R Z5371 u90 90) u102 102),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R Z2664 u116 116),Z6098,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3776,Z7420,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R Z7512 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z5011 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5391 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6346,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨Z263,Z4223,(R Z7769 u95 95),Z263⟩,⟨(R u30 Z1084 30),(R Z5099 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2188,Z5508,Z2188,Z2188⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6789,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4531 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5200 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,(R Z5738 u102 102),Z2334,Z2334⟩,⟨Z3328,Z6925,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4905 u84 84) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1701 65),Z5294,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z5850,Z2507,Z2507⟩,⟨Z3575,Z7162,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R Z7592 u28 28),(R u65 Z30 65)⟩,⟨Z882,Z5034,Z882,Z882⟩,⟨Z2032,(R Z5407 u90 90),Z2032,Z2032⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6550 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4276 u90 90),Z7827,(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),(R (R Z5142 u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2223,Z5614,Z2223,Z2223⟩,⟨(R u57 Z3019 57),(R Z6830 u95 95),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z493,Z4571,Z493,Z493⟩,⟨(R Z1388 u95 95),Z5218,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2402,Z5760,Z2402,Z2402⟩,⟨Z3384,(R Z6996 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z691,Z4927,Z691,Z691⟩,⟨(R Z1763 u102 102),(R Z5317 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2556,Z5872,Z2556,Z2556⟩,⟨Z3675,(R Z7261 u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R Z7649 u28 28),(R u65 Z64 65)⟩,⟨Z943,Z5056,Z943,Z943⟩,⟨Z2083,Z5441,Z2083,Z2083⟩,⟨Z2853,Z6716,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z335 7),(R Z4307 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1194,(R Z5162 u84 84),Z1194,Z1194⟩,⟨(R u36 Z2244 36),Z5633,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u121 Z3057 121),(R Z6855 u95 95),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4631,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z5259 u102 102),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨Z2440,Z5790,Z2440,Z2440⟩,⟨Z3443,Z7055,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4945 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1823 36),(R Z5348 u90 90),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2639,Z6026,Z2639,Z2639⟩,⟨Z3738,(R Z7322 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4163 u84 84),(R Z7741 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z986 52),(R (R Z5079 u84 84) u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2145,Z5484,Z2145,Z2145⟩,⟨(R u52 Z2885 52),Z6745,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z367 71),Z4434,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1229 u84 84),(R Z5182 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2281 76),Z5649,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6889,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z591 76),Z4688,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1614,Z5275,Z1614,Z1614⟩,⟨(R (R Z2480 u46 46) u64 64),Z5814,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3506,(R Z7118 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z787,(R Z4980 u102 102),Z787,Z787⟩,⟨Z1871,(R Z5375 u90 90),Z1871,Z1871⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6126,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,⟨Z3789,(R Z7445 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7527 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z5019,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5395 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2732,Z6382,Z2732,Z2732⟩⟩,⟨⟨Z272,Z4237,(R Z7779 u95 95),Z272⟩,⟨Z1103,(R Z5117 u84 84),Z1103,Z1103⟩,⟨Z2198,(R Z5602 u102 102),Z2198,Z2198⟩,⟨(R u121 Z2953 121),(R Z6796 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,(R Z4542 u102 102),Z440,Z440⟩,⟨(R Z1362 u28 28),(R Z5204 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2344 u125 125),(R Z5745 u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3339,(R Z6936 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z652,(R Z4911 u84 84),Z652,Z652⟩,⟨Z1720,Z5299,Z1720,Z1720⟩,⟨(R u57 Z2516 57),Z5855,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3610,Z7194,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4058 u90 90),(R Z7598 u95 95),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5040,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u36 Z2042 36),(R Z5411 u90 90),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2825,Z6606,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4282 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5148 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2230,Z5619,Z2230,Z2230⟩,⟨(R u57 Z3029 57),(R Z6840 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4587,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1392 u95 95),(R Z5236 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2412,Z5769,Z2412,Z2412⟩,⟨Z3390,Z7010,Z3390,Z3390⟩⟩,⟨⟨(R Z701 u94 94),Z4931,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1770 36),(R Z5321 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2596,Z5970,Z2596,Z2596⟩,⟨Z3707,Z7274,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R Z7691 u28 28),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R (R Z5062 u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2095 57),(R Z5461 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2860,Z6727,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z339 7),Z4320,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1201,(R Z5169 u84 84),Z1201,Z1201⟩,⟨(R u36 Z2250 36),Z5637,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3071,Z6864,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z579 76),Z4650,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5263 u102 102),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2449 u103 103),Z5797,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3469,Z7065,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),(R Z4949 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1827 36),(R (R Z5363 u90 90) u102 102),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2656,Z6042,Z2656,Z2656⟩,⟨Z3756,(R Z7355 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4170 u84 84),(R Z7745 u28 28),(R u76 Z178 76)⟩,⟨Z1046,(R (R Z5083 u84 84) u90 90),Z1046,Z1046⟩,⟨(R (R Z2161 u46 46) u58 58),Z5491,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2914,Z6760,Z2914,Z2914⟩⟩,⟨⟨Z386,Z4443,Z386,Z386⟩,⟨(R Z1234 u84 84),(R Z5186 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2295,(R Z5708 u102 102),Z2295,Z2295⟩,⟨Z3254,Z6893,Z3254,Z3254⟩⟩,⟨⟨(R u76 Z595 76),Z4702,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5279,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2485,Z5826,Z2485,Z2485⟩,⟨Z3524,(R Z7136 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z794,Z4984,Z794,Z794⟩,⟨Z1893,(R Z5379 u90 90),Z1893,Z1893⟩,⟨(R u52 Z2673 52),Z6178,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3806,(R Z7449 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7579 u95 95),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z5024,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),(R Z5399 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6422,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4247,Z7799,Z294⟩,⟨(R Z1123 u94 94),(R Z5121 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,(R Z5606 u102 102),Z2210,Z2210⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4547 u102 102),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1366 u28 28),Z5209,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2377 126),(R Z5752 u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z6960,Z3353,Z3353⟩⟩,⟨⟨(R u30 Z660 30),(R Z4915 u84 84),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1729,Z5305,Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z5861,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,(R Z7217 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4079 u102 102),Z7613,(R u1 Z38 1)⟩,⟨(R Z915 u90 90),Z5045,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z2048 36),(R Z5415 u90 90),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2830,Z6626,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z321 71),(R Z4291 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5154 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2236,Z5623,Z2236,Z2236⟩,⟨(R u57 Z3033 57),(R Z6844 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4602,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1430 76),Z5240,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2423,Z5773,Z2423,Z2423⟩,⟨Z3417,Z7017,Z3417,Z3417⟩⟩,⟨⟨Z705,Z4935,Z705,Z705⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5325 u90 90),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2612 u116 116) u118 118),Z5986,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3713,Z7293,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4127 u84 84) u90 90),(R Z7698 u95 95),Z87⟩,⟨Z971,(R Z5067 u84 84),Z971,Z971⟩,⟨(R u121 Z2119 121),Z5471,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2869,Z6733,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z343 7),Z4334,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1207,(R Z5173 u84 84),Z1207,Z1207⟩,⟨(R u36 Z2259 36),Z5641,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6875,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z583 76),Z4659,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1571,(R Z5267 u102 102),Z1571,Z1571⟩,⟨Z2454,Z5802,Z2454,Z2454⟩,⟨Z3475,(R Z7073 u95 95),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z749 71),(R Z4955 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1831 36),(R (R Z5367 u90 90) u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2660 u116 116),Z6074,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3760,Z7404,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4184 u84 84),(R Z7751 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1058 93),(R (R Z5087 u84 84) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2173,Z5498,Z2173,Z2173⟩,⟨(R (R Z2929 u116 116) u128 128),Z6772,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),Z4452,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1250 57),(R Z5190 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5717 u102 102),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z6897,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4711,Z599,Z599⟩,⟨(R u1 Z1666 1),Z5285,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2493,Z5835,Z2493,Z2493⟩,⟨Z3547,Z7146,Z3547,Z3547⟩⟩,⟨⟨Z798,Z4988,Z798,Z798⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5383 u90 90),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u52 Z2677 52),Z6234,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3823,Z7461,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,Z7490,(R u1 Z5 1)⟩,⟨Z804,(R Z5007 u102 102),Z804,Z804⟩,⟨Z1928,(R Z5388 u90 90),Z1928,Z1928⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6330,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4214,(R Z7760 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5095 u84 84),Z1077,Z1077⟩,⟨Z2185,Z5505,Z2185,Z2185⟩,⟨(R u57 Z2945 57),Z6785,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4519 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5197 u90 90) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2326,(R Z5732 u102 102),Z2326,Z2326⟩,⟨Z3324,Z6920,Z3324,Z3324⟩⟩,⟨⟨Z629,Z4731,Z629,Z629⟩,⟨(R u65 Z1695 65),Z5291,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2504 u128 128),Z5845,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3569,Z7154,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R Z7589 u28 28),(R u65 Z27 65)⟩,⟨Z875,Z5030,Z875,Z875⟩,⟨(R u7 Z1996 7),(R Z5404 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2758,(R (R Z6534 u28 28) u95 95),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4272 u90 90) u102 102),Z7822,(R u7 Z306 7)⟩,⟨Z1129,(R Z5126 u84 84),Z1129,Z1129⟩,⟨Z2220,Z5611,Z2220,Z2220⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6815,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4562,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1377,Z5215,Z1377,Z1377⟩,⟨(R u126 Z2393 126),Z5757,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,(R (R Z6992 u28 28) u95 95),Z3375,Z3375⟩⟩,⟨⟨Z682,(R Z4921 u90 90),Z682,Z682⟩,⟨(R (R Z1760 u100 100) u102 102),Z5312,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u121 Z2548 121),Z5868,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3671,(R Z7252 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,Z7627,(R u1 Z44 1)⟩,⟨Z938,Z5052,Z938,Z938⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),Z5437,(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨Z2850,Z6698,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z330 71),(R Z4303 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z5159 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2241,Z5629,Z2241,Z2241⟩,⟨(R u121 Z3048 121),(R Z6851 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z538,Z4619,Z538,Z538⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z5245,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2434,Z5784,Z2434,Z2434⟩,⟨Z3428,Z7050,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4942 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1820 36),(R Z5345 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 Z2620 52),Z6010,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3733,Z7301,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4150 u84 84),(R (R Z7735 u28 28) u95 95),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z980 52),(R (R Z5075 u84 84) u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u121 Z2128 121),Z5480,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2877 u103 103),Z6741,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u71 Z364 71),Z4366,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1223,(R Z5179 u84 84),Z1223,Z1223⟩,⟨(R u76 Z2275 76),Z5646,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z6886,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z588 76),Z4675,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1579 u29 29),Z5272,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5809,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3501,(R Z7085 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z780 u12 12),Z4960,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1836 36),(R (R Z5372 u90 90) u102 102),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2665,Z6102,Z2665,Z2665⟩,⟨Z3778,Z7427,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,Z7517,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z5012,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1946 u46 46),(R Z5392 u90 90),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u52 (R u36 Z2686 36) 52),(R Z6362 u28 28),(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨Z268,Z4227,(R Z7772 u95 95),Z268⟩,⟨Z1088,(R Z5100 u84 84),Z1088,Z1088⟩,⟨Z2189,(R Z5599 u102 102),Z2189,Z2189⟩,⟨(R u121 Z2949 121),Z6790,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4534 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z5201 u90 90),Z1341,Z1341⟩,⟨Z2336,(R Z5741 u102 102),Z2336,Z2336⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩,⟨⟨(R u93 Z641 93),(R Z4906 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1703 65),Z5296,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z5852,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z7163,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7593 u28 28),(R u65 Z31 65)⟩,⟨Z887,Z5035,Z887,Z887⟩,⟨(R u36 Z2035 36),(R Z5408 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6570 u95 95),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4278 u90 90),Z7831,(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R Z5143 u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2224,Z5615,Z2224,Z2224⟩,⟨(R u57 Z3020 57),Z6831,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z509,Z4575,Z509,Z509⟩,⟨(R Z1389 u95 95),Z5219,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2404,Z5761,Z2404,Z2404⟩,⟨Z3385,(R Z6997 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z693,Z4928,Z693,Z693⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5318 u90 90),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2560,Z5954,Z2560,Z2560⟩,⟨Z3677,(R Z7262 u95 95),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4107,Z7668,(R u65 Z65 65)⟩,⟨Z958,(R (R Z5057 u84 84) u90 90),Z958,Z958⟩,⟨(R u57 Z2086 57),(R Z5455 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2855,Z6718,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z336 7),(R Z4308 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1195,(R Z5163 u84 84),Z1195,Z1195⟩,⟨Z2245,Z5634,Z2245,Z2245⟩,⟨(R u121 Z3058 121),Z6856,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4635,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5260 u102 102),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2443,Z5791,Z2443,Z2443⟩,⟨Z3445,(R Z7058 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R Z4946 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5349 u90 90),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2651,Z6030,Z2651,Z2651⟩,⟨Z3739,Z7326,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4165 u84 84),(R Z7742 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z989 52),(R (R Z5080 u84 84) u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2151,Z5486,Z2151,Z2151⟩,⟨Z2888,Z6756,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z368 71),Z4436,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1230 u84 84),(R Z5183 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2284 76),Z5650,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6890,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z592 76),Z4691,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u30 Z1620 30),Z5276,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2481,Z5816,Z2481,Z2481⟩,⟨Z3517,(R Z7130 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z788,Z4981,Z788,Z788⟩,⟨Z1874,(R Z5376 u90 90),Z1874,Z1874⟩,⟨(R u52 Z2670 52),Z6138,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3801,(R Z7446 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7547,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z5021,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),(R Z5396 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,Z6386,Z2735,Z2735⟩⟩,⟨⟨Z285,Z4239,(R Z7781 u95 95),Z285⟩,⟨Z1105,(R Z5118 u84 84),Z1105,Z1105⟩,⟨Z2204,(R Z5603 u102 102),Z2204,Z2204⟩,⟨(R u121 Z2955 121),Z6799,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z450,(R Z4543 u102 102),Z450,Z450⟩,⟨(R Z1363 u28 28),(R Z5205 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u125 125),(R Z5746 u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3341,Z6938,Z3341,Z3341⟩⟩,⟨⟨Z653,(R Z4912 u84 84),Z653,Z653⟩,⟨(R u36 Z1723 36),Z5300,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2518 57),Z5856,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z7195,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,(R Z4059 u90 90),(R Z7602 u95 95),Z35⟩,⟨(R (R Z912 u84 84) u90 90),Z5041,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2044,(R Z5412 u90 90),Z2044,Z2044⟩,⟨Z2826,Z6610,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),(R Z4283 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5150 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2232,Z5620,Z2232,Z2232⟩,⟨(R u57 Z3030 57),(R Z6841 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4591,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1393 u95 95),Z5237,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2413,Z5770,Z2413,Z2413⟩,⟨Z3412,Z7012,Z3412,Z3412⟩⟩,⟨⟨(R Z702 u94 94),Z4932,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1773 36),(R Z5322 u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5974,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3708,Z7275,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R Z7692 u28 28),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R Z5063 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5462 u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2862,Z6728,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z340 7),(R Z4327 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,(R Z5170 u84 84),Z1203,Z1203⟩,⟨(R u36 Z2253 36),Z5638,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6865,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4651,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5264 u102 102),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2451 u103 103),Z5798,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3470,Z7068,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),(R Z4950 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R (R Z5364 u90 90) u102 102),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2657,Z6046,Z2657,Z2657⟩,⟨Z3757,(R Z7357 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4171 u84 84),(R Z7748 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1049 u29 29),(R (R Z5084 u84 84) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5492,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6761,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z387,Z4447,Z387,Z387⟩,⟨Z1235,(R Z5187 u84 84),Z1235,Z1235⟩,⟨Z2310,(R Z5710 u102 102),Z2310,Z2310⟩,⟨(R (R Z3258 u125 125) u128 128),Z6894,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z4703,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5280,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2487,Z5830,Z2487,Z2487⟩,⟨Z3525,(R Z7137 u95 95),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z795 76),Z4985,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1894,(R Z5380 u90 90),Z1894,Z1894⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6202,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,⟨Z3808,(R Z7450 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7580,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z5025,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),(R Z5400 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6462,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z295 u102 102),Z4248,Z7803,(R Z295 u102 102)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5122 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2212,(R Z5607 u102 102),Z2212,Z2212⟩,⟨(R u121 Z2962 121),(R Z6809 u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4551 u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1369,(R Z5211 u102 102),Z1369,Z1369⟩,⟨(R u126 Z2380 126),Z5753,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,(R Z6961 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z663,(R Z4916 u84 84),Z663,Z663⟩,⟨Z1732,Z5306,Z1732,Z1732⟩,⟨(R u121 Z2541 121),Z5862,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7220,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,Z7614,(R u1 Z39 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5046,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2054,(R Z5416 u90 90),Z2054,Z2054⟩,⟨Z2836,Z6634,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z324 71),(R Z4294 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5155 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2237,Z5624,Z2237,Z2237⟩,⟨(R u57 Z3034 57),(R Z6845 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4603,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1439 76),Z5241,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2426,Z5774,Z2426,Z2426⟩,⟨Z3422,Z7024,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),Z4936,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5341 u90 90) u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2613,(R Z5990 u28 28),Z2613,Z2613⟩,⟨Z3716,Z7294,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,(R Z4130 u84 84),Z7713,Z88⟩,⟨Z973,(R Z5068 u84 84),Z973,Z973⟩,⟨(R u121 Z2121 121),Z5474,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2872 u103 103),Z6735,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R u7 Z344 7),Z4342,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,(R Z5174 u84 84),Z1210,Z1210⟩,⟨Z2269,Z5642,Z2269,Z2269⟩,⟨(R Z3120 u128 128),Z6878,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z584 76),Z4662,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1572,Z5268,Z1572,Z1572⟩,⟨Z2459,Z5803,Z2459,Z2459⟩,⟨Z3489,Z7074,Z3489,Z3489⟩⟩,⟨⟨(R Z754 u95 95),Z4956,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u52 (R u36 Z1832 36) 52),(R (R Z5368 u90 90) u102 102),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R Z2661 u116 116),Z6082,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3762,Z7412,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4187 u84 84),(R Z7753 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1064 93),(R Z5089 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2175,Z5500,Z2175,Z2175⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6775,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4455,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5191 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5718 u102 102),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3317,Z6898,Z3317,Z3317⟩⟩,⟨⟨(R Z620 u29 29),Z4715,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1672 1),Z5286,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,Z5837,Z2495,Z2495⟩,⟨Z3550,Z7148,Z3550,Z3550⟩⟩,⟨⟨Z800,Z4989,Z800,Z800⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5384 u90 90),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6294,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,⟨Z3824,Z7462,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7491 u28 28),(R u1 Z6 1)⟩,⟨Z808,(R Z5008 u102 102),Z808,Z808⟩,⟨Z1931,(R Z5389 u90 90),Z1931,Z1931⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6334,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4215,(R Z7762 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5096 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2186,Z5506,Z2186,Z2186⟩,⟨(R u57 Z2946 57),Z6786,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4523 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,(R Z5198 u90 90),Z1296,Z1296⟩,⟨Z2330,(R Z5733 u102 102),Z2330,Z2330⟩,⟨Z3326,(R Z6922 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u93 Z631 93),Z4732,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1698 65),Z5292,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u128 128),Z5846,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3572,Z7155,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R Z7590 u28 28),(R u65 Z28 65)⟩,⟨Z877,Z5031,Z877,Z877⟩,⟨(R u7 Z1997 7),(R Z5405 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2761,(R Z6538 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z308 7),(R Z4274 u90 90),Z7823,(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R (R Z5138 u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2221,Z5612,Z2221,Z2221⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6822,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4567,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1381,Z5216,Z1381,Z1381⟩,⟨(R Z2396 u102 102),Z5758,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3376,(R Z6993 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z685,Z4924,Z685,Z685⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5314 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2550 121),Z5869,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3672,(R Z7254 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,Z7631,(R u65 Z62 65)⟩,⟨Z940,Z5053,Z940,Z940⟩,⟨(R (R Z2080 u102 102) u103 103),Z5438,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2851,Z6713,Z2851,Z2851⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4305 u90 90),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1182,(R Z5160 u84 84),Z1182,Z1182⟩,⟨Z2242,Z5631,Z2242,Z2242⟩,⟨(R u121 Z3055 121),(R Z6852 u95 95),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z545,Z4623,Z545,Z545⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z5246,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2437,Z5786,Z2437,Z2437⟩,⟨Z3430,Z7052,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R Z4943 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5346 u90 90),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 Z2623 52),Z6014,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3735,Z7314,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4154 u84 84),(R (R Z7736 u28 28) u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R (R (R Z5077 u84 84) u90 90) u102 102),Z982,Z982⟩,⟨Z2131,Z5482,Z2131,Z2131⟩,⟨Z2878,Z6743,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),(R Z4427 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1224,(R Z5180 u84 84),Z1224,Z1224⟩,⟨(R u76 Z2278 76),Z5647,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3211,Z6887,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z589 76),Z4679,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1606,Z5273,Z1606,Z1606⟩,⟨(R (R Z2477 u46 46) u64 64),Z5810,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3503,Z7096,Z3503,Z3503⟩⟩,⟨⟨(R Z783 u12 12),Z4962,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5373 u90 90),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 Z2667 52),Z6114,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3780,(R Z7434 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7523 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z5014,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5393 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2719,Z6370,Z2719,Z2719⟩⟩,⟨⟨Z269,Z4231,(R Z7777 u95 95),Z269⟩,⟨(R u30 Z1090 30),(R Z5101 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2194,(R Z5600 u102 102),Z2194,Z2194⟩,⟨(R u121 Z2951 121),Z6793,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4535 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R Z5202 u90 90),Z1355,Z1355⟩,⟨Z2339,(R Z5742 u102 102),Z2339,Z2339⟩,⟨Z3335,Z6932,Z3335,Z3335⟩⟩,⟨⟨(R u93 Z644 93),(R Z4908 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1704 65),Z5297,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z5853,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3606,Z7175,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3931 u102 102),(R Z7594 u28 28),(R u65 Z32 65)⟩,⟨Z897,Z5036,Z897,Z897⟩,⟨(R u36 Z2036 36),(R Z5409 u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6586 u95 95),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4279 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R Z5145 u84 84) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2226,Z5617,Z2226,Z2226⟩,⟨(R u57 Z3021 57),Z6832,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4582,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1390 u95 95),Z5220,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2407,Z5766,Z2407,Z2407⟩,⟨Z3386,(R Z7001 u95 95),Z3386,Z3386⟩⟩,⟨⟨Z696,Z4929,Z696,Z696⟩,⟨(R u36 Z1766 36),(R Z5319 u90 90),(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R u52 Z2576 52),Z5958,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3691,Z7269,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4111,(R Z7689 u28 28),(R u65 Z66 65)⟩,⟨Z961,(R Z5058 u84 84),Z961,Z961⟩,⟨(R u57 Z2089 57),(R Z5457 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2856,Z6720,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z337 7),(R Z4310 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,(R Z5166 u84 84),Z1198,Z1198⟩,⟨(R u36 Z2247 36),Z5635,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u121 Z3059 121),Z6858,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4643,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5261 u102 102),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2446,Z5794,Z2446,Z2446⟩,⟨Z3446,Z7060,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R Z4947 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1825 36),(R Z5350 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2652,Z6034,Z2652,Z2652⟩,⟨Z3752,Z7337,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z141,(R Z4166 u84 84),(R Z7743 u28 28),Z141⟩,⟨Z1023,(R (R Z5081 u84 84) u90 90),Z1023,Z1023⟩,⟨(R (R Z2157 u46 46) u58 58),Z5488,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u52 Z2897 52),Z6757,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z369 71),Z4439,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1231 u84 84),(R Z5184 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2287 76),Z5651,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6891 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4695,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1649,Z5277,Z1649,Z1649⟩,⟨Z2482,Z5818,Z2482,Z2482⟩,⟨Z3519,(R Z7132 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z790 76),Z4982,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1879,(R Z5377 u90 90),Z1879,Z1879⟩,⟨(R u52 Z2671 52),Z6146,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3803,(R Z7447 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7568 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z5022,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),(R Z5397 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2738,(R Z6410 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z287,Z4243,(R Z7791 u95 95),Z287⟩,⟨Z1108,(R Z5119 u84 84),Z1108,Z1108⟩,⟨Z2207,(R Z5604 u102 102),Z2207,Z2207⟩,⟨(R u121 Z2956 121),Z6801,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,(R Z4544 u102 102),Z459,Z459⟩,⟨(R Z1364 u28 28),(R Z5206 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u125 125),(R Z5748 u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,Z6939,Z3351,Z3351⟩⟩,⟨⟨Z654,(R Z4913 u84 84),Z654,Z654⟩,⟨(R u36 Z1724 36),Z5301,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2525 57),Z5858,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3613,Z7198,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4070,(R Z7604 u95 95),(R u1 Z36 1)⟩,⟨(R Z913 u84 84),Z5042,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2045,(R Z5413 u90 90),Z2045,Z2045⟩,⟨Z2827,Z6614,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z319 71),(R Z4284 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z5151 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2233,Z5621,Z2233,Z2233⟩,⟨(R u57 Z3031 57),(R Z6842 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z519,Z4594,Z519,Z519⟩,⟨(R u76 Z1426 76),Z5238,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2415,Z5771,Z2415,Z2415⟩,⟨Z3413,Z7013,Z3413,Z3413⟩⟩,⟨⟨(R Z703 u94 94),Z4933,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1791,(R Z5323 u90 90),Z1791,Z1791⟩,⟨(R (R Z2608 u116 116) u118 118),Z5978,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3710,Z7277,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R Z7694 u28 28),(R u65 Z70 65)⟩,⟨(R Z968 u84 84),(R Z5065 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2115 121),Z5466,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2864,Z6731,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z341 7),Z4330,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1205,(R Z5171 u84 84),Z1205,Z1205⟩,⟨Z2254,Z5639,Z2254,Z2254⟩,⟨Z3107,Z6866,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z581 76),Z4654,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5265 u102 102),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2452 u103 103),Z5799,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3471,Z7069,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R Z4951 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1829 36),(R (R Z5365 u90 90) u102 102),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2658,(R Z6066 u95 95),Z2658,Z2658⟩,⟨Z3758,(R Z7358 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z194,(R Z4182 u84 84),(R Z7749 u28 28),Z194⟩,⟨(R u93 Z1051 93),(R (R Z5085 u84 84) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2167,Z5494,Z2167,Z2167⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6764,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4450,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5188 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5712 u102 102),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z6895,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z597 76),Z4706,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5281,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2489,Z5831,Z2489,Z2489⟩,⟨Z3545,(R Z7139 u95 95),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z796 76),Z4986,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1897,(R Z5381 u90 90),Z1897,Z1897⟩,⟨(R u52 Z2675 52),Z6214,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3818,(R Z7453 u95 95),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,Z7581,(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z5027,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),(R Z5401 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6466,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4262 u90 90),Z7808,(R Z296 u102 102)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5123 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2213,Z5608,Z2213,Z2213⟩,⟨(R u121 Z2963 121),Z6810,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4554,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1370,Z5212,Z1370,Z1370⟩,⟨(R u126 Z2384 126),Z5754,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩,⟨⟨(R u30 Z664 30),(R Z4918 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1746,Z5308,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z5864,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,Z7224,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4086,Z7615,(R u1 Z40 1)⟩,⟨Z919,Z5047,Z919,Z919⟩,⟨Z2076,(R Z5417 u90 90),Z2076,Z2076⟩,⟨Z2839,Z6638,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z325 71),(R Z4295 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5156 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2238,Z5625,Z2238,Z2238⟩,⟨(R u121 Z3045 121),(R Z6847 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4607,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5242,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2428,Z5776,Z2428,Z2428⟩,⟨Z3424,Z7026,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),(R Z4937 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5342 u90 90),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u52 Z2614 52),Z5998,(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3718,(R Z7297 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4131 u84 84),Z7714,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z974 52),(R Z5071 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u121 Z2123 121),Z5475,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2874 u103 103),Z6737,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u71 Z361 71),Z4343,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R Z5175 u84 84),Z1212,Z1212⟩,⟨Z2271,Z5643,Z2271,Z2271⟩,⟨(R Z3121 u116 116),Z6880,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z585 76),Z4666,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1574 u29 29),Z5269,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2461,Z5805,Z2461,Z2461⟩,⟨Z3491,Z7075,Z3491,Z3491⟩⟩,⟨⟨Z758,Z4957,Z758,Z758⟩,⟨(R u36 Z1833 36),(R (R Z5369 u90 90) u102 102),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2662 u116 116),Z6086,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3763,(R Z7413 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4191 u90 90),(R Z7754 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1067 93),(R Z5092 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2177,Z5501,Z2177,Z2177⟩,⟨(R u57 Z2939 57),Z6780,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4463,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5192 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2321 u61 61),(R Z5720 u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3319,Z6900,Z3319,Z3319⟩⟩,⟨⟨Z621,Z4723,Z621,Z621⟩,⟨(R u65 Z1689 65),Z5288,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z5838,Z2498,Z2498⟩,⟨Z3563,Z7149,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z801 76),Z4990,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1921 u102 102) u103 103),(R Z5385 u90 90),(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R u52 Z2679 52),(R Z6314 u95 95),(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3825,Z7465,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3835,Z7494,(R u1 Z12 1)⟩,⟨Z811,(R Z5010 u102 102),Z811,Z811⟩,⟨Z1937,(R Z5390 u90 90),Z1937,Z1937⟩,⟨(R u52 Z2684 52),Z6338,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨Z247,Z4222,(R Z7763 u28 28),Z247⟩,⟨Z1082,(R Z5097 u84 84),Z1082,Z1082⟩,⟨Z2187,Z5507,Z2187,Z2187⟩,⟨(R u57 Z2947 57),Z6788,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4527 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1305 30),(R Z5199 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2332,(R Z5736 u102 102),Z2332,Z2332⟩,⟨Z3327,Z6924,Z3327,Z3327⟩⟩,⟨⟨Z632,(R Z4904 u84 84),Z632,Z632⟩,⟨(R u65 Z1700 65),Z5293,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2506 u128 128),Z5848,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3574,Z7160,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R Z7591 u28 28),(R u65 Z29 65)⟩,⟨Z879,Z5033,Z879,Z879⟩,⟨Z2030,(R Z5406 u90 90),Z2030,Z2030⟩,⟨Z2764,(R Z6542 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z309 7),(R Z4275 u90 90),Z7826,(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R (R Z5141 u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2222,Z5613,Z2222,Z2222⟩,⟨Z3018,(R Z6829 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z491 u90 90),Z4570,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1387,Z5217,Z1387,Z1387⟩,⟨Z2401,Z5759,Z2401,Z2401⟩,⟨Z3382,(R Z6995 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z687,(R Z4926 u102 102),Z687,Z687⟩,⟨(R Z1762 u100 100),(R (R Z5316 u90 90) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2551 121),Z5871,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3674,(R Z7258 u95 95),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4102,(R Z7647 u28 28),(R u65 Z63 65)⟩,⟨Z942,Z5054,Z942,Z942⟩,⟨(R (R Z2081 u100 100) u103 103),Z5440,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2852,Z6715,Z2852,Z2852⟩⟩,⟨⟨Z334,(R Z4306 u90 90),Z334,Z334⟩,⟨Z1193,(R Z5161 u84 84),Z1193,Z1193⟩,⟨Z2243,Z5632,Z2243,Z2243⟩,⟨(R u121 Z3056 121),(R Z6853 u95 95),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4627,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5258 u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2439,Z5788,Z2439,Z2439⟩,⟨Z3441,Z7054,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R Z4944 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1822 36),(R Z5347 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2632,Z6018,Z2632,Z2632⟩,⟨Z3737,Z7321,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4162 u84 84),(R (R Z7738 u28 28) u95 95),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z983 52),(R (R Z5078 u84 84) u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2136,Z5483,Z2136,Z2136⟩,⟨(R u52 Z2884 52),Z6744,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z366 71),Z4431,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,(R Z5181 u84 84),Z1228,Z1228⟩,⟨Z2280,Z5648,Z2280,Z2280⟩,⟨Z3231,Z6888,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z590 76),Z4687,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u30 Z1609 30),Z5274,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5812,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3505,(R Z7097 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z785 76),Z4964,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u52 (R u36 Z1838 36) 52),(R Z5374 u90 90),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 Z2668 52),Z6122,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3782,Z7437,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R Z7526 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z5015,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5394 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2731,Z6374,Z2731,Z2731⟩⟩,⟨⟨Z270,Z4235,(R Z7778 u95 95),Z270⟩,⟨(R u30 Z1093 30),(R (R Z5116 u84 84) u102 102),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2196,(R Z5601 u102 102),Z2196,Z2196⟩,⟨(R u121 Z2952 121),Z6795,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z436,(R Z4539 u102 102),Z436,Z436⟩,⟨Z1358,(R Z5203 u90 90),Z1358,Z1358⟩,⟨(R Z2342 u125 125),(R Z5744 u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3337,Z6933,Z3337,Z3337⟩⟩,⟨⟨Z647,(R (R Z4910 u84 84) u102 102),Z647,Z647⟩,⟨Z1712,Z5298,Z1712,Z1712⟩,⟨(R u57 Z2515 57),Z5854,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,Z7189,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3947,(R Z7596 u28 28),(R u65 Z33 65)⟩,⟨Z909,Z5037,Z909,Z909⟩,⟨(R u36 Z2041 36),(R Z5410 u90 90),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6602,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4281 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R Z5146 u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2228,Z5618,Z2228,Z2228⟩,⟨(R u57 Z3022 57),(R (R Z6839 u28 28) u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4583,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1391,Z5221,Z1391,Z1391⟩,⟨Z2411,Z5768,Z2411,Z2411⟩,⟨Z3388,(R Z7003 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R Z699 u94 94),Z4930,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1767 36),(R Z5320 u90 90),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5962,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,Z7273,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R Z7690 u28 28),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R Z5060 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2093 57),(R Z5458 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2858,Z6724,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z338 7),(R Z4311 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1200,(R Z5167 u84 84),Z1200,Z1200⟩,⟨Z2248,Z5636,Z2248,Z2248⟩,⟨(R u121 Z3060 121),Z6859,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4647,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5262 u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2448 u103 103),Z5796,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3447,Z7061,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z733 71),(R Z4948 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 (R u36 Z1826 36) 52),(R Z5351 u90 90),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2655,Z6038,Z2655,Z2655⟩,⟨Z3754,Z7347,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4167 u84 84),(R Z7744 u28 28),(R Z162 u12 12)⟩,⟨(R Z1044 u29 29),(R (R Z5082 u84 84) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5489,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6759,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4442,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1233 u84 84),(R Z5185 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2289 u100 100),Z5652,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6892 u95 95),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4699,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5278,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2484,Z5825,Z2484,Z2484⟩,⟨Z3521,(R Z7134 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z791 76),Z4983,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1885,(R Z5378 u90 90),Z1885,Z1885⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6154,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,⟨Z3805,(R Z7448 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7578 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z5023,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),(R Z5398 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6414 u95 95),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4246,Z7798,Z290⟩,⟨Z1114,(R Z5120 u84 84),Z1114,Z1114⟩,⟨Z2209,(R Z5605 u102 102),Z2209,Z2209⟩,⟨(R u121 Z2957 121),Z6807,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z460,(R Z4546 u102 102),Z460,Z460⟩,⟨(R Z1365 u28 28),(R Z5207 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2347 u125 125),(R Z5750 u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,Z6940,Z3352,Z3352⟩⟩,⟨⟨Z657,(R Z4914 u84 84),Z657,Z657⟩,⟨(R u36 Z1726 36),Z5302,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2535 121),Z5860,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,Z7216,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4071,Z7612,(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5043,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u36 Z2047 36),(R Z5414 u90 90),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2829,Z6618,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z320 71),(R Z4286 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z5152 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2235,Z5622,Z2235,Z2235⟩,⟨(R u57 Z3032 57),(R Z6843 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4595,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1427,Z5239,Z1427,Z1427⟩,⟨Z2418,Z5772,Z2418,Z2418⟩,⟨Z3415,Z7015,Z3415,Z3415⟩⟩,⟨⟨(R Z704 u94 94),Z4934,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1805,(R Z5324 u90 90),Z1805,Z1805⟩,⟨(R Z2611 u118 118),Z5982,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3712,Z7287,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4123 u84 84),(R Z7696 u28 28),(R u65 Z71 65)⟩,⟨Z969,(R Z5066 u84 84),Z969,Z969⟩,⟨(R u121 Z2117 121),Z5470,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2866,Z6732,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z342 7),Z4331,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1206,(R Z5172 u84 84),Z1206,Z1206⟩,⟨(R u36 Z2256 36),Z5640,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6874,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z582 76),Z4655,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1560,(R Z5266 u102 102),Z1560,Z1560⟩,⟨(R Z2453 u103 103),Z5800,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3472,(R Z7072 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),Z4953,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R (R Z5366 u90 90) u102 102),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2659,Z6070,Z2659,Z2659⟩,⟨Z3759,Z7403,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4183 u84 84),(R Z7750 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z5086 u84 84) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2171,Z5497,Z2171,Z2171⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6769 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4451,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R Z5189 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5715 u102 102),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z6896,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z598 76),Z4707,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1663 1),Z5283,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,Z5833,Z2491,Z2491⟩,⟨Z3546,Z7145,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z797 76),Z4987,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1914,(R Z5382 u90 90),Z1914,Z1914⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6218,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩,⟨Z3821,(R Z7454 u95 95),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z7583,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z5028,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),(R Z5402 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2745 u61 61),Z6478,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4263 u90 90),Z7812,(R u7 Z302 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5124 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2216,Z5609,Z2216,Z2216⟩,⟨(R (R u121 Z2964 121) u125 125),Z6811,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z470 76),Z4555,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1375,Z5213,Z1375,Z1375⟩,⟨(R u126 Z2386 126),Z5755,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,(R Z6982 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u30 Z669 30),(R Z4919 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1758,Z5309,Z1758,Z1758⟩,⟨(R u121 Z2544 121),Z5866,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3663,Z7241,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4087,Z7622,(R u1 Z41 1)⟩,⟨Z926,Z5048,Z926,Z926⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z5434,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨Z2840,Z6674,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z327 71),(R Z4298 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5157 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2239,Z5626,Z2239,Z2239⟩,⟨(R u121 Z3046 121),(R Z6848 u95 95),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4614,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1490 93),Z5243,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2430,Z5777,Z2430,Z2430⟩,⟨Z3425,(R Z7044 u95 95),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R Z4939 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u103 103),(R Z5343 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 Z2617 52),Z6002,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3719,Z7299,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4145 u84 84) u102 102),(R (R Z7733 u28 28) u95 95),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R Z5072 u84 84),Z976,Z976⟩,⟨(R u121 Z2125 121),Z5476,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2875 u103 103),(R Z6738 u28 28),(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u71 Z362 71),Z4350,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1217,(R Z5176 u84 84),Z1217,Z1217⟩,⟨(R u76 Z2272 76),Z5644,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6884,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),Z4667,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1577 u29 29),Z5270,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2463,Z5807,Z2463,Z2463⟩,⟨Z3498,Z7079,Z3498,Z3498⟩⟩,⟨⟨Z774,Z4958,Z774,Z774⟩,⟨(R u52 (R u36 Z1834 36) 52),(R (R Z5370 u90 90) u102 102),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R Z2663 u116 116),Z6090,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3775,Z7416,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4203,(R Z7755 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z5093 u84 84),Z1072,Z1072⟩,⟨Z2180,Z5502,Z2180,Z2180⟩,⟨(R u57 Z2940 57),Z6782,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4466,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5193 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,(R Z5723 u102 102),Z2323,Z2323⟩,⟨Z3321,Z6918,Z3321,Z3321⟩⟩,⟨⟨(R Z625 u29 29),Z4724,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1692 65),Z5289,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u128 128),Z5841,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3564,Z7151,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z802 76),(R Z5003 u102 102),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1923 u103 103),(R Z5386 u90 90),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6318,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,⟨Z3827,Z7467,Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32463 ok32463)
