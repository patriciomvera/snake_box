import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s28983 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116992771199516679) (lf 90117) (lf 90117)) (node (lf 58827831877675) (lf 136347495432250) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933395) (lf 936845484885409800) (lf 5704933395) (lf 5704933395)) (node (lf 140204243140798) (lf 7231871362397781671968) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1269899) (lf 1008889885857513496) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578662) (lf 1144034160575987784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862863) (lf 7305631306099873546252) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 882806693443436586) (lf 3227943) (lf 3227943))) (node (node (lf 12013756563) (lf 131948911951916) (lf 12013756563) (lf 12013756563)) (node (lf 8338874188302428700867) (lf 8855473108646722584676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 8191093040436098662420) (lf 135805189808295) (lf 135805189808295)) (lf 3211601)) (node (node (lf 12819095707) (lf 125351037042740) (lf 12819095707) (lf 12819095707)) (node (lf 1495239061920104516) (lf 936830091722391560) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 891803990382395414) (lf 62129856716849) (lf 62129856716849)) (lf 3506557))) (node (node (node (lf 1597573) (lf 123154362794048) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1117019159478976570) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 909834881834975240) (lf 14295916693) (lf 14295916693)) (node (lf 3449251) (lf 7674728328156437577760) (lf 3449251) (lf 3449251))) (node (node (lf 385055) (lf 7822239225953552613400) (lf 385055) (lf 385055)) (node (lf 136351858475160) (lf 1144050653250650184) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321425) (lf 7305703363693911605260) (lf 15101321425) (lf 15101321425)) (node (lf 3260721) (lf 882809992917844030) (lf 3260721) (lf 3260721))) (node (node (lf 10256524826167014998022) (lf 116553870278700) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125908377247941) (lf 87968782221320) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098538) (lf 7305703368091958116372) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3244383)) (node (node (lf 1008894837821472912) (lf 1053962166686400564) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6376005711) (lf 720660604922314760) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 122058139484182) (lf 811059) (lf 811059)) (lf 83571943768088))) (node (node (node (lf 1409392645) (lf 139647037456456) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 1026940568519524416) (lf 16040452267) (lf 16040452267)) (node (lf 16711950549) (lf 6272559594774731063308) (lf 16711950549) (lf 16711950549)) (node (lf 3326221) (lf 855785095276511268) (lf 3326221) (lf 3326221))) (node (node (lf 1695903) (lf 1008889885857742872) (lf 1695903) (lf 1695903)) (node (lf 96111964126363120197550110) (lf 9150611997831264501844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 720657306387398676) (lf 15504007331) (lf 15504007331)) (node (lf 3162431) (lf 7674737351848366751806) (lf 3162431) (lf 3162431))) (node (node (lf 50031738707987) (lf 1117012562409111596) (lf 50031738707987) (lf 50031738707987)) (node (lf 13893165251) (lf 101166881873968) (lf 13893165251) (lf 13893165251)) (node (lf 69826572574823) (lf 8191237155624174780436) (lf 69826572574823) (lf 69826572574823)) (lf 3359083)) (node (node (lf 1351717) (lf 1080992560946430004) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 909815090625380360) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 7305649328194964455450) (lf 8121147495) (lf 8121147495)) (lf 1143997877296545816))) (node (node (node (lf 581639) (lf 1053965465221333003) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1035940071326974024) (lf 1466419) (lf 1466419)) (node (lf 122060489244826) (lf 936825693675896844) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424537) (lf 909828290939273254) (lf 3424537) (lf 3424537))) (node (node (lf 14026940557) (lf 8412697165899917639704) (lf 14026940557) (lf 14026940557)) (node (lf 175926222913568) (lf 9371972930014716657754) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 6051252713483388846100) (lf 61029808136231) (lf 61029808136231)) (lf 3260743)) (node (node (lf 1220749) (lf 119852807700532) (lf 1220749) (lf 1220749)) (node (lf 99740291233317385788735498) (lf 909804095508938760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058031) (lf 792721498568917014) (lf 132507192058031) (lf 132507192058031)) (lf 3473779)) (node (node (lf 88859811120685952352403462) (lf 9371900852629469298742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901350691461298454544) (lf 882796790993436680) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 206716307161204) (lf 882806692369694746) (lf 206716307161204) (lf 206716307161204)) (lf 4295393291)))) (node (node (node (node (lf 548871) (lf 126452897726522) (lf 548871) (lf 548871)) (node (lf 90068884532267569981440010) (lf 125351037042746) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 107764488110088) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 7231916398394055458848) (lf 3187075) (lf 3187075))) (node (node (lf 9887652990688889487364) (lf 1116976278525018136) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091751) (lf 1117015860944044104) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967070879) (lf 828753600296828940) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 855785096081817648) (lf 3195179) (lf 3195179))) (node (node (lf 46732801122323) (lf 1144014369366392876) (lf 46732801122323) (lf 46732801122323)) (node (lf 46734412161093) (lf 9150639028225121796196) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 7231871355800711905300) (lf 1892581) (lf 1892581)) (lf 3375445)) (node (node (lf 53328528793625) (lf 136347495497780) (lf 53328528793625) (lf 53328528793625)) (node (lf 114912724082885) (lf 87963077885960) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317723467824) (lf 882798990016725014) (lf 202317723467824) (lf 202317723467824)) (lf 3408255))) (node (node (node (lf 1204363) (lf 136348770959424) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 112155286896704) (lf 7449485359) (lf 7449485359)) (node (lf 1728711) (lf 909835981346619400) (lf 1728711) (lf 1728711)) (node (lf 3383707) (lf 7674737335355692335136) (lf 3383707) (lf 3383707))) (node (node (lf 1187979) (lf 1026904284635545624) (lf 1187979) (lf 1187979)) (node (lf 1414164371814629402) (lf 9150593979034708475980) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709957996704) (lf 891813890684928012) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424565) (lf 891820490707484740) (lf 3424565) (lf 3424565))) (node (node (lf 1253401) (lf 131948912115756) (lf 1253401) (lf 1253401)) (node (lf 1026937276964839618) (lf 114357061681160) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407411962027) (lf 855785094202769428) (lf 131407411962027) (lf 131407411962027)) (lf 3440993)) (node (node (lf 2886000675) (lf 1026943867054456884) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 882790193923571720) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 891820483057057814) (lf 2023635) (lf 2023635)) (lf 83566776221707))) (node (node (node (lf 4630683653) (lf 1117004865827602439) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 1117015860944044096) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 1071957877390688292) (lf 3260687) (lf 3260687))) (node (node (lf 1140957193) (lf 1143997876692123672) (lf 1140957193) (lf 1140957193)) (node (lf 140200551833759) (lf 9371981933915436531796) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 792714901499068436) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 14698143899) (lf 1117015860944044076) (lf 14698143899) (lf 14698143899)) (node (lf 40136939708425) (lf 936857581996605510) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 8191246162823429537812) (lf 69826438324327) (lf 69826438324327)) (lf 3162479)) (node (node (lf 29140078338053) (lf 1144046255204073524) (lf 29140078338053) (lf 29140078338053)) (node (lf 53331750412361) (lf 747687700647411720) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 7305658335394219212826) (lf 7986798647) (lf 7986798647)) (lf 4832198663))) (node (node (node (lf 40133852274697) (lf 1117015861950873696) (lf 40133852274697) (lf 40133852274697)) (node (lf 3959873587) (lf 981901273039798344) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 828747003226963980) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 7305766428382346068006) (lf 3244315) (lf 3244315))) (node (node (lf 936845490254913676) (lf 9150593950447406153752) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 5033746499) (lf 8486529217773582450784) (lf 5033746499) (lf 5033746499)) (node (lf 16040911075) (lf 828750302298767380) (lf 16040911075) (lf 16040911075)) (lf 3457353)) (node (node (lf 2214846487) (lf 116553870213172) (lf 2214846487) (lf 2214846487)) (node (lf 129206375243971) (lf 81365337014280) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994831) (lf 891800691847462934) (lf 131407411994831) (lf 131407411994831)) (lf 3424633)) (node (node (lf 8486322024707295297670) (lf 9150593966940080570422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085556881) (lf 999890383049900040) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089087) (lf 7453340374375221149722) (lf 2089087) (lf 2089087)) (lf 126450682724363)))) (node (node (node (node (lf 286739) (lf 136348502523962) (lf 286739) (lf 286739)) (node (lf 128654337392778) (lf 136347495497786) (lf 128654337392778) (lf 128654337392778)) (node (lf 1728659) (lf 122058139484168) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 882806692772347936) (lf 3252619) (lf 3252619))) (node (node (lf 13758472325) (lf 954846689523826712) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925158) (lf 1117018059967332424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9371954918371161129118) (lf 8191102043237306908684) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375405) (lf 1071957878195994672) (lf 3375405) (lf 3375405))) (node (node (lf 10182981044251920580612) (lf 136347495383084) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 55531042086981) (lf 9372063007504822370404) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081637) (lf 8191102047635353419796) (lf 16712081637) (lf 16712081637)) (lf 3490133)) (node (node (lf 53330676293649) (lf 1117004865827602484) (lf 53330676293649) (lf 53330676293649)) (node (lf 114362968260804) (lf 96760244649992) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507124760752) (lf 882802288551657494) (lf 132507124760752) (lf 132507124760752)) (lf 3539327))) (node (node (node (lf 1597587) (lf 116553870278663) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 125351037042752) (lf 7449468967) (lf 7449468967)) (node (lf 14967005383) (lf 936859778536783880) (lf 14967005383) (lf 14967005383)) (node (lf 3260681) (lf 828753601907441700) (lf 3260681) (lf 3260681))) (node (node (lf 1695889) (lf 1026904284635594776) (lf 1695889) (lf 1695889)) (node (lf 35738356244535) (lf 9372062994310682837068) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 1071957875780075532) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 1071964475802632260) (lf 3408183) (lf 3408183))) (node (node (lf 18143619751945) (lf 1008922871206674476) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026937276964839556) (lf 936830094205911060) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130857656139946) (lf 936849887495585812) (lf 130857656139946) (lf 130857656139946)) (lf 3391845)) (node (node (lf 12013838499) (lf 1035953265466703924) (lf 12013838499) (lf 12013838499)) (node (lf 14027448523) (lf 999883785980035080) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 909835981346619414) (lf 1728691) (lf 1728691)) (lf 954846692946640920))) (node (node (node (lf 11074183301) (lf 1026937272333533268) (lf 11074183301) (lf 11074183301)) (node (lf 62125695672337) (lf 1144039658134208576) (lf 62125695672337) (lf 62125695672337)) (node (lf 1558297154224275482) (lf 8191020978444014092300) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 8191291207615796346916) (lf 3195157) (lf 3195157))) (node (node (lf 2214731785) (lf 8855355973274968883224) (lf 2214731785) (lf 2214731785)) (node (lf 139650795946142) (lf 9150666041026793046100) (lf 139650795946142) (lf 139650795946142)) (node (lf 1603345245796859940) (lf 909808493555531796) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3506497)) (node (node (lf 10805797005) (lf 1117021358502264876) (lf 10805797005) (lf 10805797005)) (node (lf 1477224663142137864) (lf 720652908340805640) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 110620845065368920025317422) (lf 8781559987581718446100) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375473)) (node (node (lf 15369281669) (lf 1026920777310076982) (lf 15369281669) (lf 15369281669)) (node (lf 62128917192781) (lf 855774093314916360) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783975) (lf 7674611231267590848538) (lf 17114783975) (lf 17114783975)) (lf 123154362794028))) (node (node (node (lf 9740205143286557491204) (lf 1117018061242564708) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1387172460461703204) (lf 1053958868151468104) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12913153249393756454942) (lf 8781343810401557757964) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244321) (lf 8781532975879558823974) (lf 3244321) (lf 3244321))) (node (node (lf 3422724115) (lf 9371972893730832941080) (lf 3422724115) (lf 3422724115)) (node (lf 13624713411) (lf 8855473106447699329120) (lf 13624713411) (lf 13624713411)) (node (lf 16040911015) (lf 7674566191972782178324) (lf 16040911015) (lf 16040911015)) (lf 3244363)) (node (node (lf 4228112411) (lf 128649974513716) (lf 4228112411) (lf 4228112411)) (node (lf 8634058124478226456714) (lf 747678904554258440) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773452463) (lf 792723697592205334) (lf 140203773452463) (lf 140203773452463)) (lf 3539321)) (node (node (lf 1450151) (lf 9150620988537844842550) (lf 1450151) (lf 1450151)) (node (lf 1008921229322190992) (lf 882798990016725000) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563509310) (lf 6125057710773940551712) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 136348502523956)))) (node (node (node (node (lf 1106053) (lf 4832362503) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 1026943867054456890) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531287650685304852) (lf 909831583300042760) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3318163) (lf 1071957877122252832) (lf 3318163) (lf 3318163))) (node (node (lf 647185) (lf 1035911484024455192) (lf 647185) (lf 647185)) (node (lf 12416639129) (lf 1144040757645852744) (lf 12416639129) (lf 12416639129)) (node (lf 193520556818464) (lf 7674611223571009454092) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522861) (lf 8191237171017337569328) (lf 3522861) (lf 3522861))) (node (node (lf 954846693886673028) (lf 125351036977196) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97926681115941660810297348) (lf 9150666053121420951658) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355549855972) (lf 7231889370199221420052) (lf 136355549855972) (lf 136355549855972)) (lf 3440987)) (node (node (lf 15100813471) (lf 1117009263874179124) (lf 15100813471) (lf 15100813471)) (node (lf 114362968211596) (lf 111055640641544) (lf 114362968211596) (lf 114362968211596)) (node (lf 974947) (lf 107764488110102) (lf 974947) (lf 974947)) (lf 9060286475))) (node (node (node (lf 872488965) (lf 125353386082376) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 981901273039798336) (lf 12819243183) (lf 12819243183)) (node (lf 1745049) (lf 5682263784414951669772) (lf 1745049) (lf 1745049)) (node (lf 3195149) (lf 7305676355290286866468) (lf 3195149) (lf 3195149))) (node (node (lf 1302663) (lf 1143997876692058136) (lf 1302663) (lf 1302663)) (node (lf 35738356211743) (lf 8412724220483030745172) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 8191210129628363997196) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 1071965575314260038) (lf 3391803) (lf 3391803))) (node (node (lf 12416458905) (lf 1144030862041055276) (lf 12416458905) (lf 12416458905)) (node (lf 12027628456416746422278) (lf 891802894025146404) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1957999) (lf 7674701299961603538964) (lf 1957999) (lf 1957999)) (lf 3539301)) (node (node (lf 15235080355) (lf 1053968763756265524) (lf 15235080355) (lf 15235080355)) (node (lf 13893198023) (lf 101165807435784) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 999913472794427414) (lf 958549) (lf 958549)) (lf 1035911486239457304))) (node (node (node (lf 1105927) (lf 1117012563684425818) (lf 1105927) (lf 1105927)) (node (lf 11216124835161333678096) (lf 1144050653250650176) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610245066907) (lf 747674506507763724) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 7305703377987562766374) (lf 3227927) (lf 3227927))) (node (node (lf 5436088337) (lf 8486457120597125791768) (lf 5436088337) (lf 5436088337)) (node (lf 175926223028272) (lf 9150593986731289870426) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 828747003763834900) (lf 15369543845) (lf 15369543845)) (lf 3195205)) (node (node (lf 1269901) (lf 1053942375476805684) (lf 1269901) (lf 1269901)) (node (lf 58829979639883) (lf 792710503452475400) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203907735787) (lf 891797393312530454) (lf 140203907735787) (lf 140203907735787)) (lf 3482023)) (node (node (lf 56628540203047) (lf 9150503894947532996662) (lf 56628540203047) (lf 56628540203047)) (node (lf 62127843385361) (lf 765703198936973320) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781943) (lf 7231916395095520575514) (lf 16577781943) (lf 16577781943)) (lf 136347495268359))) (node (node (node (lf 221195) (lf 1117024658312331376) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 1035947767908483144) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 6493974566855176880140) (lf 15101321435) (lf 15101321435)) (node (lf 3195173) (lf 8781541983078813581350) (lf 3195173) (lf 3195173))) (node (node (lf 5570224147) (lf 4832264236) (lf 5570224147) (lf 5570224147)) (node (lf 14161600707) (lf 9150639026026098540640) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 6493992585651732906004) (lf 131407143526567) (lf 131407143526567)) (lf 3391821)) (node (node (lf 6375858207) (lf 112155286896692) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921925) (lf 855765297221763080) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762365821102) (lf 936838887815544854) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3391869)) (node (node (lf 1515685) (lf 9372062982216054931510) (lf 1515685) (lf 1515685)) (node (lf 1080987069898653840) (lf 855780690384781320) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140204310257855) (lf 7305649331493499338784) (lf 140204310257855) (lf 140204310257855)) (lf 100059450884107))))) (node (node (node (node (node (lf 155653) (lf 1144014369366392843) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 116553870278714) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586627) (lf 999895880608120840) (lf 6107586627) (lf 6107586627)) (node (lf 140203706269886) (lf 7305658338692754096160) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1400971) (lf 1026904284635430936) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578646) (lf 1026943867054456904) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862815) (lf 7453205258689818394636) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 891813892698193962) (lf 3260711) (lf 3260711))) (node (node (lf 14161240211) (lf 136347495333932) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 9150621013826612281444) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 6272640663966070390804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244369)) (node (node (lf 14966579355) (lf 126450682888244) (lf 14966579355) (lf 14966579355)) (node (lf 1495239061920104460) (lf 999880487445102600) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317723713616) (lf 936839987327189014) (lf 202317723713616) (lf 202317723713616)) (lf 3539325))) (node (node (node (lf 1204359) (lf 123151745286155) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 1117021358502264890) (lf 3288719403) (lf 3288719403)) (node (lf 14295802005) (lf 936856480001851400) (lf 14295802005) (lf 14295802005)) (node (lf 3482023) (lf 8191237162221244547104) (lf 3482023) (lf 3482023))) (node (node (lf 647199) (lf 8412535036313332006936) (lf 647199) (lf 647199)) (node (lf 34638576050203) (lf 8855392030659290234956) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321377) (lf 7674638245168773726220) (lf 15101321377) (lf 15101321377)) (node (lf 3309873) (lf 891817192172601406) (lf 3309873) (lf 3309873))) (node (node (lf 10256632912558071889926) (lf 119852807815212) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 117111747289221) (lf 90167805509640) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545428901930) (lf 7453277320681902964756) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3318163)) (node (node (lf 1335331) (lf 1080983764853276724) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 747682203089190920) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 130854232637462) (lf 679987) (lf 679987)) (lf 83565836697611))) (node (node (node (lf 2483134469) (lf 954875280248963148) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 1117012562409111616) (lf 12819226791) (lf 12819226791)) (node (lf 15101239449) (lf 6493920523659648335884) (lf 15101239449) (lf 15101239449)) (node (lf 3162383) (lf 882806693040783396) (lf 3162383) (lf 3162383))) (node (node (lf 1695919) (lf 1026904284635660312) (lf 1695919) (lf 1695919)) (node (lf 96114251527134608588390430) (lf 9371972926716181774420) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772442819) (lf 738671705165316116) (lf 15772442819) (lf 15772442819)) (node (lf 3244351) (lf 7674737355146901635140) (lf 3244351) (lf 3244351))) (node (node (lf 10404224882845061103626) (lf 1144034160575987756) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15503777987) (lf 114361558278224) (lf 15503777987) (lf 15503777987)) (node (lf 62129856897103) (lf 8781532965983954173972) (lf 62129856897103) (lf 62129856897103)) (lf 3391851)) (node (node (lf 29140078338083) (lf 1117021358502264884) (lf 29140078338083) (lf 29140078338083)) (node (lf 16040845519) (lf 936836688792256520) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 6272640667264605274138) (lf 8121147447) (lf 8121147447)) (lf 3490021387))) (node (node (node (lf 1368199) (lf 1080987064931844192) (lf 1368199) (lf 1368199)) (node (lf 3691421747) (lf 1053954470104891464) (lf 3691421747) (lf 3691421747)) (node (lf 122060489179290) (lf 1071933684510277644) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490073) (lf 936849888703545382) (lf 3490073) (lf 3490073))) (node (node (lf 11879587985) (lf 9150566928849641881624) (lf 11879587985) (lf 11879587985)) (node (lf 1597507) (lf 9371981937213971415130) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 6125039689778361270292) (lf 65427854647335) (lf 65427854647335)) (lf 3293511)) (node (node (lf 87971266199692) (lf 123151745237044) (lf 87971266199692) (lf 87971266199692)) (node (lf 113813212455107) (lf 936825693675814920) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203907735759) (lf 101165807435798) (lf 140203907735759) (lf 140203907735759)) (lf 3252619)) (node (node (lf 12282290339) (lf 9150566945342316298294) (lf 12282290339) (lf 12282290339)) (node (lf 123709085573325) (lf 891803990382395400) (lf 123709085573325) (lf 123709085573325)) (node (lf 25233924212) (lf 891813891624452122) (lf 25233924212) (lf 25233924212)) (lf 9060286516)))) (node (node (node (node (lf 155659) (lf 126450682773515) (lf 155659) (lf 155659)) (node (lf 95668988559498) (lf 126450682888250) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916691) (lf 108863999754248) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 7305703374689027883040) (lf 3195139) (lf 3195139))) (node (node (lf 9887797105876965343236) (lf 1143997876691894296) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802505339063) (lf 1035953265466703944) (lf 135802505339063) (lf 135802505339063)) (node (lf 140202699612367) (lf 7231871351402665394188) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244331) (lf 882806693846089776) (lf 3244331) (lf 3244331))) (node (node (lf 46732801155093) (lf 4832313388) (lf 46732801155093) (lf 46732801155093)) (node (lf 55530505183301) (lf 9371999957110039068772) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712081639) (lf 7305658332095684329492) (lf 16712081639) (lf 16712081639)) (lf 3391829)) (node (node (lf 53330676293663) (lf 139646433034292) (lf 53330676293663) (lf 53330676293663)) (node (lf 114912724082829) (lf 90162369576968) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194321) (lf 891806189405683734) (lf 16175194321) (lf 16175194321)) (lf 3441023))) (node (node (node (lf 1335435) (lf 139646432968715) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 116553870278720) (lf 3154468903) (lf 3154468903)) (node (lf 1827015) (lf 936857579513495560) (lf 1827015) (lf 1827015)) (node (lf 3178761) (lf 8191246169420499304480) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 1116976278525132824) (lf 1187975) (lf 1187975)) (node (lf 1414164371814563866) (lf 9150611993433217990732) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 909828289194442764) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 909834889216999492) (lf 3473717) (lf 3473717))) (node (node (lf 18143619768341) (lf 136347495497772) (lf 18143619768341) (lf 18143619768341)) (node (lf 954875284410613892) (lf 666609718516678668) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407411765419) (lf 882806691967041556) (lf 131407411765419) (lf 131407411765419)) (lf 3490145)) (node (node (lf 3422871587) (lf 1035951066443415604) (lf 3422871587) (lf 3422871587)) (node (lf 6375989319) (lf 891797393312530440) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 936856480001851414) (lf 2023603) (lf 2023603)) (lf 83571943931928))) (node (node (node (lf 4630814725) (lf 1117004866834595916) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622125) (lf 1035953265466703936) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232909905947) (lf 7305577262904345001996) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 7305766427282834440228) (lf 3293455) (lf 3293455))) (node (node (lf 2214731789) (lf 7822338305145354944536) (lf 2214731789) (lf 2214731789)) (node (lf 105015575691422) (lf 8855491114249139077204) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603345245797105732) (lf 101165002047508) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3408193)) (node (node (lf 14698111123) (lf 1117018059967332396) (lf 14698111123) (lf 14698111123)) (node (lf 44535120453641) (lf 666609712007053320) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833839) (lf 8781541973183208931348) (lf 61030076833839) (lf 61030076833839)) (lf 3285391)) (node (node (lf 55528894341157) (lf 1144050653250650164) (lf 55528894341157) (lf 55528894341157)) (node (lf 62127843434569) (lf 765702099425329160) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114800375) (lf 6494019610548032061466) (lf 17114800375) (lf 17114800375)) (lf 112155286667275))) (node (node (node (lf 9739988966106397196292) (lf 1144037459715145824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388643) (lf 1008922871206674504) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701915) (lf 7305604284502109274124) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 7305793449980110340134) (lf 3277083) (lf 3277083))) (node (node (lf 1204243) (lf 8486529178191163850776) (lf 1204243) (lf 1204243)) (node (lf 5570617411) (lf 9150612004428334268512) (lf 5570617411) (lf 5570617411)) (node (lf 15504007367) (lf 7231844334202947633172) (lf 15504007367) (lf 15504007367)) (lf 3490121)) (node (node (lf 4228128799) (lf 119852807749684) (lf 4228128799) (lf 4228128799)) (node (lf 129207314784459) (lf 693635708220506120) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773485263) (lf 936836688792256534) (lf 140203773485263) (lf 140203773485263)) (lf 3449251)) (node (node (lf 12416508069) (lf 8486529194683838267446) (lf 12416508069) (lf 12416508069)) (node (lf 132505178579089) (lf 1071947978161569800) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826438225983) (lf 7674737332057157451802) (lf 69826438225983) (lf 69826438225983)) (lf 128651921014836)))) (node (node (node (node (lf 548883) (lf 136347495383051) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 1117004865827602490) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 130854232637448) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 891813892027105312) (lf 3260675) (lf 3260675))) (node (node (lf 918813498284261508) (lf 981868287690702872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107989974287311026) (lf 1144039658134208584) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1843297) (lf 828755799320117260) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 7305766433879904206896) (lf 3391789) (lf 3391789))) (node (node (lf 14295408787) (lf 4832362540) (lf 14295408787) (lf 14295408787)) (node (lf 55530505150469) (lf 9150639029324633423974) (lf 55530505150469) (lf 55530505150469)) (node (lf 1974501) (lf 8781397857995132813332) (lf 1974501) (lf 1974501)) (lf 3539285)) (node (node (lf 10625612834976808763408) (lf 1008922871206674484) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 936861435992506508) (lf 12348211208) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974965) (lf 891809487940616214) (lf 974965) (lf 974965)) (lf 83571943604235))) (node (node (node (lf 1597603) (lf 116557292929096) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 131948912115776) (lf 7449600047) (lf 7449600047)) (node (lf 135254830104774) (lf 1071967769371164680) (lf 135254830104774) (lf 135254830104774)) (node (lf 3293449) (lf 7231871364596804927524) (lf 3293449) (lf 3293449))) (node (node (lf 1302667) (lf 1035911484024553496) (lf 1302667) (lf 1302667)) (node (lf 35738356244527) (lf 8855419056655101018196) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913024067) (lf 7305766414088694906892) (lf 6913024067) (lf 6913024067)) (node (lf 3424567) (lf 909835988728627270) (lf 3424567) (lf 3424567))) (node (node (lf 1261025489527668744) (lf 1035944469373550636) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1630279) (lf 114357061681174) (lf 1630279) (lf 1630279)) (node (lf 130857655943338) (lf 999900282278887444) (lf 130857655943338) (lf 130857655943338)) (lf 3424613)) (node (node (lf 15235063971) (lf 1053967664244621364) (lf 15235063971) (lf 15235063971)) (node (lf 14027448519) (lf 738678302235164680) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 936857579513495574) (lf 135255098540210) (lf 135255098540210)) (lf 981868290710913048))) (node (node (node (lf 13221666949) (lf 1035944471588290644) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446929) (lf 1117019159478976576) (lf 62126769446929) (lf 62126769446929)) (node (lf 1558297154224209946) (lf 8781316788803793485836) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 828755801064947750) (lf 3227925) (lf 3227925))) (node (node (lf 3288473609) (lf 9150503878454858579992) (lf 3288473609) (lf 3288473609)) (node (lf 1144019320927797406) (lf 9372026969911710318676) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789637) (lf 936830091722407956) (lf 15369789637) (lf 15369789637)) (lf 3522881)) (node (node (lf 1319067) (lf 1117024657037197356) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 738667307118723080) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332567638062) (lf 8191291198819703324692) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3408241)) (node (node (lf 125355399856260) (lf 1035927976699035702) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843418129) (lf 882795691481792520) (lf 62127843418129) (lf 62127843418129)) (node (lf 2089207) (lf 8191120065332397817882) (lf 2089207) (lf 2089207)) (lf 123151745122315))) (node (node (node (lf 9740205143287027277830) (lf 1117019160485757030) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1387172460461703188) (lf 1080980466318344264) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 105785658228184424664121374) (lf 6051252709085342334988) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 7453376409769309945894) (lf 3277089) (lf 3277089))) (node (node (lf 5570207763) (lf 9150638986443679940632) (lf 5570207763) (lf 5570207763)) (node (lf 14161584323) (lf 9150621011627589025888) (lf 14161584323) (lf 14161584323)) (node (lf 16577781959) (lf 8191075026037589147668) (lf 16577781959) (lf 16577781959)) (lf 3260747)) (node (node (lf 6375596059) (lf 131948912050228) (lf 6375596059) (lf 6375596059)) (node (lf 8634058123378647646346) (lf 765693303332175880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9372026984762366017742) (lf 101166075904022) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3187075)) (node (node (lf 1515687) (lf 9371981917422762115126) (lf 1515687) (lf 1515687)) (node (lf 1080978823360118928) (lf 891806189405683720) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1720444884026638398) (lf 6493992592248802672672) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 136347495333899)))) (node (node (node (node (lf 1138821) (lf 9060286528) (lf 1138821) (lf 1138821)) (node (lf 1351106279510458404) (lf 1035951066443415610) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12544308434414017740820) (lf 999903577189629960) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326211) (lf 7305766425083811184672) (lf 3326211) (lf 3326211))) (node (node (lf 253963) (lf 1080947480969248792) (lf 253963) (lf 253963)) (node (lf 16711622839) (lf 1117021358502264904) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457250336) (lf 8191120057635816423436) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 7453376415266868084784) (lf 3178801) (lf 3178801))) (node (node (lf 30238247673875) (lf 131948912050220) (lf 30238247673875) (lf 30238247673875)) (node (lf 117111747289283) (lf 9372063010803357253738) (lf 117111747289283) (lf 117111747289283)) (node (lf 1925227) (lf 7305676346494193844244) (lf 1925227) (lf 1925227)) (lf 3490139)) (node (node (lf 10805780625) (lf 1144030862041055284) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 114354578178056) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 108863999754262) (lf 974931) (lf 974931)) (lf 112159246352395))) (node (node (node (lf 1409359877) (lf 126452897726536) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 1026937269984591936) (lf 16040468655) (lf 16040468655)) (node (lf 2040033) (lf 5903624713299868942348) (lf 2040033) (lf 2040033)) (node (lf 3244301) (lf 828759099465662500) (lf 3244301) (lf 3244301))) (node (node (lf 1433735) (lf 918817891968155672) (lf 1433735) (lf 1433735)) (node (lf 69823350956087) (lf 8486511196778003169364) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 8191246158425383026700) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 936859785516154954) (lf 3473723) (lf 3473723))) (node (node (lf 101165808427156) (lf 1026940568519524396) (lf 101165808427156) (lf 101165808427156)) (node (lf 98531217785703672605851654) (lf 101166210785318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929895) (lf 7305793440084505690132) (lf 62129856929895) (lf 62129856929895)) (lf 3359079)) (node (node (lf 12013887651) (lf 1080990361923141684) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 855771894291628040) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 6272613645666841002010) (lf 958517) (lf 958517)) (lf 1080947480969019399))) (node (node (node (lf 73735) (lf 1026943869403299936) (lf 73735) (lf 73735)) (node (lf 16174686383) (lf 954875276826345544) (lf 16174686383) (lf 16174686383)) (node (lf 122610245001371) (lf 765688905285681164) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 855785095410728998) (lf 3277079) (lf 3277079))) (node (node (lf 5436219409) (lf 8855392002071987912728) (lf 5436219409) (lf 5436219409)) (node (lf 175926223028256) (lf 8486529214475047567450) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909249589412) (lf 7305604288900155785236) (lf 125909249589412) (lf 125909249589412)) (lf 3162439)) (node (node (lf 10805747853) (lf 1080963973643681844) (lf 10805747853) (lf 10805747853)) (node (lf 99739700883462732043010058) (lf 101164465094664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090831) (lf 936833390257324054) (lf 132507192090831) (lf 132507192090831)) (lf 3539313)) (node (node (lf 10846928735012479320070) (lf 8486457137089800208438) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 101553310987325458780586000) (lf 792724797103849480) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023607) (lf 7305703371390492999706) (lf 2023607) (lf 2023607)) (lf 136348502523948))) (node (node (node (lf 352267) (lf 1144046255204073483) (lf 352267) (lf 352267)) (node (lf 30239992635415) (lf 1053962166686400584) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202833862875) (lf 828750301761896460) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 828759099868315690) (lf 3227941) (lf 3227941))) (node (node (lf 10403094675) (lf 116553870114860) (lf 10403094675) (lf 10403094675)) (node (lf 15235342531) (lf 9150666047623862812768) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 828752501322055700) (lf 127008828350631) (lf 127008828350631)) (lf 3457357)) (node (node (lf 10805829787) (lf 116553870278708) (lf 10805829787) (lf 10805829787)) (node (lf 44535388921869) (lf 882786895388639240) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762097385646) (lf 999889283538255894) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3416479)) (node (node (lf 1515697) (lf 116553870213178) (lf 1515697) (lf 1515697)) (node (lf 1728595) (lf 882802288551657480) (lf 1728595) (lf 1728595)) (node (lf 140203773386943) (lf 7674584212968361459744) (lf 140203773386943) (lf 140203773386943)) (lf 100059853537291))))) (node (node (node (node (node (lf 286725) (lf 4295442443) (lf 286725) (lf 286725)) (node (lf 58827831861283) (lf 119852807815226) (lf 58827831861283) (lf 58827831861283)) (node (lf 1745107) (lf 1071953475719790600) (lf 1745107) (lf 1745107)) (node (lf 1148553160883421374) (lf 7674593220167616217120) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1663115) (lf 1035911484024389656) (lf 1663115) (lf 1663115)) (node (lf 105015777091763) (lf 1053965465221333064) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967070927) (lf 7674566187574735667212) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 7305766430581369323562) (lf 3309863) (lf 3309863))) (node (node (lf 945853788618653843) (lf 139646432870444) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 46734143692867) (lf 9371981942711529554020) (lf 46734143692867) (lf 46734143692867)) (node (lf 16175128805) (lf 6494001592850987663380) (lf 16175128805) (lf 16175128805)) (lf 3293521)) (node (node (lf 14966841503) (lf 128649974579252) (lf 14966841503) (lf 14966841503)) (node (lf 1495237412451287052) (lf 1071938082556772360) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317723713584) (lf 999890383049900054) (lf 202317723713584) (lf 202317723713584)) (lf 3359103))) (node (node (node (lf 1335431) (lf 131950455947328) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 1117024657037197370) (lf 3288719399) (lf 3288719399)) (node (lf 117112082825364) (lf 999906875724562440) (lf 117112082825364) (lf 117112082825364)) (node (lf 3514795) (lf 8781532972581023940640) (lf 3514795) (lf 3514795))) (node (node (lf 647215) (lf 83567716024344) (lf 647215) (lf 647215)) (node (lf 32439015923739) (lf 9150539935839179931724) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025113761) (lf 8191147079233580695564) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 936853188446388286) (lf 3375413) (lf 3375413))) (node (node (lf 10256632915856673923078) (lf 123151745351724) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125907840311429) (lf 12348989448) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630361895557480490) (lf 7674638249566820237332) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3342687)) (node (node (lf 2617548835) (lf 1117012562409111604) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 765696601867108360) (lf 5302214727) (lf 5302214727)) (node (lf 13651122103079349665842) (lf 891817184522125334) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 83571943833624))) (node (node (node (lf 4630618117) (lf 1008918475777507404) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 1026943867054456896) (lf 16040452263) (lf 16040452263)) (node (lf 16711852185) (lf 828743704692031500) (lf 16711852185) (lf 16711852185)) (node (lf 3211535) (lf 891813892295540772) (lf 3211535) (lf 3211535))) (node (node (lf 7600842271574581133446) (lf 1080947480969412632) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96114251522628260181950494) (lf 8634112170965712289876) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442787) (lf 747678904554274836) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 8191246189211708604484) (lf 3309887) (lf 3309887))) (node (node (lf 10404368998033136959498) (lf 1026943867054456876) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1035941177349128326) (lf 909831586185822270) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856897071) (lf 7453376399873705295892) (lf 62129856897071) (lf 62129856897071)) (lf 3441003)) (node (node (lf 55528357404707) (lf 1144042956669141044) (lf 55528357404707) (lf 55528357404707)) (node (lf 1712209) (lf 999887084514967560) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 828753601236353050) (lf 8523800679) (lf 8523800679)) (lf 3892674571))) (node (node (node (lf 1630343) (lf 1080987063388209163) (lf 1630343) (lf 1630343)) (node (lf 3959857203) (lf 1080976068271767624) (lf 3959857203) (lf 3959857203)) (node (lf 120410617757850) (lf 6125012663782550487052) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162395) (lf 999900283486847014) (lf 3162395) (lf 3162395))) (node (node (lf 14027071633) (lf 9371927857734559154200) (lf 14027071633) (lf 14027071633)) (node (lf 4765294659) (lf 9150666044325327929434) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 6272613642368306118676) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342663)) (node (node (lf 1302559) (lf 136347495383092) (lf 1302559) (lf 1302559)) (node (lf 120410416455883) (lf 999876089398525960) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735727) (lf 855771894291628054) (lf 140203907735727) (lf 140203907735727)) (lf 3375481)) (node (node (lf 12282355879) (lf 8412724203990356328502) (lf 12282355879) (lf 12282355879)) (node (lf 132505178595533) (lf 909818389160312840) (lf 132505178595533) (lf 132505178595533)) (node (lf 2039993) (lf 909828290133966874) (lf 2039993) (lf 2039993)) (lf 123154362794036)))) (node (node (node (node (lf 286731) (lf 131948912001035) (lf 286731) (lf 286731)) (node (lf 1053937981793255562) (lf 128649974579258) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1794259) (lf 111063023042568) (lf 1794259) (lf 1794259)) (node (lf 3219847) (lf 7674638256163890004000) (lf 3219847) (lf 3219847))) (node (node (lf 81000834017446539126980612) (lf 83567715975192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015642841255) (lf 1053967664244621384) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114587343) (lf 7305658327697637818380) (lf 17114587343) (lf 17114587343)) (node (lf 3260715) (lf 891813893100847152) (lf 3260715) (lf 3260715))) (node (node (lf 46732801122309) (lf 119852807700524) (lf 46732801122309) (lf 46732801122309)) (node (lf 55531042054213) (lf 9150666049822886068324) (lf 55531042054213) (lf 55531042054213)) (node (lf 1974503) (lf 7453232284685629177876) (lf 1974503) (lf 1974503)) (lf 3424597)) (node (node (lf 53328528744465) (lf 1053954470104891444) (lf 53328528744465) (lf 53328528744465)) (node (lf 112713566560397) (lf 91262015422472) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194289) (lf 936842186350477334) (lf 16175194289) (lf 16175194289)) (lf 3473791))) (node (node (node (lf 1597579) (lf 112159246352456) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 119852807815232) (lf 4228243499) (lf 4228243499)) (node (lf 2023647) (lf 999907975236206600) (lf 2023647) (lf 2023647)) (node (lf 3211529) (lf 8781541979780278698016) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 83567716073496) (lf 1302673) (lf 1302673)) (node (lf 1414162721943142426) (lf 9150639015030982262860) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 936849886958714892) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 936856486981271620) (lf 3522869) (lf 3522869))) (node (node (lf 13745439023113) (lf 139646433034284) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026932878448541828) (lf 765688910319009804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 129207851638955) (lf 891813891221798932) (lf 129207851638955) (lf 129207851638955)) (lf 3514795)) (node (node (lf 6644097059) (lf 1053965465221333044) (lf 6644097059) (lf 6644097059)) (node (lf 7449731143) (lf 909811792090447880) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 999906875724562454) (lf 1859795) (lf 1859795)) (lf 83571943997464))) (node (node (node (lf 11074117765) (lf 1117004867103031372) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446959) (lf 1080989262411497536) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232909840411) (lf 7453151215494289850380) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7674728330355460833316) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 8265060162915189489688) (lf 3288473613) (lf 3288473613)) (node (lf 139650796011694) (lf 9150639019429028773972) (lf 139650796011694) (lf 139650796011694)) (node (lf 1603345245797105700) (lf 882786895388655636) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3440961)) (node (node (lf 981871590588432522) (lf 1053968763756265516) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120437257) (lf 76967290437640) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 7674755343157132083220) (lf 69826438291535) (lf 69826438291535)) (lf 3309935)) (node (node (lf 10773348923200854310916) (lf 1116992771199549494) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53331750395977) (lf 792723697592205320) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040055) (lf 828755800259641370) (lf 2040055) (lf 2040055)) (lf 116557292929068))) (node (node (node (lf 79791760533807327459983364) (lf 1144037459110920203) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 1026937269984591944) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701903) (lf 7453178237092054122508) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178785) (lf 7674728331454972461094) (lf 3178785) (lf 3178785))) (node (node (lf 1543675923) (lf 8855464059666025971736) (lf 1543675923) (lf 1543675923)) (node (lf 6644359235) (lf 9371972933313251541088) (lf 6644359235) (lf 6644359235)) (node (lf 16577847527) (lf 7305631310497920057364) (lf 16577847527) (lf 16577847527)) (lf 3162443)) (node (node (lf 6375612447) (lf 125351036977204) (lf 6375612447) (lf 6375612447)) (node (lf 8043708269824413548682) (lf 720657306387382280) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773485231) (lf 999887084514967574) (lf 140203773485231) (lf 140203773485231)) (lf 3473785)) (node (node (lf 1368229) (lf 8855464076158700388406) (lf 1368229) (lf 1368229)) (node (lf 132506252353681) (lf 792726996127137800) (lf 132506252353681) (lf 132506252353681)) (node (lf 1720444884563640414) (lf 8191291202118238208026) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 128652189450292)))) (node (node (node (node (lf 548899) (lf 136348770959418) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 1117009263874179130) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 882809985133166600) (lf 46734814781461) (lf 46734814781461)) (node (lf 3285391) (lf 936849888300892192) (lf 3285391) (lf 3285391))) (node (node (lf 139275) (lf 1008889885857579032) (lf 139275) (lf 139275)) (node (lf 1107986675685277862) (lf 1053968763756265544) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332689952801) (lf 7010528436916257636364) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440941) (lf 7305793455477668479024) (lf 3440941) (lf 3440941))) (node (node (lf 14295441557) (lf 116553870213164) (lf 14295441557) (lf 14295441557)) (node (lf 97926090784102505085681668) (lf 9150666050922397696102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040037) (lf 6494019607249497178132) (lf 2040037) (lf 2040037)) (lf 3359067)) (node (node (lf 10625756950164884619280) (lf 1026937269984591924) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114362968260748) (lf 107756703105032) (lf 114362968260748) (lf 114362968260748)) (node (lf 958563) (lf 936845484885409814) (lf 958563) (lf 958563)) (lf 9060057099))) (node (node (node (lf 7158066364012550996100) (lf 116553870278667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 136347495497792) (lf 11879702699) (lf 11879702699)) (node (lf 1843413) (lf 999913472794427400) (lf 1843413) (lf 1843413)) (node (lf 3326217) (lf 7305658340891777351716) (lf 3326217) (lf 3326217))) (node (node (lf 1433739) (lf 1080947480969347096) (lf 1433739) (lf 1433739)) (node (lf 69823350956091) (lf 9150566961834990714964) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 7453340366678639755276) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 936857586492899398) (lf 3522871) (lf 3522871))) (node (node (lf 10805780629) (lf 1080980466318344236) (lf 10805780629) (lf 10805780629)) (node (lf 56629748359235) (lf 765696606900404250) (lf 56629748359235) (lf 56629748359235)) (node (lf 129207784521898) (lf 1071957876316946452) (lf 129207784521898) (lf 129207784521898)) (lf 3457381)) (node (node (lf 11476983971) (lf 1117018059967332404) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 747685501624123400) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 999907975236206614) (lf 991349) (lf 991349)) (lf 1008889888475185176))) (node (node (node (lf 13221798021) (lf 1117009264881107028) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681342992) (lf 1117021358502264896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558295504352788506) (lf 720652908340887564) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391))) (node (node (lf 5435957257) (lf 8043735262827291246616) (lf 5435957257) (lf 5435957257)) (node (lf 1144019320927797406) (lf 9372062998708729348180) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789605) (lf 999880487445118996) (lf 15369789605) (lf 15369789605)) (lf 3547567)) (node (node (lf 10403094669) (lf 1144050653250650156) (lf 10403094669) (lf 10403094669)) (node (lf 58829174317131) (lf 747674506507681800) (lf 58829174317131) (lf 58829174317131)) (node (lf 110621361578709332299202606) (lf 8781587009179482718228) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3441009)) (node (node (lf 30239724199971) (lf 1116992771199664182) (lf 30239724199971) (lf 30239724199971)) (node (lf 62128917192777) (lf 936838887815544840) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114783927) (lf 8781415875692177211418) (lf 17114783927) (lf 17114783927)) (lf 125353386082348))) (node (node (node (lf 1138699) (lf 1117021359509012586) (lf 1138699) (lf 1138699)) (node (lf 11363716796102272647188) (lf 1117009263874179144) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12913288357932668928030) (lf 6125039685380314759180) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326241) (lf 7674737338654227218470) (lf 3326241) (lf 3326241))) (node (node (lf 1812127763) (lf 9150666008041444212760) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 9371981940512506298464) (lf 15235326147) (lf 15235326147)) (node (lf 15503777959) (lf 8781370836397368541204) (lf 15503777959) (lf 15503777959)) (lf 3293515)) (node (node (lf 4228112407) (lf 136347495432244) (lf 4228112407) (lf 4228112407)) (node (lf 8634058124478159274122) (lf 792714901499052040) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372026984762366017710) (lf 882795691481792534) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3219847)) (node (node (lf 12416589989) (lf 9150639002936354357302) (lf 12416589989) (lf 12416589989)) (node (lf 8855446076609906966672) (lf 999892582073188360) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140204310388959) (lf 828752502127362080) (lf 140204310388959) (lf 140204310388959)) (lf 136348770959412)))) (node (node (node (node (lf 1204357) (lf 112155286831115) (lf 1204357) (lf 1204357)) (node (lf 1351106279510458380) (lf 1117015860944044090) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1531287650685190164) (lf 1071961172301299720) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3350935) (lf 7305793446681575456800) (lf 3350935) (lf 3350935))) (node (node (lf 385035) (lf 1116976278525083672) (lf 385035) (lf 385035)) (node (lf 136901614297241) (lf 1117024657037197384) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401457250336) (lf 8781415867995595816972) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211569) (lf 7674737344151785357360) (lf 3211569) (lf 3211569))) (node (node (lf 30238650343447) (lf 136347495432236) (lf 30238650343447) (lf 30238650343447)) (node (lf 125907840311491) (lf 9372063014101892137072) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076604459) (lf 828759098391920660) (lf 61030076604459) (lf 61030076604459)) (lf 3162463)) (node (node (lf 15100813465) (lf 1026940568519524404) (lf 15100813465) (lf 15100813465)) (node (lf 5436465227) (lf 122052099096584) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 111063023042582) (lf 974899) (lf 974899)) (lf 123154362793995))) (node (node (node (lf 2483101701) (lf 136348502523976) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 1035944469373550656) (lf 11745452199) (lf 11745452199)) (node (lf 1843353) (lf 6051198665889813790732) (lf 1843353) (lf 1843353)) (node (lf 3260685) (lf 7231916400593078714404) (lf 3260685) (lf 3260685))) (node (node (lf 1695879) (lf 954846689523990552) (lf 1695879) (lf 1695879)) (node (lf 69823350956063) (lf 9150593983432754987092) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772475619) (lf 8191291194421656813580) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 999913478834339920) (lf 3506491) (lf 3506491))) (node (node (lf 1269787) (lf 1035947767908483116) (lf 1269787) (lf 1269787)) (node (lf 12027736546106405347334) (lf 909820591069544490) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826572574827) (lf 7453367392674450538516) (lf 69826572574827) (lf 69826572574827)) (lf 3424615)) (node (node (lf 15235113123) (lf 1117019159478976564) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 882793492458504200) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 7231844337501482516506) (lf 2023543) (lf 2023543)) (lf 1080947482513244184))) (node (node (node (lf 188423) (lf 1026943867054456843) (lf 188423) (lf 188423)) (node (lf 16174686353) (lf 981896874993221704) (lf 16174686353) (lf 16174686353)) (node (lf 120410684874907) (lf 101164465176588) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 882806693175001126) (lf 3293463) (lf 3293463))) (node (node (lf 10805715085) (lf 9150539907251877609496) (lf 10805715085) (lf 10805715085)) (node (lf 1441187619047604256) (lf 8855464095949909688410) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 7674539170375017906196) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 1319061) (lf 1116992771199516724) (lf 1319061) (lf 1319061)) (node (lf 99740291179273090748661770) (lf 882782497342062600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090799) (lf 738678302235164694) (lf 132507192090799) (lf 132507192090799)) (lf 3359091)) (node (node (lf 10847144907794593103878) (lf 8855392018564662329398) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 101553901283135817486237712) (lf 101166210138120) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 206716307161204) (lf 8191147086930162090010) (lf 206716307161204) (lf 206716307161204)) (lf 136348770959404))) (node (node (node (lf 614411) (lf 1144050653854679160) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 1080983764853276744) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 7010483400919983849484) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 7231916403891613597738) (lf 3162407) (lf 3162407))) (node (node (lf 12013707411) (lf 126450682724396) (lf 12013707411) (lf 12013707411)) (node (lf 14161633475) (lf 9372026976508780085344) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 7305649324896429572116) (lf 135805726941351) (lf 135805726941351)) (lf 3490125)) (node (node (lf 12819112095) (lf 119852807815220) (lf 12819112095) (lf 12819112095)) (node (lf 42336231399437) (lf 891794094777597960) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372022478413690945710) (lf 101166210138134) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3441021)) (node (node (lf 101166882275492) (lf 119852807749690) (lf 101166882275492) (lf 101166882275492)) (node (lf 6107603027) (lf 891809487940616200) (lf 6107603027) (lf 6107603027)) (node (lf 140204243271902) (lf 6494001599448057430048) (lf 140204243271902) (lf 140204243271902)) (lf 100064618414134))))) (node (node (node (node (node (lf 548869) (lf 123154362794042) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 123151745351738) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 104465953177608) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 7305676353091263610912) (lf 3162371) (lf 3162371))) (node (node (lf 1155085) (lf 1080947480969183256) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 1080987063388209224) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114587355) (lf 828752500785184780) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 7674737340853250474026) (lf 3326247) (lf 3326247))) (node (node (lf 1220629) (lf 1116992771199516716) (lf 1220629) (lf 1220629)) (node (lf 55530505150531) (lf 8855491123045232099428) (lf 55530505150531) (lf 55530505150531)) (node (lf 16711999717) (lf 828753600833699860) (lf 16711999717) (lf 16711999717)) (lf 3342673)) (node (node (lf 1318945) (lf 131948912115764) (lf 1318945) (lf 1318945)) (node (lf 1495239061920055308) (lf 84664140349448) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792661942320) (lf 101166478606358) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3383707))) (node (node (node (lf 1597575) (lf 131948912050187) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 1144050653250650170) (lf 4228259887) (lf 4228259887)) (node (lf 1827027) (lf 1071964470836232200) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 7453376406470775062560) (lf 3547567) (lf 3547567))) (node (node (lf 81605370723245044590002182) (lf 954846689523875864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1414164371814629418) (lf 9150566957436944203852) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101206689) (lf 882806691430170636) (lf 15101206689) (lf 15101206689)) (node (lf 3391797) (lf 1071961177267748926) (lf 3391797) (lf 3391797))) (node (node (lf 10256632915856606773254) (lf 125351037042732) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377182341) (lf 108859503460360) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411962059) (lf 8781442893991406600212) (lf 131407411962059) (lf 131407411962059)) (lf 3408225)) (node (node (lf 2885984291) (lf 1144034160575987764) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 101165404733448) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 999903577189629974) (lf 2023651) (lf 2023651)) (lf 83571943882776))) (node (node (node (lf 2483200005) (lf 1026932874287022156) (lf 2483200005) (lf 2483200005)) (node (lf 16040583343) (lf 1035951066443415616) (lf 16040583343) (lf 16040583343)) (node (lf 136354475966616) (lf 7010429357724455305228) (lf 136354475966616) (lf 136354475966616)) (node (lf 3244303) (lf 936849888569327652) (lf 3244303) (lf 3244303))) (node (node (lf 1187857) (lf 1116976278525247512) (lf 1187857) (lf 1187857)) (node (lf 140200551833775) (lf 8855473099850629562452) (lf 140200551833775) (lf 140200551833775)) (node (lf 8634112179769926238370) (lf 765693303332192276) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 8191291225207982391364) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 1080987063388209196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535120453701) (lf 936856482484977732) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574767) (lf 7674737328758622568468) (lf 69826572574767) (lf 69826572574767)) (lf 3457387)) (node (node (lf 55528894275619) (lf 1117024657037197364) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535523156041) (lf 1071944679626637320) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800631) (lf 7231871359099246788634) (lf 8523800631) (lf 8523800631)) (lf 4295327755))) (node (node (node (lf 40133852209157) (lf 1117015860944044039) (lf 40133852209157) (lf 40133852209157)) (node (lf 3557187619) (lf 1117004865827602504) (lf 3557187619) (lf 3557187619)) (node (lf 999919527894007962) (lf 6272586616372495335436) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 1071957877524906022) (lf 3195163) (lf 3195163))) (node (node (lf 14027202705) (lf 8855446045267516456984) (lf 14027202705) (lf 14027202705)) (node (lf 5033730115) (lf 9372063002007264231514) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 6493974571253223391252) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408201)) (node (node (lf 2214846491) (lf 4832362548) (lf 2214846491) (lf 2214846491)) (node (lf 129206509478091) (lf 1071933684510195720) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773485287) (lf 882793492458504214) (lf 140203773485287) (lf 140203773485287)) (lf 3408249)) (node (node (lf 15503646887) (lf 8486511180285328752694) (lf 15503646887) (lf 15503646887)) (node (lf 132506252353741) (lf 936839987327189000) (lf 132506252353741) (lf 132506252353741)) (node (lf 3113076) (lf 936849887898239002) (lf 3113076) (lf 3113076)) (lf 126452897726516)))) (node (node (node (node (lf 548875) (lf 136347495383047) (lf 548875) (lf 548875)) (node (lf 128654538793098) (lf 131948912115770) (lf 128654538793098) (lf 128654538793098)) (node (lf 1728707) (lf 114361557975048) (lf 1728707) (lf 1728707)) (node (lf 3227907) (lf 855785095008075808) (lf 3227907) (lf 3227907))) (node (node (lf 13758505101) (lf 918817891967991832) (lf 13758505101) (lf 13758505101)) (node (lf 855785096552530086) (lf 1080989262411497544) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 17114587295) (lf 7453232280287582666764) (lf 17114587295) (lf 17114587295)) (node (lf 3309867) (lf 936849889374634032) (lf 3309867) (lf 3309867))) (node (node (lf 10182836929063844724740) (lf 123151745237036) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 55530236715013) (lf 9372026978707803340900) (lf 55530236715013) (lf 55530236715013)) (node (lf 2040039) (lf 7674593213570546450452) (lf 2040039) (lf 2040039)) (lf 3473749)) (node (node (lf 53330676293657) (lf 1080976068271767604) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912724033677) (lf 93461307113480) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174948529) (lf 101166881308694) (lf 16174948529) (lf 16174948529)) (lf 3506559))) (node (node (node (lf 1335443) (lf 112155286896651) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 123151745351744) (lf 4228243495) (lf 4228243495)) (node (lf 2023623) (lf 1071965570347876360) (lf 2023623) (lf 2023623)) (node (lf 3227913) (lf 7674755349754201849888) (lf 3227913) (lf 3227913))) (node (node (lf 1433745) (lf 1008889885857677336) (lf 1433745) (lf 1433745)) (node (lf 1564735) (lf 9150666036628746534988) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 999900281742016524) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 999906881764573252) (lf 3359031) (lf 3359031))) (node (node (lf 18143619768329) (lf 1117004865827602476) (lf 18143619768329) (lf 18143619768329)) (node (lf 1026937276495052932) (lf 891794097932124180) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130857656139978) (lf 909828289731313684) (lf 130857656139978) (lf 130857656139978)) (lf 3375461)) (node (node (lf 11476967587) (lf 1117015860944044084) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 936833390257324040) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 1071964470836232214) (lf 1859763) (lf 1859763)) (lf 918817895927611416))) (node (node (node (lf 13221601413) (lf 1008922873824018516) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446957) (lf 1117018059967332416) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154224275530) (lf 7674512144379207122956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 7674737337554715590692) (lf 3178773) (lf 3178773))) (node (node (lf 5435957261) (lf 8412634115505134338072) (lf 5435957261) (lf 5435957261)) (node (lf 139650796011678) (lf 9371999948313946046548) (lf 139650796011678) (lf 139650796011678)) (node (lf 13134604253569890156580) (lf 891794094777614356) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473729)) (node (node (lf 10805797013) (lf 1117019159478976556) (lf 10805797013) (lf 10805797013)) (node (lf 1477224663142154308) (lf 693631310173929480) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 69826438291503) (lf 8191264177221939052564) (lf 69826438291503) (lf 69826438291503)) (lf 3342703)) (node (node (lf 15369281699) (lf 1116992771199598646) (lf 15369281699) (lf 15369281699)) (node (lf 62127843418185) (lf 101166075904008) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130743) (lf 7010528444612839030810) (lf 16712130743) (lf 16712130743)) (lf 119852807585803))) (node (node (node (lf 9740205138888510980100) (lf 1117018060974129252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100067571941522) (lf 1035944469373550664) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825498701855) (lf 8191048000041778364428) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211553) (lf 8191237165519779430438) (lf 3211553) (lf 3211553))) (node (node (lf 1812111379) (lf 9150611964845915668504) (lf 1812111379) (lf 1812111379)) (node (lf 13356277955) (lf 8634112177562782056544) (lf 13356277955) (lf 13356277955)) (node (lf 16040911047) (lf 7453205263087864905748) (lf 16040911047) (lf 16040911047)) (lf 3195211)) (node (node (lf 2080595991) (lf 126450682822708) (lf 2080595991) (lf 2080595991)) (node (lf 8634004080183119200394) (lf 738671705165299720) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773452495) (lf 747687700647411734) (lf 140203773452495) (lf 140203773452495)) (lf 3506553)) (node (node (lf 12416589991) (lf 9150611981338590085174) (lf 12416589991) (lf 12416589991)) (node (lf 1080987069898670284) (lf 101166478606344) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1720444884563640382) (lf 8781650062872800903194) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 136347495333895)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432919563) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1117012562409111610) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531287650685304900) (lf 891817184522125320) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3293443) (lf 999900283084193824) (lf 3293443) (lf 3293443))) (node (node (lf 253969) (lf 1026904284635496472) (lf 253969) (lf 253969)) (node (lf 1107989974287311014) (lf 1117019159478976584) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 193520556818512) (lf 7453250294686092181516) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457325) (lf 7674728336952530599984) (lf 3457325) (lf 3457325))) (node (node (lf 14295408773) (lf 119852807749676) (lf 14295408773) (lf 14295408773)) (node (lf 97926681079912863791333380) (lf 9372063008604333998182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2040049) (lf 828755799856988180) (lf 2040049) (lf 2040049)) (lf 3391835)) (node (node (lf 87046201075363972919787536) (lf 1053958868151468084) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713499443340) (lf 108856348950536) (lf 112713499443340) (lf 112713499443340)) (node (lf 958515) (lf 104465953177622) (lf 958515) (lf 958515)) (lf 100064618266635))) (node (node (node (lf 1089541) (lf 123154362794056) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 1117004865827602496) (lf 11879702695) (lf 11879702695)) (node (lf 2040021) (lf 666609712141336588) (lf 2040021) (lf 2040021)) (node (lf 3178765) (lf 828755800930730020) (lf 3178765) (lf 3178765))) (node (node (lf 1695883) (lf 1116976278525181976) (lf 1695883) (lf 1695883)) (node (lf 35738356211759) (lf 9371927890719907987540) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772459235) (lf 7674701295563557027852) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 999907981276201030) (lf 3359035) (lf 3359035))) (node (node (lf 12416393365) (lf 1117009263874179116) (lf 12416393365) (lf 12416393365)) (node (lf 56630151028807) (lf 999883787524096026) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071985919098699946) (lf 7305766418486741418004) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506533)) (node (node (lf 12013854883) (lf 1144039658134208564) (lf 12013854883) (lf 12013854883)) (node (lf 16040730831) (lf 792721498568917000) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 936859778536783894) (lf 958565) (lf 958565)) (lf 1026904286984699928))) (node (node (node (lf 882795696851353733) (lf 1080983764853276683) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11216124826914795126800) (lf 1117024657037197376) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245066955) (lf 738667307118805004) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 7231916401692590342182) (lf 3211543) (lf 3211543))) (node (node (lf 3288604689) (lf 8412670144302153367576) (lf 3288604689) (lf 3288604689)) (node (lf 35738356162593) (lf 8412724223781565628506) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 1071938082556788756) (lf 125909316706469) (lf 125909316706469)) (lf 3178821)) (node (node (lf 1269909) (lf 1035927976698888244) (lf 1269909) (lf 1269909)) (node (lf 58829979623499) (lf 765688905285599240) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090855) (lf 765696601867108374) (lf 132507192090855) (lf 132507192090855)) (lf 3457393)) (node (node (lf 56628540137507) (lf 1144014369366540342) (lf 56628540137507) (lf 56628540137507)) (node (lf 53331750363153) (lf 1071946878649925640) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023655) (lf 828759098794573850) (lf 2023655) (lf 2023655)) (lf 128651921014828))) (node (node (node (lf 106507) (lf 1117024658043895920) (lf 106507) (lf 106507)) (node (lf 1387172460461588500) (lf 1026940568519524424) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12913288357382577569822) (lf 6272613637970259607564) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178789) (lf 8191246172719034187814) (lf 3178789) (lf 3178789))) (node (node (lf 3422740499) (lf 9372062965723380514840) (lf 3422740499) (lf 3422740499)) (node (lf 13624729795) (lf 8855491120846208843872) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 6125057704176870785044) (lf 131407143526599) (lf 131407143526599)) (lf 3342667)) (node (node (lf 6375596055) (lf 139646432968756) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 101165002031112) (lf 1679437) (lf 1679437)) (node (lf 8855513644349823500462) (lf 891802890870751254) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375485)) (node (node (lf 1450149) (lf 9150666024534118629430) (lf 1450149) (lf 1450149)) (node (lf 1080987069898670224) (lf 101166881308680) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140204310388927) (lf 7231862355198526914592) (lf 140204310388927) (lf 140204310388927)) (lf 139646432870411)))) (node (node (node (node (lf 1335429) (lf 119852807749643) (lf 1335429) (lf 1335429)) (node (lf 1351106279510409228) (lf 1117018059967332410) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916741) (lf 891820483057057800) (lf 14295916741) (lf 14295916741)) (node (lf 3416479) (lf 7453367399271520305184) (lf 3416479) (lf 3416479))) (node (node (lf 647179) (lf 1143997876691959832) (lf 647179) (lf 647179)) (node (lf 16711622809) (lf 1144046255204073544) (lf 16711622809) (lf 16711622809)) (node (lf 193520556703776) (lf 828759097855049740) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244337) (lf 8191246178216592326704) (lf 3244337) (lf 3244337))) (node (node (lf 84022336846697872777953286) (lf 112155286896684) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182403) (lf 81371712356360) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098570) (lf 7231916391796985692180) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3211615)) (node (node (lf 15100813457) (lf 1035947767908483124) (lf 15100813457) (lf 15100813457)) (node (lf 5436465223) (lf 130849265860616) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 114361557975062) (lf 811091) (lf 811091)) (lf 126452897726475))) (node (node (node (lf 4630585349) (lf 136348770959432) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 1117009263874179136) (lf 12819226795) (lf 12819226795)) (node (lf 2039961) (lf 6124985642184786214924) (lf 2039961) (lf 2039961)) (node (lf 3293453) (lf 7305703376888051138596) (lf 3293453) (lf 3293453))) (node (node (lf 1433759) (lf 981868287690866712) (lf 1433759) (lf 1433759)) (node (lf 69823216705591) (lf 8855464092651374805076) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 8781650055176219508748) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 7305793463174249873470) (lf 3522875) (lf 3522875))) (node (node (lf 50031738740763) (lf 1080983764853276716) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027736546106338197510) (lf 936842188833816618) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856929871) (lf 7674728321559367811092) (lf 62129856929871) (lf 62129856929871)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 1144040757645852724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972615) (lf 891800691847462920) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 7305631313796454940698) (lf 8523817079) (lf 8523817079)) (lf 1116976279532273688))) (node (node (node (lf 319495) (lf 1035951068658057312) (lf 319495) (lf 319495)) (node (lf 131953275027600) (lf 1026932871938015304) (lf 131953275027600) (lf 131953275027600)) (node (lf 122060489244874) (lf 891789696731103244) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326231) (lf 891813892429758502) (lf 3326231) (lf 3326231))) (node (node (lf 11879456909) (lf 9371900836136794882072) (lf 11879456909) (lf 11879456909)) (node (lf 1441187619047604256) (lf 9150612001129799385178) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 56631493189671) (lf 8191048004439824875540) (lf 56631493189671) (lf 56631493189671)) (lf 3227975)) (node (node (lf 1319053) (lf 4832313396) (lf 1319053) (lf 1319053)) (node (lf 99740291233317385855918090) (lf 891789696731021320) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203907735783) (lf 747685501624123414) (lf 140203907735783) (lf 140203907735783)) (lf 3391859)) (node (node (lf 10847144912193109417990) (lf 9150539923744552026166) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 101553901350691461298487312) (lf 855775192826560520) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 206716307161204) (lf 855785094605422618) (lf 206716307161204) (lf 206716307161204)) (lf 139646432804875))) (node (node (node (lf 1155211) (lf 83567715909656) (lf 1155211) (lf 1155211)) (node (lf 65424633159703) (lf 1117012562409111624) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114603743) (lf 7231844329804901122060) (lf 17114603743) (lf 17114603743)) (node (lf 3211559) (lf 855785095679164458) (lf 3211559) (lf 3211559))) (node (node (lf 14161191059) (lf 128649974415404) (lf 14161191059) (lf 14161191059)) (node (lf 15235375299) (lf 8634112179761805312100) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 7674584206371291693076) (lf 131407143297191) (lf 131407143297191)) (lf 3178833)) (node (node (lf 14966595743) (lf 123151745351732) (lf 14966595743) (lf 14966595743)) (node (lf 44535388872717) (lf 909808493555515400) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 882796790993436694) (lf 1974385) (lf 1974385)) (lf 3473789)) (node (node (lf 1400875) (lf 125351036977210) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 909823886718533640) (lf 5704933443) (lf 5704933443)) (node (lf 140204243271870) (lf 828753601639006240) (lf 140204243271870) (lf 140204243271870)) (lf 1008906381149601846))))))
set_option maxRecDepth 524288 in
private def p28983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93c1ef50118b16403e25383f6a01b03941fb468d89221034232466b8d1a19aa362c7230d891bde36386f6a0171dcc3324fd3844a03347ac82151fa51a1603b80cd0432010c0444617802e185c342500981da04ac08f4f538102060c8024ee181063b82053c0a70b023d4a0eec05f03b9401e06d83a1014d192632480a6a00b039c801c3b501893dee7bd808c84b7096c062500186960f762c083dc9fff0b5c0c94ffd80f618427fdc6670c553fe607a816f0c213fde2bf83f29fb70ba47ed4f7f9efe029a7fac22b1eb13fce36e86ef8eea1bba1b8c08506e11b7e02d80a70c861dcc315806f000a3d72323c0a70c86191c3b987630c561b7c036800706713fb605386430c8e1dcc3b1862b0dbe3fb419c4375810a0dd27f8c063046e03127f7c34d07b53fa60b880791fd13fb6003806e9fd709f47b54fe981ea3f9e13e86109f1b029c32387630dbe3e327f2c03901193f8e37f83dc9ecb3d940534fe18b1e0fda326c64d014d3f7e05386430ee618ac0374fdd80b604bc0904fdb8a3a0d827ecc2a51dc53f5e13c86109fab190c0534f539ea609627aecf5d03b91d7e3bd875f0b493f4e044863f8c7e1a127e6c05b1f993f46317869e9f9f0344039c05b00e53f3601e806a9f9704bc06882251ed53f2602d8f509f8f0b5c12c4f89892a0f827b5c05b1f121c8c34281db002200147b54f8980b618cc32e8f889eff3dfc0ef4fc580b604bc0924fc39f0619a2306c017014e1834305468f8e461a3a7e0c0c307ed1b9636386e49ef73dec05346458c8a029a7dfc05b019202240368fbd8c5e18ea7ddc0f5023d3ee611c82d09f6f0ad416c4fb58f121ae63bd86b89f673e0c338468d8e961a3231fc7230c7d3ec63b486cc8c33186438346178e46185a2efc5df0ef3179c3b3877b0ef1189631287108e2f1dec38b47698ed61da2325c64b014d1c2e3bd870a9e8b099413946b785b23d1435b4faf87ce16427d6c26504e316ec1384fab8b6a16fc2ef4ed19da2179a7d4c269057e0aa27d3c3b701893e961e184908d031d8c3404fa38ce218be3b1862e9f43017c7d0461180ba184234ec7870d6d196607284a70341184605386470c22196409346898d121a7412b4fa1807601aa31cc7750c713d567aa82569dc716942f38ee30eb93e7e7a585f09e9b16d47a64f9d9e1a13327cdc7750d113dfe7bf86809f33017c7c74f9782ce3e56053808b1ef7190c3b986368c3b033410c82568c33029c30e864c8c1319f434286090c3218ac3718f7a9f27191c0534f7b9ef601ba7c8c7630dbd3e3e0d481dc9f1b13847c5c2e9067d3e260358003023d3e1e31c869d8eea1a727c2c085076203127c0cf81014d3df67be80a69f071d8c32c4f818cb23dfe3b186469efb192478a811e8d4718643514f7b800e0cea32ac7730ca93dbe02e8f6e9ef3017401e80d1025e3d4603580a71ea218aa7bbc74b0cd53d9e7b3867c9eeb05bc08f46f384860a5236dc7730cf9199e3b986da8c2b029c32386110dbe0ce2306c7750c8900260a286670cd6183430a86450de6029c004835a9ee719ac3a586f29ee319b40ca4f659eca192a7b7c0f51edb029c32386110cb2048232dc65b0e961a0a7b5c11f00d63da632a8f678ee618aa328c7750ca13d6e0418f5a9e0f02147834f6583b63d8e30c86849ec312bc28f8f499e921d027afc7890e871dec3a14f5d8d0a029c30c864a9eb708fc1074f598352076a7abc2551eab029c7a9c69b1ea31dcc32147578b0a188e31187568c5316fc31485ee9e9f3d2c2f742cf878a0e420a6c08102990b3616780bf05991ad606082d08c4f157c2ff41b98c4e1ad20dbc1b7037216ca3c2cf47092d1896312876e8c531e1431487650bb93d367a58ee89e77023c1cc4ee98b7e17c230fc61f0ef23ba2353c77b0d4d18863b486210d9a0b6224dc5e709363cec3bc4f4b8f0a3d2631487778eee179a7a3cf350e4d3d1631486c89e8712647a0c72b0c4a1b4416d4f3f8b8e17c279ec18f05b51abe3c386ae8e1b1c34310877d8efa179a79dc77b0e4d3c2e13986a98bce3c2c3544f3985b63cde3658f358c3e1de42f34f3386860c02798c76b0e193cbe2e585fe8cc718943314f2d8e361cb435e47158f0e1c52795c76b0d513ca60de824104193c9e11f820a9e4b0c841c84f2386d60e42790c5ed0b061e143c387509e3f125c1fcc7690ed61ca21f7c3ef01620fe278ec5c705760a0278dc01d00620caa78cc1af04153bde17b8ef68d831dcc3604f178dc23c563a5865a9e270d1427584f30b653c4605b80bd00693c3e2db84d11e1b179c3998f0b8ed61df2784c1b1036616ca783c3bb06e93c162f28139088d3c0e1e180c49e0304d4223471d8ee61c7277fc4a51dfb0ed41fb4efb87b63be636d87730dfd3bde04283b906d93bb604282f11dd93bd61d98ef380ca0bbc1a24ef187660fda777c17f094a0ed42484eed87120ec41b64eeb8bce0b643bc877b0d953b463be86210d521de430f87671da13ba62da85e69dcf0d5c772c44f0bce1c54771c7870eed3b86120820e9dbf06d41054edd86ae148a398c77b0e613b6e10d8ed98bce1a5c3ac877e9daf0d5c22a4ed58f0e1e122f0c5b50b861782205c409081600d2769c5b51da317842ce82709d9f093c2c44ecd84d20ac41534ecb836a08f40f44ec9849e086a2eec5b50bb92aa61e783d51551) (ReplayFast.packedGroup 6 0xc8421250e78eee1d0429150e58bb610ca871c26305760a0a870c75d0e8e149286fc32109b543762ed8292a1b716fc86cc5b50bbd435e25b852ea1ab0dac22f50d38e4e125a868c46b08a5433e11f82d0a19b1d9c2ee50cb831e127a864c5990995430e8618272a18f0c0c26550c5822e109225dc4bb097200d2861c59d0bb94306203845ea17f103423050bd88fe12a21f6c5650ac6031485b83ed095142ee2b280c4a1733ec416d50b7833e066406250b5849e0872859c6970d75202e2e986008fd3202c85985bb0fd142ce03c807b0eee1a7415682650fd142c62dd877704ca1a7415650af84ca0ab2856c1af04191c6638c87690bb942ae1da83ed018911561fe8454a153174c30246e380be1b8c7c88f631f2600340ee50a780fa0ea439650a580fe037406250a389ce1cfc2d250a186e20dd4178839886770cec7fd806ea00705fc0729002a13f01743b58f17024d427632a8636a13712f429750999ff601b284bd09717820324641509781a2032c5b05095890a424e206845ea123174c2ff508f8b1a097a846c17504fa047a845c40d08f2117a844c0cf008a0dfc0464ff7819a195c32e86390d46023412b83771fed1a2610981a70d11185e30b81dc9ecb01e402f822f02e23d92843c0390115405e2629016a10b17542fe42f985f60be42d94f679ece0772841c3b3068942062b185fca0ff06947e68f6703b541f61d0872ca0f7174c23f8600a0f300e41a6837f00da41de7de808aa0eb15ac2fe4f718caa3dc2839c5590a6541c611581a900f6017c7c98681206941be32e8f631eb141663409058a0db0ddc045506b895a133a834c0c9007201aa833c0c307e141960c282caa0c717942235061854605c40a1505f847206148024f03830a3c0a345c1a7040e1a2c0e645798af615e425e8534a0bb0b9419c455b8ab6031282dc0550655416613c8f588cdf065404586390cdd415e179832e9e07091c7815055896e14d2829c6530c7541467d18194a09f0994153504d86fe022a825c3770655412613886a70d960b62823c1211e2a184a822c3b307e1410e35e871b089d410613482a9207f1a743bb503d80660cb27d9cfb3024140ee3968f709fc71cb47f14fc382423f0c0a250398e46154a817d02f059540de35482709f17034c10a8f8aa06b076c819c279059540c6317806ea05f091c2fe502d85ca0cea815c5d30bf940a60b780f50241409e02080888d13088c3448206a04b1bfc1ed50239e2a0482810c16f0241407e2fd824705a5407678684cea0333d6432d8f44a013136419750018e2a113a7fac62f00d53fbe070838f01253fa6177832e9fcb01ac7eec62b0caa1d3a7edcf8302410bd67b4806a85e70bd417985b29fab01ac7b48f449fa7174c7e5c47f0bf91a2e33d868a9f8f1cac24b4fbf81ca0fc27d0c6fd0ec13e5e3418f15024d3e3e0978f44852f1a040ed428f851e16ac14b4f8b807202227c4c0f5024d190e06d8642801301f40044f7f80ee3f4a7bdc0771ef53d7602f8f5c9ef3017c7bf4f7581963e5a789c0651e251e1e06d90008c130184304478382d23de23c0c0d51fdd1dfe1d08f888ef7089c7e3477580fa3f6a3b9c22f1fd11dae1d38f8a8ec701dc7df475982d240223a7c1691fb91d360b48fca8e9701dc7f2406f80b601ba035c05b00d501c602d807080db016c03644cf8b6e133a0a1c0790285076e02f81da811b01dc046420780f6081a0a2c0790289051e03c81468677018419d408980ee02221aec07d06b90ce60308338867f018419f433d80c20cf20f0c05f03c1077e02f81de824f0174093412180ba0482091c05d0245049602e8124823f017408f435b80fa0d6a1afc07d06bd022e03b808a8e930f441c042758b7609d2139c5bb04e509de2dd8276883b16e420e441b8b72106a20cc5b90831082603d820886c301f41b045e38b6a178a20bc5b9082d13462db84d0899716dc26544cd8b6e133239ec76b0e791ace3b586b28cc31dac33047338ed61cca37cc77b0df11a4e3bd86928c1f1d8c307467b8ec619ea329c7630ca51cb63b98fd48c0f1dcc30346ed8ee61d2236ac7730dd91b4e36a86d28d7f1b5435f46ad8daa1ab234cc6d50d311cae396872a8e371cb438d47118e5a1c4237ec72d0df91bae39686ea8e8f1d643a3473f8eb21cfa37dc7590df51ba63ac86e88e6b1d6439a461b8f0e186a3a0c7870e811cee3c3873a8d8f1b1c3a747258d8e1c92383c6c70e0d1c8e391874c8ce71d2c339460b8eea182a36cc7750db119e63ba86788bcf1e0c2f347618f02179a3aec77f0bcd16963b085a48c371d742d240178c36005a309c613002d183e30780168c17182c00b46078c0e005a160c2a302e208b41604f5980be3fd27a2c0f500ba3dd2794c16720313c9e2dd8f449e33020c7944eff81063c9a76fc0831e313b2e0728efe86db02141b6409380fe024a1b7c08506dd0dce042837283d3018c0f4420b8106082a106c0830419083e041820e8cfb020c76f4211810608421a2c065068919960318eca8807035c0b381a900f2089402f80ef026200ec7d0862b0ee6181c332867d002e40640a28f8f1eb212cc20182a520371724771501980f203bc0a15017898600d280ac6ab0d2f1d6434b501381a63e82803c22701ae0b5c12a4fbb82e2017c13e8fba8c87401c1d084950c861dcc33686ff032e)) (q (ReplayFast.packedGroup 6 0x9c00c881110fb144c1974875817602e4169486f8bf607ec2c8482580b209f411787971f01045608a82a0902320941a583c5247a07ec0fc850d0a26164440891ab0fb71f6c3f881cb10dd204601280bb04162f2c0318bc90a722c8c3b387890bc6204443987db0402138c43a85ed0ab221f2591cb231e69494e13e8f7ca49f072c2684825868e0d2c1e68c09084649345c98b7701da018c5ee83c907ae0f5491e805924a2493c43b88250f7a178c09d8771030e1b4c16d817504fa08bc7be524fa4a2018c5ee9247249d494605c80ab02520684915524f97262ddc07680b9015610e492581a102d22ee2829c08b20a60442926c07700fa1e6c5ad838d1819492e7b684390f2549265c9816f02d22e9c0a98bb8a48f08c41128c130b1a2fda922d2391815209641083d510490cee00a8005067548fe01f806d062e1b64316523da41e48f421f923ea48712b42655241869a36a291fc51724661eb291ec023003204a42f284370232489c915523b80ca48ec1a5834d1a7548ee0328b7d068e2dea08dc11d0236183291cc34b069a3aa291bc62b0cce0ce291ac10b083948ce3da83d50f7948c67e6862b03b21cb2824c263209143c6878910aa45f3f4412b4f218b8a1504790522ba45648bc5bb812b172548be9158bb8a45b008c00c8118a45748ac0978131199548ae674812d1ac53e5e7cb81e0a45304b46cf5227817202ac0d05225825a04bc6794fc7973a2f140958b828f1f17c47e3878ea4470aec79f922185b2487e3698790a41f1794907521d906e1eb40c7881aa43703b47b65219825e04c466947a78f4a3eb43d352178e263c9a907c437241d48560328d9b1816484e0978e12a41f10fc05e80b90156145c28a83f7241e0684908cd9f181e04bc70a520f8f5a1ed43db87b1241b476c86951b7817a02ac8db520b8c621b841a58339000e01b2904cf690249481e11286e2a40b08947ae46098c120772901c1a5240308c40ee503187b640c438151ff9e220d128fec3c1068915f62fd857ca3f70e348fcc2f106d947de2ea85fea3eb08a40668f9288b311640a646f586ba154439186f49f1305bc7c451f380ba05dc32551f1881e0bfc2d951ef8456078284ac175024d0d961b290949f8705bc07a812b1f8547b6193805109b542e685c85e2a0870ef429382ff06dd167625e859d0b36410a85bd0b70951410e84d853106a607fc82182a6a3d70d4c28f51e98abe479e2e885fca3cb10148f1c5db0b65478625784caa31b166c2ce918ca3bf103422f90ff0865477618584caa3b70c3487651d98b3e105426751d78eba1bec1c350fb895e43ec28f51d588d6113a8e9c4af0e5e1d0428f4fa19f421d228e8c53b0962147a8e7c2bb05b547367588c1306923ae28cbc5bb232d472e5ee8e5d0692397a8e4ce531cc2147473347558e661d528e3c4af099a43c687887389ecf3d9c03751c58b9212c477146278ba2189a8e1c2af0bfd470610c8c92a37f0c4478751bd879e160a8ddc4ad0b6e3b8a8dcc22b0e5946de2c583f6a36b0f443c251b39e8e12628d8ced50bdd46be18884caa35b14e42f751ab8b6a46a679a87670bc5469e2ee91670ecd4696157907aa34713348d0c7350d55467e1318272a33b0ea48cdc5550e46192a8cccf2b1f59465e3548faca32b021403f83e70729464e042808108f6118a8c8c4af04020d5c292518f87fa042c8c6c419231709cc389c6ad0e2513a627485b2a3131d743118582a30f08041568521230b1d1c35d51838eba460639a84ca8eaf1d5c3ae517f8e8e14828becf490a4145ee042808320e545e625784cc8373170c14185dd03721dc28bbc3f7072945d61328f0aa2e70ac479c51718a7214ca386c70d082d45be2c3916d9e6a1d4a8b5c5590b2145a60278092a2cf16ec79a516584021ddc34e82a6a2c706ec0de85b2a2c301ec111864a86c30e94174833f1fe60d828afc05f034a181a8aec3a905d2456e270833ea2b342fc1ba515780fa0e9c3965155819a035c5a851538a3608328a8c5c50bdd453e071914d82fa03128a5c0e3229305fc06251479c263a34751817d228b08e41654ed385b61b2c36686a70ed23b4a423c4af099d20b68a2882d061a211a8a2c311061220e27e5cfcb0541450e2da87790bc145061278eeaa27f188c3b6513da17217827e5c5cd1f95426684c8338a2770f042fe513981ca03746275137844a08a468944f788560bec2fe84f7068944d613c85ab02723f2a899c51d0d1144c601c837b011544be0288118a25b13fc0f44fcb82fa0b2c7e580af034144ae0fc8bcca2533fd431d51279f7a0222892c0c90072129483683f0a24707e45ea5121810608fc062511f8202053424382cca23b03b407a8c38a23704040a651198c1618b288bc03b00d53db602e8f6c9f970b2c16682471f95445617382e51d35081e11181a70426081a7c3cf8704ad09662c08258a1ff0ee487f511399aa10ac6674f8182d23e040925111830208fc165510f886a0caa886cf2b0d99442e25684cca2131264883c72b0f1d44162dd8776a2070ad42f386bf0555440607083f4a1ff0bdc1a250fd8b721d7287dc4cb0e661d1287cc5b90e1a1072198c5bb0eb90ca61948021066143de3ae86230b1143d60708092a1e7013c1c682f1065543c63568270a1df0dac84550ed8e161cc4265859f082d43ae15a82aaa1d3) (ReplayFast.packedGroup 6 0x344c5a4858f02c204540ab8279041634546c08dc9025e3f5268ac06500b2345462f8d931efe362a68ac0d1025e1d347ea8dda969303440328db3169204bc3df8fcd0bc618ac289850d0eca19543db87b90e9e12b42e080f701f2186a689d23d017a02ac03283f71b6604bc92e4d0d965e21f42af8d0d069207e4681d23d026e111c05e80ab00ca018c6bb8e4f1c6a0fdc2c792271c7e340c6fc4d0d965e48f443e8137088e3ca42af8d131a1a489c6fb4d1383f221f2686d23d017a02ac0318d751c9a38cc1fb858f1c7a340e3a68279022933d61178fea998f14341fb48739e3e21ca597c55f198e0194597878499df0e2c6254cc790fa157c1a4863f198e33960fc8cfe998f1bd46a987d780c6343c11280d3034a334c05c8cd719e248640b4874d1f9a3fac13c862b1a721b6c80f81dd09c2355237ac1fb1a4918fe05e80ab07e20fdc8db87d700c634246a184e104620eb41bb857f0176009431f8d3d05d21bd428d851d041a346231fc0631a12163c68f80d31a8608c41bb80bb004a0e2c624820b1a3208547cc863f0e951f5e1bb858f0afe0e241c787d7198e335e09c922699a330ec0b48c368faf018c6828c3f00c6344c68680bb004a082c2998d03042a14743eb4cc780b2331c66b8d2719ea354462980d3044a04bc0b4807d074a00e47a84cc780b20eb4663909719de33446918c4d025e05a403b80391a2d331e2708231075a02ec02c802500fa0ba437a851b0a3a08346638c411a2a339401c80c9025e05a468bc06b0c5e47d243ec55f017a02ec055806500c6009443e8d311a5a341c1fb83f1069215fc1bb8d2b071246dc6978d35074a0ba411884e10dea146c28e820d1a2d21f643e9263826a489a43ed23d10fa04a490a8349088e108c930cd9924bf04bc7085207a40e0cfa43ec55f247a21f492ec7bf1e3f3c7c2f1525b86ee01940318059069200fc72f8d9b1c2608c4068816900d618ac31690a70c723acc1c5808b1951447e75a902186923ab243ec55f004e008c00c8025087221bc1a4887d1d7a367c70a8ead085a109c0688169065e40242698e47204216ca43ec349017a02ac1f8911f10f940260138019201121f605e80ab07ee0d24013801910fa02f405583f700c6016472e8d991c2246dc2c780d102d23ac4745806b075a08c4270862f1f264966903800f067d447e01c803d223e0584653511f804e0064197838f09b2321a437c0bd0156019475a8d9b1c260fc406881571bc603d43a78f150c6201ac01c803f19520e3c754455fa47a01940138023003200941eb861f10de302c6cd8eb72472157c6968423088e3c041978129085a109c70984d309b205a42d98e4520433f343158655024a09e4137455f90de019430f8c0b1b360f341eb8107025a03b488f862b0c5a195431c92591952157c09d81512042378a2afc61f00ca21bc6058d9b025a041c2af525980ca302c92bc03b0115447e0328c0b0076366c096806aa22f00e4889d12901153f0e289832c90df16341a6861f247a019443781291f86489c7948da921d304bc70e4fc390de04a42c6861f1f86489c70d4fc3826204bc8894e1b80ca35a40968cec90df16341a6861f07920f5c1ea8065004e0064437855f0872386c1978fc29c37386c1a680651f8748ec6d48139007603b47f28e1c9c37019403181391c3636047018d0b007638ae0768fe49c3704e426c84d300ca008c0128d371ad236d46bb842d084e3f342d986330d46386c6d2828504dd386e032877b03f6364a69bce1b00ca34dc3158fcd222e33f269bc06500b2009432a8121024a002c076827d0e5a34dc1158eff1a35386e09c80b900ca02840ba816f02d2386c6fc8dbf1c5610b4213907f0b6609e488f455f869a0f341ea923d0f7e1ebc2f187670eca1cc476a855f0f6e111c75fc40521d1157e3de92430f723afc29c855f0f8216fc2f64ebf80ca018c2eb85031cd712ac2654c2f86d614ba437c58d069a187c1e483d707aa48f409b87bf0f7a178c3b387650ede1c2c76a872b09321e4c08383c500ca018c02c841d0f62108c7628da91cd6212c75f8ee910de1f02425c27d045e3e022c6c61f00ca30b442583c907ae1634094813702722df45df8065172e05a4076806317c602ec05c8f6d046208bc6178c17164f17ec168484b80ca01f403c8c291756204622d87088b1b019430f80b9015616340d08bbe8b1b187c0328b9702d248f4223806317c60f241e683d7078a20444258b7d01da04ac9258231044a30bc2c68bfc90970194593923d08463f0c8d4884a9f8705841cc4811a47a019430f8b2707aa46a443b461f87aa204491e88770bc6187c3b34bd38a3207ec0fc84dd17f62f4c7b7c1a52409187e30f88769e5304dc2118446984f04e40d04c218b7e177a408c34706960f241e683d707aa48f405e80b9004620446048c2518423ca42488f6f0bd22e540318be100b201e40b78773182a17ec613823109c2466a794cc25172a018c5f080bb0172101c212848702ae2ea43b982d1182930861a3834b172a111c7828129026e2ef491d816901da048432b86ef1e5211247e18ba908b6308492ac2e906b53ca65ca816900c62f8405e80b9004612447948f6f829a2ea2794c0790ee63dbc60a82310bf6309a591c16f1edd1c2605c8023029911461fe84170e121c5434e84511e52064c15982a69023))) (q (q (ReplayFast.packedGroup 6 0x216c28987b5017a02ac1fb8ba310c602f405583f70f6a01941a683cf1b5221140978e1d02b60e62439c7b5170602f405c80ab00ca21cc1fb8ba3069a36a409781a11c392e8e05c80ab00ca36cc09781a11c512e0e913921490e748f443481f903f6143442f85c1095a17743b6873f09ca14e42c883c51a061f940e587d0893b0bac91e80650939213e0c482eb109e108c91e802700320cbc3ce806500c601647948f011816485472f8d9b1c2603540b490091c8a3f3431585130a121954431885f024a0f2c918484f85d6009c00c8873065e02f4055923d109e2de628983f690e7108c175484f80ca3ca475a42eb90e60bac0328b7d199e062442787b5025e489c676484f83120bac032884f1a8e34b44398439025201945be80d52476333c0318d0b004e0064804832f09a634dc1e5851310c521ce175806516fa213c6a3834d01aa48ec6a48ccf0312128c6768169025e21cc221900919fa2dae8288fcc90e701945be8ccf1a92128c676812f1a5a17943df84350f6211fc3e08fab0ece1c2c20e47bda476009c00c832b065a110c3d783cf0a261ef2427c06505d63524250818905d60f1405e80ab07ee144c286885b10be48f443485c10bba1db4374834f06060c3442787d7880a1092175c2eb06920d2c0c4887316d61f5c6a94b6b817a02ac03183f7236e18fc69a8d0709c2143442f47d7869634c467281fb0fae3492439c2eb06920d2c4394b1f8a120cba439c06300b2009c00c843510e6354c6888cd51a8210f4253910f201233cc91283891a0203447e687932116353c01e81a50c5a1c241748cdf01ea182a439c43508f212846698d3f2012128c67f870919e23374068921901ea13a67ee8fcc85d70bac21d923c85d706245c182eb087a21a43ce812900c62dc45b48b1f16ee02ec05c805905da13a45c0839f08723c145b6816901b2212c7c0827b16f209e45c286618bf60b52274c1290fb604e45b642eb80c62dc45b48b77084e10b4175847f08f2128c2508b6d170205a406c839f05da1c245b5807901ea1dcc3088b7904f221d2175c06316e22da458f8b77017201643ce87b510d219845c0839f05da21cc274827b0c962e147b182eb09c617743b78663026607ec5ba81f916de069441081db05ae09e480f8b7885d71e74175885e89d302e405580d909d121ce5b480b9015605a4274c1a116d90bae5bb82ed00c62dc45b48b1f00b209ec1758b8504c213a2176c06316e208940d6c1fb16e906ae0d681ab0c350bae7c98f91067e004c17682eb0c2209fc439427b89c208c47c98f91067e004c17682eb0c2209fc13d88738bba186c3b241df860612ac26984cb10b50626249855f031248f40ef8b8116ee198409c8b6d02522e0424987db96d205a405e80ab07ee018c5b8806516fa01642c791b716ea2e1489b80d7075a13843cf833f001e004c7b6479f8dc23e4478a8f9300160482330c0bd01560fc41fb806316e22da40328b7d00b2111c2029227084a2db41c4838f02d22dfc5a5807d074a032c2c791b716ea2e1489b8f8c83bf124c91e818900ca077c24ecc0b026e018c0328be3172e02ec01282a102ae09e41058bab17e641bc7c441df8cc206242af88730f3e127427081de8f3f448c8db81f917ad127603181f91791077e1d688730fb648f42af8189093a198405e80ab03be0fdc89141dfa24608c491e80590b1e48b40b0811504f207e428681df17162f345a9879f0d0205a48fa48738fb648f42af8189093a02f40558063181e2f745c983f702d2111c21191b70b1e30246098bf705ca0eb427080d7240d1f6e91e855f031202f40558063026e303c5ee83f7236e21cc60947698bc61efa330c189247a157c3ed849d893a1ca433081330ed2178c3df8137026a2ee25a4c06317ba3ca45f047db817a02ac0c48b4907e20ddc1fb855f247a46dc2c787da9013070403181fc8fb7018c02c815702c2144c2868d0d0fb6012c2f187670d4e202419b8d3916aa2fac5ed8d27174534e602c84e1173e30145b38169044a035c10c8f7a90131f9c79388089a1b322c3ed487389c214344394c8b8bc60d44375876e9693157c61a8c0f247a3ca409b8c2305ca012c5a4887d165307ec600487d973605a40318be7034a2ca406b887d165d2d2603b807916c605545d74b2f844a0164322864b240a182c7b184e309be03dc07c81db0c36046c3b285dd0f7d21f60318be7044a2e6c05c80590046027c19b83a503ba30c433f860b01ea2ebc22d814c8313157c91e806310fa2cbc7948137088e34345a483491a2e03440c48e6d1b5606940978fcd0f2618ac0fd86db1d2e08943c1833703b9062601e923d017a02ec055806300b200941fb83f1236e163c1bb8161022a055c13c820b031239c46e38c8b1cae0eb4693c2291a3301e47ba41898312364473e8dd9025e40620c4c1a501a20164112874d03b641fc6d78d891ec606241d691609a2f48f409b84471e52018c68b8d13236e163c9138e251c0238246b383ad0462034c0b0811502ae31fc13c8dbd00ee3fe268bc0bd01560fdc689ccd71c412d2691e8137088e02f405580651692344c1fb8cd71c51344e09b80651a26489c7144d13807a48f409b8447017a02ac0328063236e163c9138e2d1ad2380c705823102c204540ab8c8104f236fc10c8ff71f112d2601e923d01760194031802501a2) (ReplayFast.packedGroup 6 0x125466b8cec8c8701945be8cc70bca333c0bb83a101aa018c6858059004e00643218bf51f26193431786810e0e32bc196837707be15fc28c84dd03f207740d28cfc995f136467e81a51f9a076c09487bd84f20a82321c06516fa331c1d08ccf004e006466a8ced025e190c19687bd09b21e743c18cfc8c8701946678b7d025e331c0bb80d508d201641bb864318960e346a2845f22ae101c31590091f9a33f2321c065199e2df40978cc702ee0e8406a805900ee00e47bd8643195d3356224806516fa331c66781770742035402c8cd519b71934392847099b306940ed4cd580ca01dc03c8c4b02a2336a663c06300ca342c1128caf83f634825fac0bd00ca01dc03e8c4b23f635125bcc85b04f52dae2a084e4901301942d685a7086518a613d81330c52216c03284a70926009c00c8ccf19da05dc404832b088611040328b7d199e04bc06880631a1602ec012819504160a8433890591a3520260328b7d199e04bc068817709260ddc1c78c4b007219ba314c06504f604cc23480bd01560fc41c4885b199e35140bb83a70c52107c22f843900ca333c5be8469244e33b4219812f0ba61ecc3da846b0f8118a603280bd01560fc442d838f189617940328b7d00ee333c0318d0b017a02ac1fb8059088e04a45f6858f1a4109ee05e80ab00ca009c00c827b0c520cac1978377071e20246548b7900ca302c06484a7242a445a404c27b0c522dac5bb8bf5017a02ac1fb90090b1e20245e74b6b96d609ec01380190c520cbc5fa80bd01562de25fac43d24592dae13d8027003218a4195838f07120ddc09980bd0156018c02c8ccb1a0e34bc6228177007203248048cfb093a34742c783f7094e04ec915908b0e121ecc43ec44d19b118a613d813300ca108c6968ccb075605dc3148ce9094e10e4913462980c6341c6658b77017a02ac02c8187025e04ec3c98bed086a3f8468e427b80ca09ec2118b771a5a0d2c698427b8266018c02c8b6b075609ec6988c0f1b3e398c0bb900910fa391c9088e15007a0344035862b0cce1954092874f0016004c918833e84f704cc5b5846906962ddc43e8bb901b21254254887d17722e4c0bb802700320cac1bb924d164a018c5ee83ab00b248b40ab8129087e2e9c425886901ea09ec09086290cbe1c9423a4b6b826601946968eb510fa384c24a8b6a90fb04d443e4b6b80ca302c90a8b6b1c252fc62d885ab08651896312841697db034c112872d1eda18ac001806a97d309ec3144bd789c2480a5eac1a91eb92f4e0e5827709a346842684ba384563e625a9c0d300ca018c71a8c8d007a2d2610c91290e9520b605580bd07e6009c00c8fc28cc7006487a449d844a069410c8f7b011a0cdc31d868103b90bae05d802504160bac5a9821316ad0bae10a82191795062610b8bec826704cc1758189093a1284608866303f6300a331c5e5026e018c5f480bb00b2009443e8c250542058413c8b65041601147bf8bf4893b0624175849d0cc630d46088347026e21f4612466385d604cc0c4849d017602ac03184a30cc60d1c4168129026e110c5ee8b931772055c5d380f5169208c41128c13211e2fda5a4c3471812009c00c832b06ee493406c8b9302d20e7c7b6482d969220b443e8c089693018c43e8be0905b1794416885181760094916842304162fc2416c85103f620b2428c39f01b6210e115807b0046006408c8423172a055c08a8ba904f23fe2416c87d17f5198e0c482eb02660c3c60744e9905a210c1858850893b06240328c0b02660bac187c1371705062609982eb031210d41a4834d0606019418784a1100e3ada187c06500460064331911e831304cc175818900ca0c3c24e84a109462d240688ba3026e110c5e9815716d6367c6f380f5201213a47234b6b81a201941a58d9b02d240245b58e4497a748e47564ba385d604cc5c1c43524592d26032886310b621ce70a834b1c25218e70e834b1c41127624e8863069621bc439887d884648b2439c137026a385a437cec7094e388a431c0651d8a3adc42dc423100d12760328023003212747628eb70846198e09b8118893b0c3c1a5849d086a198a422c1fb1d31198e3318eaf100f04dc916466381a2009c00c832b06ee0e3c9168137222e32ba24ec0d11d8e36e4211816920122dac728430f80460064094830f08460462187c065061e0d2c7628da9094643a2187c30f1d8e36ac251812f1c410c3e25084a71b5a04bc7114133831248f4434813310be17042ee87670d4e1f947938806826712740c4923d10d21e7417580bd015601940318059004e0064422813306063ca42118b4918222e4c7808447065e175c5dc81290a0a134c1fb88630a06303c1ec8539073e212c60386290bf621aa099c18905d6127442280bd015604cc6048347198e303a099c18905d61274422923d10d21e7409b87b5061e2d245ca884f18460e7c286886307b2178c3b78663026605a42848bd2909f02f40558cc6861f48f4175813700ca175c2238421086606243da849d108a21a428685e30ede198c099850910d2218c2f1876d0c4602f405583f705ca0d1c3ce885b061e07e42c4887d17a921160138019108a108c58f484586920d2c05e80ab00ca14341fb911f1b5604dc3da812f1a2d1276175884f093a48f40328f01088e04a409b8c0b247221ba24ec49d05d6213c0c4843910e6)) (q (ReplayFast.packedGroup 6 0x5b408a8b77181630241d5834705ca303c0c482ed0c8305845ad42ed8c8202f4055805900ee032c022864d248e41b41f9418980ca302c1d580bd01761b94392833f08ea137427085e905da304a08ac2d304f6019c05d806500b200940c48c1f16fa04dc2f2816116be011491681fb022a2ff410582791efe2fca0c4c13300ce09ec0c482d28fab2e541a38b9a8f9b48ec5c0463fa27e160a176c58b0af506260fc8469030e12a41d58493003206240fd90f5071618fc0b0816d00b22dbc1768b7516fe035c03e8b791ea918fe05d802502c22dbc5ba820b04262dca0c4c5e50c7e07ec05d802517f62f345ac830f0416062231fc0d705d60c3c5bd813710862142187c809086a136c3e6830d0fa90b4e13d806317ba0c3c5b8427b826611a4032806304f618fc1a682d31cbe342c6c08e75026e201c2538e03025e04dc031806503f205840fd87a11c6a323410c8e5885a718fc01f827b026601941698b470926129c5c180d102da2e145988d9a97d303445984b8581a2124c0328b851662333a5c2c5e50176009409b922d02c207ec0ab8115041609e468a4b838176019402c802519da384c09b85e5245a05840fd81151902382c10582791efe381a5a3c27b026611a45a38b8300ca335c2108cec970709ec0328d2d24c6384a5a3c0bd05a602ac1f8863f007e09ec0998065030e2d1c90a91b724b63ae25a3c16d01a202f405583f100ca01645a38ccf025e331c8db8d4b075e01ac31591570e5a351403b8cee968f11a4210c137100d0b4e31f834d04f604cc23480bb0172019475a8d471b6604dc2f281fb1d3a2d1c22384210866176c2e9922705a638a47608b6984fa1d325a3c15d09512cc6097885ba0a201aa3b5c62b00d51bd610c808c8c7f09ec033813300ca3aa469d863f0dea1dac0ae8e1c8ed701947548ec3074234ec09b8da9025e216a37ac0651d8604dc6d4922710c6125409787b48c7f0194033827b1d5234ec09b813308d2201c033827b00ca36a42538e1d025e0f147548d3b026e0d3c2f286e90f7e1db42f1427b8c7e09ec094834b0692019c5a3863f04f60d2403384a70dea33340978cea8deb18fc13d8129170518fe13d812906960d24033813308d22cc40948d99244e497a13dc27b06960d2409983ab00ce02f4055806500c601643b581770c7e447c72e86f507ee46dc2c791cd1d161384069925917d91bd61d5843d10b518fe033834906961bd409b843d0c7d1bd6099806706920d2c13d84690dea2cc41f38b47970634fa598c8070c7d21de0fd8e96900f01942f28629888e1084314463f8c7e34fa37ac13300ce0d241a5827b0ed60eac05e80ab10b60fdc69f8067026611a440488070de9216e0bb8493087610d43df87b10bc61d9c385841b08020ff4427c121104b11c4392865e900f01942eb84330842201a3b5c0bd015636646d58ccd026e1dac5c183f68ed704dc0318d7f07ce162c6d784e1109e1ee2331c4a71c2109ee1a5834900ce04cc05e80ab00ca198c13d8137087a0fc488f4663875602f4055806300b234ac69f8ccd1a1218fc1f98177094e163c3318ceb1a3e3124097807717d909ee099846906960d241d5806700ca018c13d8ead1b562d1c73685e502ee2e0c22384210866176c2e98d1300b2034409787930f7e20945f487c08deb179428c864383f2136a13dc0bd01562e0c1f84067804e0064033832b08720064013806704f61794195841f026611a403286298866176c150406784f6216c033461982da05dc5c441ad80c62f9c06c8bb480cf04cc314827b035a186424983ab060617940338b8117ea0d441c783e7094e1ba45a58b6d0eda032c2f1887716f210d48048b6e80cf09ec2f281330c5206b430c86f502ee0eac03181fb0c861dac1c7838d1a1e2cc46928d4d00fa0ba4033476b80c601646278c3f18860e242538c4d187601f40978bec8c870eac1bb86f502ee07ec031805900ee03243218389094e07e45b48d0519ce33e43b5812f1f9a48c49044b69819200e403b806300b22da40978bed00d633dc31682190c7202325b4c06300b2338c24e8ce08ed701646738d2319f204bc3b58ffb1f99190e3218d248deb0ddc669838f094e30dc660816d0dea07ec66446f596d2032401c8063198a016424e81f9198518660d681330c520eac13d830300c618642f2863f19a6343c59881770dea313c1c68d4d05d207ec692807d00cf0894069805917da3e4c09480671f222cbc19f801103ae184237ac3030c7e0ddc37a8643819200e40318d0f00b21274672461987562e045b48bf507120e3c0bb8b7f169602f405583f700c62dc402c91b70b1e2e145ba915d1f2247d20d6c1330c520eac13d834b0c860c840d68493092a3c145b641ad97ea13645b782ed16d205dc1bb8059195e186406d81ac8c3318641ef4caf87b22de25fac07700fa2d2c1c68b7e96f3018c5b881a505da2da40bb80590c9a1c9423a8f5d0bd215fc05e80bb09ba15042bd8b848c8718a41a5827b05da17940998b6902ee018c5b883770756009c00c832f0c862de42bf83d90a3213740fc86e316de0cfc0d2800f1eb92de61768b6902ee02f402c8b7916da03641ef86ff0e3a455c396847116fe01dc22491fb16952de609c8435244d190e13d8629069604cc05c80ab092612546138b6c8c5309ec09980650c522de46a386430926) (ReplayFast.packedGroup 6 0x50c4288eb508d2157c3da8063049207f421c900890a301946cd80bd0156016425384b307e20fdc8db8ca90712163c75c807701923acc0358e8d04520ea4315862d0e5a18e40bb91251d6d1ef601380190f4b1f9419544b380323fba12cc85100ce04cc0a181fb007601942f281f904b204b40348d931aee12cc6d287bd18be1e940a880ef1ab11ef60328063025a360409c803b0f5f069411283c70c761a043de81da8f4b01940318d81044a1e6c6d980ab00b200640a887a51ab23ddc03c81710c920e746d8838d01251e9603280bb004a05446ac90610416362a259c06500c636040fc8d77034a08945a3827903b619fc31c83c702be317a1e3c219011109660998067028607ec03288510bca04e401d8b3901aa01ac3158655078e09646c980ed211a3a4c66b8b47094609e474f8177023d0f1e03281f903f600ec0318d811cb203b403280631b02035409c879300b201ac3158655096639a411381750e5a0f1c1ce87af16a60e3473944b380ca018c6c08b4719ae09e4251811f02ee39da12cc0d50f7e1e4c0c3803b00ca0894809862b0c5a18cc32a86db0cf21a8c0fc87a504f2170c2ee876d0ee21cfc3698b4716be06940ee8b6d1b4a03b48af84b309ca0b6c12c4b6d8db608940d281dd0f26019402c827d16da139425984ad22be073407782191ab2054462f4b6d84b20e8c15c872c96bf01946bb8e4b01da42323d2c06520fe076c6bb80110f561e948468ed2967304cc0a1806510a21e6c2f281390f7e0c0c0fd80631cea3a741a7822501a61ba43b681f90bba393c2e1907e90a304cc03381430f36179409c8851025a46ac3df4b31849e0b82428c065248236ca3cdc139060b129c913414380ca050c709830503f6382a182c06700ca050c709813300ca35a407681071c36018c70190130c5618b433c86510c72034c01d8111082621447148b311c3a0c24182808b190207e46fc915f00fa1e6c1c58e2696630194013801906560ddc1c7808b1901214603180651c0602ec0138019004a0f141a6886320120cbc6fc84c9034a0734109820b1c0d06e607681b88fcb104c08844038926214213dc0d100763f920fac0ed1fb906e67ee9012828704cc0338131028609ec254849301a200ec03281b900d618c4339819502d2059c6ac41b988f21c220a1c27b080607d409980670262034401d80bb01720194031805900d618ac32a81431cea36cc6f587591f762ce20a1c13300ce04c4068803b00d618ac805806510a21ed414c829f10421f943ff886904c62cc46ac81b902ce03bc15881429663034401d816916612d1e05d80b90595100e13d813300ce04c408380651d6a04ec42887b483eb019c0ac81f5026600ec201885100c6019473a81690262034405d80b9004a082c743822b1fd63dac59cd0331d81100e0b48be883eb01946cd8db318be214405d8065004a082c3e88d8b042a085c6c981f51aed09ee0998067017a02ec05c80ab00ca09ec0b4816702d605b46ac8da51b6a1c24168847b02b20fc41fb837708051f6e2108fbd2025100e2c7857f0262034401d80bb0172019402c806b0c5618b431986550c721a8c2108c5f19421d643bd8279059632ca13dc403017a02ac13d83f106ee04cc033813101a200ec032806b0c5618b432a863908421f6c62f4403817a02ac13d83f707e204cc033813101a200ec00c8025071e0e2c035862b0c6218cc33986a30326100c28981d28fb703b43a744038b1e15fc068803b00ca018c02c858b0fb6100c7398e790452429a201c0bb004a056410584028fb7019474d807d0fb5100e09880d100ca0b5c1128257168e370459c84031c712d1e11280bb01720194109907f20663a123edc06500c639646c98e951c7e03b488a915e84f704cc033813101a200ec13d8ff50ce109ee249813300ce04c406881948267019403380bb01560064605827b177e1f6c5a38c2b0266032c06b8b5f17fa43d41f3825e8267124c0328b97025604ca5a3c49300ca2e5c09580d902651f6e0328b9700ce302c13d8bbf02d203b409581211f0619c432b87db185603640ca8851892a157a3edc0bd01560fc41bb863900ca2e5c5df80ed00c62f8c05d8059004a18a45af838f0716307c614804905ce1f341058bf28f9b01ec0d4860a8c530104210c0cb011509ee09c922700ca04e42538b97094630b40bb8c2b074203b40318be302a62eac03c827b03f62ff406d87730c22305c13c8fca84f701940318be3044a07ec5fe4137a37218da099c065172e05a4076806317c602ec05c8059032a19c47c18759211a09e41658c16822b16b421240678266019c13d8115026e18a423485e519ae10845b687db025219063eb84468c5302f408a80ab026e0fdc13d806702660194031805916ee302c5ee8b9318120eac0bb82e5236e163c8e68bf709c20cfc37282ed0c8104de13d806700ca04dc6058c09068e303a09bc06704f61f3409b85e5026611a403281150c51210e0328bbd17860d1c5df4807868e2f9a187cb63068e2d72169cbfb068e300208ac27b00ce04cc032811505a60c3c5df815d16f90c3e1878b7b02ba2ef2187c807094e0c3c0fd8bb6861f201c2538b6d08d207e40b082eb061d201e1a387cd02ba2f0a176c077044a033432642d3822a09ec0338065181630245dc8347094e303a08ac2d3092609ec033813300ca)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec5a48dfc8bf304dc0fd827b0c4a04dc09c813300ce1dac2fc80c901a631e22fcc7a507120ddc09c81290f2e17e23d2c0bd0156009c00c83f108860caa2fcc03b01da31e42fc81f91be51e5e01d80ed202618ac3cb8c8303f201f4174915f18e51e5e809862d0c72495a3b5c27b02660d24033803b026e04e409480ed18fe17e40fc8df684f7019c094827a8ddb05a40768f7104b22112368c07700fa323a312c13300ce04dc09c812904f6187e1a4834b007603b4032806310c6381430f8c8503f217e46fd461f8c3e07e46fd461f80c6381401d8059034a075c1c681fb1c5e383403e82e92232404a2fcc1a500ee03247e6862b0caa1b6c8af8121066a02840ee430580ce09ee076827a84ff178c1fe862483bf08940c4c0d71ed9050e170849f0e561b4209bc067020e050c9158129026604dc5c9834b060a48a209bc067028604b409b8067020e050c9158129026630241a38305181d04de0c4814300ce04b4083922b025204cc1828c0f073e49442518c1102ee077c1bb924d00c62f7405d8059004a057c5ad820b019e022c09b8bee83bf009c00c910e8313050c033812d020e48ac020815f16b5050e099806702862e4c0768189181e0d1c1cf8c0903be05dc13f8bf70ed6187c2fc814300ce2e4c0768189181e04cc1cf83471812077c0bb827f17ee1e5c32b865100c62f7405d80ab00b21bb48048bcf034a182c1748c0d071a2d6c0678f6d248e097a376cb9301da1f9230fc14300ce2e4c0768189181e04cc1a38c090f2e195c328802700320cac196841309b22f3c02381108bf31e5c32b8651028604cc0c48c0f068e30240338b9301da000492683770f7909fe5c9806317ba009c00c822501b63db4925904b2499077e37681430266062460783471812018c5ee80651822128c30f923d10d2077c3ff828f055e3d3443585fb0bf2304c14a84e10b5e140c42f41dfa47a21a46088b9300c62f74032827d04fe301c7a685dd10d61d9c2fd85f90e62304c270885f03be140a3cbc6ed028604cc0c48c0f068e30240338b9301da018c5ee8065211a301c12c8c110946187c91e88691e9a21ac2fd85f91826138442f85030b5e077c14a87350ffe1db413f85dc8ddb050c0c48c0f00ce2e4c0768bb902d203642018fdb0dd91dae02381f7179d1bb65c981690ce206520c4c1431726018c5ee813300ce041c3768c0905ca1dac32f8f150dca1e5c09d8bb90f2605a43d284930942062460847a5972605a4099806317ba02f4055806500b20fdc8db92470b1e47345fb83ad01ae19223cbc13318120b940318bdd00ca129c8db91cd075a456a3b5c0bd01561dac25383f10266019437681430ed6129c8db91cd075a02f405583f70b1e2fdc0318bdd248e019c604804900b20ddc0af8b5b00ee03349248f948ed7050c0338b9301da2ee40b481208ddb019c0a18b9301da018c5ee813300b212cc5ad8041105a0ddc1c48c0d074a0ba408f8bb90ed6195c376816f02a62e9a3b5c06317ba02ec02c80250dde1f341ae915317dd1bb60a1806705be2e4a08fc04100ee03b40b48421019618ec31b8f830c1e1cb40ea811e8cc705a421081f59fb618ea0a1c14301a60324099834b069207d47478e8b0966327a0fac14301a203240998349017a02ac0fa858f07e60fdc376838f0cc51bb62538c7a83eb050c06880c902660d2c0328cad02be21ca0ebc0ab0032024a0a1c067007601ac316814303ae07d403381330696367c07686510c7200ec01380190f4a0ddc1c6808b195907d603381330696367c07680631cc618b4328862b00763aec03e82e922be391c3f2900883af050c0fa862b0dda04cc05e80bb0156018c01281d71afa129c1f883f7236e0e242bf858f1b4636746c783ad09c208a42a8851d0a3608346c341d78c561954033803b026602f405580ed094e0fc41c481210246026c051816f03ae054c6f241d786ee18ac36a86670c5a018c02c82e906b60cfc305844903ae1c246e241f583ea019c315865502660d2c70a8d9f0abf05a416fc0ed024107d60338107027618b431c8133069600ec05e80ab05be0fc43da8377071e157c0fa8469241e49722afcd630842317216fc6310ce6124c25081f51ac636840b6819483eb019c315865501da07d470b825982ee04820fac1f500cd050e315865502660d2c1a480671d5a36640768143094e1d3c708414382660d240318e5d06963ab431586ed0db602f405d80ab00ca00941fb91b70afe163c8e68e8b075a13841148f990aa2454c740413380ce02f4055806500c604cc01d814304b2397c6cd812d05be48e475a84a707e20fdc1bb858f1d1a034c809862d0c72022c0af8ca885bf019c03282591b3604cc09681430076214475a80d50ed60964099806700ca366c09680ed0076050c4288eb501aa0b7c2518eb702ee0e842af82af030e195408f8279228e01940318e5f00b20094112872d00f63bfc74142df84b204cc03380651b3604b407682df1d6e05dc090813304b20194033803b0286366c09688511d6a035407686571e2a194431881111f9a104c8048e448abf01946cd80631cbe01641478ea3045e09f43cb8f7c85bf0964032813300ce00ec0a18d9b025a214475a80631cbe11a491e855f10d22ce416f82af04fa0a3c3ff42df830e208416f8fb10bc52ce6099806700ca09646cd812d0076) (ReplayFast.packedGroup 6 0x100c06c81690ed5005e099834b0222019c09b8107023e005c9138b510bca07ec2238bb703ae0ddc1c68ebf178201f4174885102660d2c0318bb5044a036c09b85e516420e7c088806701da011c0d2915f035a2cbc37f857f02ee16341ef4017823e04cc1a58111026e019c00b81f90bca0e7c03181fb02be054c5aa8b5905420bac5a780db044a09e43ca8ff8802f009c00c910f0696005c0238850802f0d2c5a8838d17820ba403e837700c62ed42f281fb176e089406d839f078a03b402c81d51e4a13645d981a5002e182c08d867f03b5075603e8063176a07ec5db822501b6124c0d6857f07be1c040fc8820835b018c5da80590a3213740fc81d51765047e0338133026e044406780410696018c08f81ad06ee489c5da81fb03f22edc5d9822503be086437a857f1f0d077e1a58063176a033c02c92330243048442841ad823e009c0338133026e044402080ed00320cb426480770696018c9138bb509b207ec5d98bb7034a089410c81cd0cee1b6c8af833503b9047e0338133026e044421a811e8243069411286f5093a18ec08e8296823f033c020808706960f14076802700320cac83185e5023e041c25484790e12058a08fc3770946054c04582a10c7609e47c18f89024e05dc5d841118266019c09b827b023e077c08883c50272018c09081ad176a100c0318139176a05a4094876a824310f40998067026e09ec08f81df02220e7c09c812901da016421c843f002e05a406c840302421e744348f8310963db43388225032e18842f14017804e00641958377073e03b405e80bb00b22f0403e82e9201207ec5d98bb7008e069406d8225002e3db437286f702ee05d48ae833f06ba2f145dd8bc709ba146c2be41d5834a185a088c139025203b40318059004e00640fa80770082099c6188be717860e94174816901960a141bb832b0826044490d864f0caa181c0ea875884cf07d4181813902521e941bb81fb04cd0a2e7a3849e84cf010403b80ed00c601641458bb517b62f940b480cb08420e9417490530c7618dc31e86531f06183c80586d50e5a19cc087825904ce0d6c1118450851701040438285176e2f048aa862502ee2f14250828b0dba45748db8bc68c4b0104274c0ed0f7a0a2e31c808a850b0104076866283eb04e409480ed00c607d42598b6116a22d5403e83a503f60a145ac41f582722f0c5948c31074a01f40318be7025203b414241df823e009c00c81df08720caa0efc625023e0e340ef827b026e04e40fa807716c62d44201843d0f3907d608f838d06ee077c13d8137027204cc03381f517862edc5a8839f01b60a2c0bb816f178a20445d0428b8082018c5da822500b23dec10c885083eb047c1c6837703be09ec094806701da04cc03181f516c62d545ac839f050b08940c441f582d204a403380ed03e9077e1c487a4823f09ec09b81390252019c0768133017a02ac31287970f9a201c3f2816903be0fc41bb838b023e2d740fac1f50c51047e05e80ab07e20e2c1bb816901da0b94024811f075a1ef431c8421236e2d9a08fc0bd01560fc41c5816900c6047c5aa8b59044a035c90d411f817a02ac1f8837702d2018c02c80cb023e486c5ed8229236e2faa0efc12902721f343f2882d01da124c250844305160b94024828502d20ddc1c581df01320eac3378b6483bf018c02c81df17b6047c5ac41df82d203b403180d70cde2d540ef8b64850b006487a8284851705a40318be117f6309411280d707563db2142c0bd004e0dbc1b684e90ffe12dc5a3845d05160a142d947e5905a03b40318019176a2edc11287e509422f140bb83ab1eda45541c590f48fcb02f405d80b901560fc48db838b178e0eb43f28709168e116c168828b0bf920b6076882d05ca21140518099075a0eac7d9886b10e63ffc5e3885f178921ce602885f180521ae60e8c1b10bf12848db482d81da2ef45fd8c1502d2035c16b8fb30325201e099827b0f2e1f343128137027204a403380ed00c60164403882d074a0ba44228be1177a2fec60a822502d2035c929484581da018c02c8049108a2ed45dd908d0cae182c0d2885183f22eca422c04901da018c02c884517f22f6c84686570c1606948954845809203b4031884517be089c0c4484581ae05a40768059044a3e4c7be860f04fa06940fc8bd0905b018c02c8bc117ca2ffc60c816901ae089416b827d1f66065c7be8493075a46dc6194807900e04da410c06300b21bbc305835d0a36208441681a9034e2f22416c06317b206945e5482181760094106418982d20622403c299168d1ffe08381628fcb018c5da8bb717424554112816f2435077e0bb81de8f9b01dc03d80bb004a1f341058b568f9b01e403e801902b243d41c58bac8f2f09ec099879700ee01e41878159175e0d1c5d44797826609ec2fc81370272210c0b4812900ce03b43de879700b2308c17280490c16069489147bd8cae04823cbc13304f6189416981370272210c06b81690252019c201876b832a05a40768fb28c4b07ec09b45f980c6201c5f0427b826e04e4094813300ce0d24312827b0bf212cc3b581fb1c111dae03184b31c0203b405e80ab00b2034c80982250c56195412c8e2309420fc48db838b1c4a387c0ac90a702de36f22fcc27b0c4a04cc1a48067007604dc09c812900c617e47008c7503f21e940648df106ee)) (q (ReplayFast.packedGroup 6 0x4ce20384608243130401a411f85ce0de41ad411189de47f2078c0c9224e01aa05ec10308ba0532049c2d1210a0b2a033c3bb08b6124202cc4c306d214ba013c573018615d2012cf91067100661318ee2802f138490040098032005c09b813300ce02f405c80ab00c6016466b802506060d2402487d5171a2e2408f83f707e207ec8db857f06ee2e445cf80d7044a0eb4270802702b20e2c5c38b9901de059c004844d233a11245ce85e90921009e0318b8d03f62e441128b8901ae0ddc08f8059169a0e5c7ba80f1170e1864384845b1739009609b801919ae005c0998067017a02ec055806300b200940138b8d1712047c5ca809317360fc4259837707122d345cc8041074a0ba421086370daa0d6c1ae84490a361c245c38f75045608345c74093802e018c5c681370266019c1cf80d903f22e2c02381a503f62e44112811101262d32088c40304321f42013ccd7020e00ec1a5802703f235e46b5921901a23f34315862d0c72048436d80631b06069411281dd066a0f1c63081591ab601e4077915e804f00ec05e80ab00c60fdc1f8879b0afe0ddc01384b30222357c62a81fb03f203246b08d5d043208947c386f4822312cc05e80ab07e20ddc0fd81f9236e044409880d10076018c035862b0c5a1b6c31c842118b22f5c6314111826200ec0318c571ade1f6c6b840278f3602ec0318d671afe04c40fd91b71b2236bc112901309c218ac36d8f992406362476f8d748033005c09b813300ce009c00c83490076128425380bb0172018c08880a1012e06ac098816b02da369c6c281f9059635ec13c907e8357025c05080bb0172018c6b38d5f1ada12cc2f281fb03f205e462a8d611aba3594165827920fe04a43d74111869200ec25084a700c601640888d671abe35b425981fb075631546b0807701920894322863903f20f1c6ae41118262034401d849310b5006601384a1094e005c0998067173a186400c87cd02222d3200cc3ab003212cc87a8159172a0ddc1c58b8705ca2e64077844d06b63dcc0a24111802e009c0998137094e12845ce861907562e240338041019603c60318b8d00b207ec5c882250c8a18e41e381f91715009e00b80f1026604445cd813700ce07ec5c88063171a07e45c581a5008e036c112839f004e00640498b4d0432443c21a8377065e1bd4264863b0cf60732049c11f0156016400c815901262e1c1c6815f01de2e645c482e902ce183208fc0bb004a01ec1058b8e81e304cc00b8111026e019c08380bb00c6009c00c802500760d2c6c185e5023e35ac90c80d101e2110c197832b201213241bb8d79034a3f34315862d0daa18e433c8421039a31840fd90f31b2a36dc10983a505d20d748a98d8c81e3005c099834b026e1efc078812183f63652078c793002e04cc1a580631b062ccc033803b026e016411290130c5607e436d8d79034a41fc0ee85c3066a137c2ee86070ece03cc078875e823f17940fc8d7903f6365406980631b0604e40af87af18c104463ea8349069636aa00bc13300ca005c08f83490696048408881ab10c6128c4378177035906ae09b8133023e0d241a580170242018c7368067025a06e443b4111826e04cc08f834b0bca019c09681110ed21dbc395830503bd048609b879b0222019c00b8137020e06ac0888067023e04b43c981330692005c09b806309261284090816901a206b473781b90dd906b62498067023e04b40998349022203b41d58259086a197c21d87b10e4a1efc13f84708243018c02c8e231c0205dc1d581fb17da382208fc0170222019c07681370266041c0318019023e04ac2f2812103ae129c2508bbd03f62ed440482e500922edc11287cd03aa43d41f386430359075625381d483af04cc00b8067026e044408f812b0242210c251826701da17940eb4267984a0d1c61a41d7875605dc2fc81fb05a6057c112830f054201dc0668fd683ab2d448aa81d683571794320411f802e044409b8067023e048683181070fad047e088811f08761efa08fc111002e019c0768133086a1ec42f187670e16047c1a3839f03ea124c3d98479184a05dc427411f8222005c2f1876d0dd21d9c353876500ce10d43d885b50f2603b4099806300b20d441728049082a0c343db81210f8216fc0d58be70942047a0d5ced50356184c78a8259211a17c2090c111086a1ec418687b7002e11fc08fc809023e136a00bc111026e019c18180170bca048409587bf191604840688067007604ac7154121804e00640ea8b1f086a019c09981370222005c13381210bca077c1fc876884cf075408880270032489c21a8b1e83ab0444133827b244e10d400b830300ce04b41a886e90eda018c09b879b17ce179409981d509c6177442a810b0fe109ee09b82670f36179400b8111017600943df87b90b8217743b387710d4e1b4c0af87ab0f42082c3d382e10426086464c4267826e179400b8303022204cc0338027003204843df87b90b8217743b3876d0ede1c2c374872b06a2077c21a910f0c3e1ec41c4908b0f6607d61fe841683bf127c3da412181da041c05e80ab00c601640968bb5178612cc0fd8b51176e01048aa81d707e20ddc09041d780c62ed4112807700b2124c2508fc702ee0eac17686110e4a09e413e8475177617a443a41d590a6042c3f3411f83821e9a08dc0410cdd005e03380170256) (ReplayFast.packedGroup 6 0xad42f88fb5055530b62ed841104da16ca615c5db0529186615a8619055530a62e289f0984b0ad4153429780c20a5a611c2bb056a2732610c44d06c1307e15a82a71f6a17ca60ec6b30f1503fe07e80ff0b65306e05880c103410a4614e8290983306840b14c17856a194a60ac3cf21ed263e4c783cd130d2c7e0e58b1e980b0f145ca44d189a209c2601c94f039626f2600c1c103f92ffe1bc860697fb14e47e94beb86222faa5fdc47f23d12fe64a981cb138d2fd615d8f4b0ca52fce23484a897d70c3453347cd86220c3452e43ed87da17f21f4c53b0f990f8e1f483e301892fa618d8f32975f16dc8d944bf8b6e2eba090c4bf02412f9e18d842490d716dc4354be58b6e072c267877c970311a45c044cf8e663cac13b8271020e1684267842497c71a4c36546998d323b225f0c5b723511f362db8f350eee1f343a987410b0a084c5e44713a2822b4220dc71308352e36188830d14c92bf6800872e8ea346c43a847098e122e3457e47298e661ca25efd1090be12f6e1ab81ac97b30f441454bd7892a0b82309c10b0c261df25e8c2af22812f1e5e38584979b093c5bd44cf8606133a5e5c5b71e692f2625785208d3345e434c8738978f459c3a94bc58396471a5e1c5bb03962f063be8f2b0e6609c45dfc5a10999050e0c78142977b093c76786cf8d9e0b625a9c24f22823cd4157875316a63cba5ddc3d524191d961ea91db0ec921462db83d510a12ede3ae84af22fd2ed6886827297673cbc1e1861e9763007c0178118975f072c81b4bad82162dfa441c18f11052eae2db87cc97530f3c1c04ba182162152367c6230d9d2e7e06083f0973b14e423488469737093c5ca8eeb0a720abc7974b99881e1efa167c353059d1c5e38b844e972f103c2d94b7396e643623abc24f0ead2e56127916e9723063c8d94b8f8a762d3a39dc73b0ea12e3629d8af49717042c59c4b899e6a1e242f94b8787760dba5c2c3c508d2125a5c1c3d11d9d2e0629c85fc96ff098c59c4b7d88d218025bdc18f05c12de61fe8ed696eb007c019832a96e7166c38646438122190a5b8c24f21ed2dbe03f8085015202dc8bb47ad80121eb24bcc3d107aa25e25b6c37116d70eec1de884696cf12c429d852096cb0f547674b63872e03841fb4b61846a08325afc7770e2a3b5a2f6cf4b0bd92d760fb84da96b348842f74b578a7a147c2cc85ee96ab0f4487b4b538a7216125a8c541169f093c2c24b4d849e072c8244b498b8243625a3c5b50f792ce62dd8f0a966716dc4084b2f8396217a3bdc5b50ef52ca62cc90d89643175c2d94b1fa34609da578c05108492b2e15d8eea9037152440d8f5f22a12b162dc8f34938b072c787487786220c34531487582161062431c3b110c521ce02a832e90df0ff438648438622210c387841690d7072c768486982161f52431c3e706e1217e131885b8b7640da42ad18b08391fc63f887368fff16e43ff461b84c6172430d4853a34209da428c18f05151c362dc870c8d5316e4354484f87ce12a2425c2491dd5096e12e825a908f172c2fe4845a3460e12421c73523c120ce2dd81cb0f99177e2e085de8c13072c1c2c26304e106b618885b90ec21df430486fd0e660e1410b81ac905b04f423048218b72308240dc4b10a92147a408c4af230520260e591be900f00243fe47ff8ec21aa413987110b46106a3f8c71108391f9e0e082708fcb04f485f47db87620dba3ead18d234d1f4617b83b906dd1f362578f9c8f830b5c2f5882a8f7f174c2d947bd984227123dcc03106e91ede19190c48f6b16d42db89b48f67002441e47b18012206a3d7c2bb22791eae0178031041a030c1ba4787817e03043c347a7847e1e960c082d08e2f1c5c86947a18062008408c479d805e05323cdc5c7057617ba3cbc5d70a051e562dd91748f2717442814787841a00cc1ba477f83820c0c26d477b9e6a1df43b38f2b21851dd61de876da3e20dd23b4c4ad23051d963a985828ec717945dc475f8b8a15042f6474b8e962b2a3acc5cd0b651d2e2a08ac48e1314f42a48af08def14f42a48ac68deb14f42a489ba8ddb0ff48ea46e9882216ca36ec0db1fc519f61708fb10bb90b7679b82dc8cf702fc0d046798a762b2233bc2b5143d19be2dd8c208cc716d42dc89988ca715048a8464782f60312321c325073118962da86248c8300243f1463d8d5209da312cf4923a118860048832836b06d411e820c8c3f172c30046199f6a17ba30bc5b70c11184e7958f310832168c1394609895e4382303c0d5206113de21784f6878f035c1e3411b8196046a2fcc5c516d516fe06a920a8b1b01dc8fa457d82ee427a2bac3a30f0d15ce02186f489c7033c82644df8472453a260c0cf20f112ce06c877e893b035c3bd4459874a1dd2228c0390ec5047e1ce811e80cf060c0334443848a44b2210c2bb1e7d10560c2901e880701743ac43f981921d2a1efc4e10fd106ae0c181aa86b714a478c4351847a19f2026c04d03a50cee27081d4866b01e403d90ae861f02bc058820d00660dba182c4b121c10bb61e8849685d73b6410e42d38b76179a14bc6470002003c84c4285801e0ce213fc12f19e909ee2d8829484cf3da403641df8426401a0ebc3bd048214ac2bb41d5867618220e6c1a923dd06e624390be835b0c4442340f1807203c20d5c10308b104de0d2822f03b5))) (q (q (ReplayFast.packedGroup 6 0x18c47e681f69cd30bdc0884e3f986e03040568e3f1c7204bc6299011187538fe6e38c3f04fa08bc7368e3f187603445b4907f1cd107de0fb8c3c9cdb19747b18dc7187e09f40b28cf5026e034c734cc3d1cb307dc6214e579ed201ca728c17d1c9f383461d427f9b8e30fc0b2818502fe30dc623827f1875393687f8c4c9c97034c5a54e3f82f630dc7a28c389c6f05f40c08c3b1c6e30da71ecdfb188d38e670b8e0d187605ec0be8c371872311c6e38c45187e07ec3b980d3188538de7c78c389c6b3f3461e41ef83de3112719c0d51a3d38be01e8e0a9c5b089c1198c4318a6039c1db8ff085cf0e74173835c9c5707c46214e299886389e0fd8c449c4b091c08883c1005a03122aacc530b020e8c06d84dd044230dc02e817503c230fc11e8c4122c21c8c2aa85eb1c1d07860ba805d04fa388c7c986110d0200440f04e23801600347cb4e21848637e461f4e1f80f606a49024e1d844208dc11c8c3f188e06a413e81e10cb63e2236ec5810db9386e6298e17875a0ebc6258e0f88563142706c12f186d1ba6121802f020238342d986e90bae07a2706c02f048613e46fd81e89c1731140f58c3c83bb00440ee4e09869612846274e0782ee30da702c2131881380e89c8b4b1c0200f4037c0d500dd38061a58b4a9bfb084c12b433d875a0cf26fdc28918892f5603d8bd49bf32d2c6fbc0db04620d2c19d4df3871231226f8c001001a3d9a593cb271bd7311c0ba8c36964f05945934ddb83d631126eccc430452036c1a5833b1b9330fc6e3c1f31889370627082e5075a0cfa33bc677149d36fe21784290b6532066118c809b7b315486e4db9a4c230226dbc481210136d60b790229b673db43cf8013067102ce24880b3018936c61fe8716976b063c5da4daf803e00cc1974b21880a2c826d6c6d31f6d36ae13482b122c936a61e8849e8d6f093c35b4d598642337a346cd59084102ce05b80b3010a02043464da78b6e3d822bcc5790a653696707812f1b2d2ed61328bb49b4316ec7754d9d8b7645026cac423065d364e20684669b2343fc84183949b1f00cc018826e822b0c8408a90de9b1b020c04290549b17121c8154d01856a340463f48e991d20f444694d899f7a0fe26c3c06b01da3da40914d8581da048a6c1c38b01c20ec41f94d819e1a442a6bfc17505bd33c606a8cf09af70dec3034d79891a42026bbc89d039623ba053c0db014d35d61328201055935c625e85309adf12f42b385309adb0ac4775469984021a626b5c5b71e1935a68b1820c9acf14e48e14d65a1da43326b0c01f2079357e0698fcc99af335c01a4ce38786338a6aec5d3091e180212ac2551f992bf61fe84af0622132c1ab8afc9ab70afc13482a6998316e42dd889096af12f466045578aae426a19dc3ad067517be064806e8b27009c2bb83c30c01147e2c987470a3e2d5c2ca8f4a8b271e343ae85930bdd1ade76682b10d6d356690f91ce9aab21c43ee81cb0fe91a8633986a0866f018419b872c828b03d40a24d53a2c6082a6a8c3bb23f133f60b4812f19f9353e8b18efe84ab3f4412a4d4d807201b26a4c01d1a91352e13482a898cf01ec03c8c66814f08a40534d4980620cb26a3c033006209bc1794d4580f6088c1098f569a87003c00a8f5c85a71ab41694b8785e22e1a6a0cf8305bd34fe1b584649a7b11ec2304d3b81a648bc0374d3980aa074a69bc3bb06d91d562c18755099534d639f878c9a4f07247d64d2580aa3212691c38b220134862439092976f16dc5db4d1f80b63f7a68ec4f51de5346e0bb82de9a2f0e9417483389a2b03bc0b38144837b083c10581bd0a5d344e0bb8126880718a484e84029a2312dc2984d019a021b2a687c5590a6130061248c009a1b0abc5be4d0b88d21262684c2b305b134161a9852e9a0714ac1b74d018d7233fe13282a899fb03440c98fa300d933ee5ee84e1181520de004883690c7218c85043c780820f1a2dfc39f0b7d157e095855e8ae703342b94cf98196409a3dac5bb0f6900662dd801899ef01747be4cf38476423a3cfc05d0f3d33c61a6803f00d90016341863100d600140ee4cef825e16fc1a58f150e9e004c001909899db01e45914ceb8b9617f4123861e99cf14e42c14ce5890612a22b1c5632175338e11d914a976b2ed463f4ce18a620d442814b59856a2d6266fc07f010a0e5a66ed0ff21060e4266bcc550dd13066040807f015202cc60c4cd58b624372669c5af0b4e0a4a27ec4fd0b65333e15a8eea8cf702bc33d4ccd80a60462640cc8114b133260be8162881f103c1804b978bb62e5a10dc2010435331e23c90be998b0c841cc4cc384260b62660c5570a6132ce109904e98c705f463181a0995f39ec8e08e368f3b1e741054c85810a3212654c2b50551328620691e28d1b1a342314c99846a08ec2984c8f846a082a646c201054d2e7e0568b9e89c721bc5734045808a138a645c1810299321617880349853318448142fd85fa0db22f8c5f11e7e30a2331c5bb0cc5317e62f89549907171c8714c81944e0ac44fc4c7f856a0b6a63ac411020930ce0a484608bb3176462a85b29847308c6194c7384ca4592631c0af015a0b42630c9650402270a62fcb1b0402289a62cc427085a3c22374c5db0dd131561358c5498af013c7f74c5584da00d261ac3b507e12fb602f8bec9867280415f89ce9863) (ReplayFast.packedGroup 6 0x30fc1158c4b186e07bc27081e106c2311c28e823f188108f606181cd18a230dc07580971c7e392c6278c43165608ec11a812718a6310432b86ef088508de14b823d188201ec0f782371886392c61b805d0486311c0ba8f931f0603ac1518c3b0e9e2d2a221c015187208ac625844908b6116462642a396960a5c11b8243048a314c0e68c51002a30e41158c4b1bb2052c62790911ddd0a5e0e68c51002a30e40818101186e07bc075802f03b60a5c62984f904ce07a413c861102ea1ba46234297852e2d2c11584fb18950a5e0e68c5103b630dc0118029189e400c61d8169169604bc0e68c51002a30e41158c4b186e07bc0758f6d052e01f41a48c4d1892116c77641db804600a402f80c71c7e03141da8c4e839b37241518c430456312c27e8c5309c2073461b805f03b6196c22141cd986e03ac11a82391882311c13e81cd1a2513f61518c43186e05dc0f780eb00be08ec27e82670c22196e13c8e2c84cf00bc03d807d1882099c626457d89c2051a151ce4b03b730dc0bb822b189607bc017814709c2314c0ed807b00fa3104626824104cf14ac10641db986e07bc0bb8c4501d63db4308812904f2179415041478dc6350c19f4015828e00546298c3700f208ac62581ef004600a402f823b09fa076c06280e301ce2d2c61d8c4f025e0e7c59141db802a314c61b816f00f208ac625805d03de0e6c1de83b70c9a313462786e505d2380419c4147988630dc6e38c3f03b609f46238279028e38aa0edcc43028e371c61f822b189630dc011802900be076c1cd839f018a44e45a5874d1875076e6218e4b04cd051e725801518a6371c61f8c3702de08ac62581ef01d600c402f80c3048e09046238c4104fa0a8c0ed8267028e0eac1d2839f089231446268c4f06ea15b42508fa4802b371c61f8c3702de08ac62581ef09c20eb400a857d1886392c32d827d1c36311a2bec0150456312c6e38c3f09c230dc11a8e1d188100561158c4b1b8e30fc2708c3700be15f400a84431c5b09f43cfc2cb188d00561158c4b075a371c61f84e1186e05bc03c805d03de192c3268f630dca005232dc22b18960eb461b816f03de01e46e38c3f09c23de22bec22b18960eb46e38c3f09c230dc0b7807903de09e47bc84438456312c61b80eb004600a402f80c71c7e031462783b5076231442be8c4c84cf30dc03c816f01d607bc308422b84ce196c61b8031045605dc0b78c5118720efc3cf422b83de110c13384dd186e08ac13e8c471c3608ac13c8e2b80be0b2a70dc239047e310c6208e4b17a9110e1158279186e00bc02f8e1718a6110c61f827d188e091c1654cf7988e44846204b2b986e008c014805f165501c678a863100e12cae82f80e7188e3fc413e8c3e84cf00c41a2822b04f230dc0f780eb005e030c1cd83bf07720ecc0f48c51189a313c61f817700fa38fc13e8c47188a3db40948fcb169604bc61d422b986e07bc075822b07360efc1dc83b318a23134627817700fa38fc308422b9696099c6218b2b189e00c42088345186e03ac02f842b18a205dc0938f15045613fe094812f0cb230ea115ce4b09ba30dc0f78005187e08ac27f810118a630e41d78cec8cb713d461f42679656313c011802900be196c07382671c352cae7078e3f00620d1426e8411186e07bc07581770742184403c8e23187230fc080822a8cb730dc0758031165608dc11c8235187e311c620834509ba42540e6c65b03992cae61b81ef01d600c4011802900be031406380e3169630ec097816919ee01e461c879f8202040c78941db8cd21a040d4801784fa076a00ac017002a0cfa3b9ce0106762d2a280cf911a2d13f6011802900be031c71f80c5076e313a27dc1f11bb108ae27d85010b6507be11084fd18a600bc11581ef09e207a20f7c22b03de310c1138e3c89fb08ac1148e2a89f313e427e422b987e08bc623822b188200bc77f45f78bee14a42d946c3877a149c8ac42c38bd230ec0b48279018e02a4621805f025e03a46228289188e38b416b82c30d8618bc0f58e348dbf0f6c1bb8ef704ff1124238426784763e9a118c2d71a89065e3cf833880e73d8c0e6405f969601cc02f8c4f1c7e1dcc6258dc7187e03041a68c491de610ac26e84ef18a2314c61b86491c7208c40f08ced188e060461c407380be313c03983a118a21dcc0b2c42b189501ce5a58e571876017c6278e3f1b8e30fc03980790002002c61c8181186e311c0978267211901ce72b8c3b00be313c71f8e371b8e30fc0b28b2b04fe1b7c628822f044a12546238e5100e618c43398eeb032d395e02f8c4f1c7e38dc6e38c3f02ca05ec0be8b4b1872311c03c822f0dbd38fe06a8b4a9c6f2d2c26e8773189605940608e37068a43fc1778c4d189201f471f4e379b8e30fc11781d9188e394472b8e369c7f00fc68f47738ee630da5f6c34720b91dce02f8c4f0ee630ec1cf80d919de2d2a3b9c05f189e0e7c6e38c3f02f605f45a58c39188e03543b9464987563964625405f969638fc623817d030230ec61b911d00be07de78a874e80bf38fc623818518a239440c0817d187603440fb8c4b1cb230e403c8dc7187e017c0b286311f9a30f45f686489cb30ebc1d38c531cd231325f6cdc7187e089472c41f79c7e311c0c08c3900f205f461d80d1030a314461b911d1ca2371c61f8165075609645f68f151886)) (q (ReplayFast.packedGroup 6 0x4461e81a5169600f40068c370046031c058806b025e311461d913901c601bc1068c431892312c0ed82ef1de610a426e8f13240a44d4711401183f23112006c023018e2d2c02d8c37188e05d40068f930d023e0c0538c3f04fa005c0089094814f2d2c7178c37188e05d45a5805b0046031c006872d0c5600546248f511c1a30ec62281eb014e30f200acb4b007e04da006cc47186e008c055801500f601f4000800d1882313408e8c3d035e349462481370c561b6c00b8ddb187d04de01180c7169601bc03591391c9d04760058c37188e371c61f827d026e1a0c78a9094814f008c0588e031a3a312a052c49508e9008e01181d503b6312a011c0a5189e008c0ea8c4b1c52371c61f82251696392c0538c49007e0d3468f8df100fa137472640a783aa312c17780a71882020c0528c4f03aa312c0328e2900be04741a29121018a311c1208554823b029c620805f023a311c09c85e9219d04e67148dc7187e08947258b4b00b6008c0ea8c4b0772313403e864d0d8e029462783c118a6160406180a71882154c28d8429085e35a208ece291b8e30fc1128e4b1696016c01181d518960ee4626807d0c9a1c941df8c5122ae1a6c0528c4f0782314c2c085eb093a11d46228c3b092604e460d40a7814a313c01181d5189638a46e38c3f044a2d2c725805b00be01ec0d48bd522c23e4c26e868f0e4618bc0378c4905de43fc8fe8345189a314c061851d0b02029c1048553056a41c4623406f807e0d3403740a5828e075462583b300ca2d2c7148dc7187e392c02f823d1bd6448462080a509ba3bd4624803f02ca1bc4317868100d604747ac416583aa312c1d980a509ba0d1417181e1189a314c02f8065047a37ac8908c410a3a008c1ae8377208a05942528cd0814b07846268c5303aa312c1d9805f00ca08f46f59121188214746e38c3f0352008c7148225002a2e8c33f86871f361bbc36382090aa215fc1f9837706be112409f80a4847b0784626807d03aa312c1d9802300ca38a46e38c3f044a392c02f825517aa08f467b42559c52371c61f82251c960784626807d1696016c01181d51896017c26e8ef5189200fc7a884ff186d08f60118e291b8e30fc1128e4b1ef209f461b41e183aa312c87f84dd047a311c0118e291c96371c61f822503c230da11ec1d518960ecc01180651c52371c61f8e4b00be448462090ff09ba387c0edc42b02cb30dc0bb8c50804730dc1cd81d5189601947148b4b00be385c629816518a20e841d38c4f189a3e1487f80230ac2403c61d416582ca07561338c37047a2d2c7148dc7187e08940ed8c4f04aa392c0ea805f02ee05a46288c3b188a3824613411d823a30da12ac4e104a9099e1d283ab189a31440ed8c4f076a2d2c13383491c1237cc1f8426783b6313c7148dc7187e08945a58e4b067609560a38c52847b38a46e38c3f044a392c11e8c53075a15f211ec1db028e313a0edc3331c52371c61f82251696392c02f8df703b60d2c1cf8c5304aa31040418241018a30dc13387990479095612a8c3704cf05bc0b48c3902a630ea12acdc7187e01ec1cf8b4b069638a41128e4b047b016c7f64237844637f2115c38907e508361a5806e83e708a47c941ef873e0d1c81641db989630fc11280611c7e0e6c6fc8c53077a0f0c6268c5100fa0ba47008e070c29073625b84da828f389c6218c4503e630fc0fc8b4b187a040c61d8147044a392c61b812f0f063f340058fdc828f19246288073186d040e072858b076e403a080c2ef022102960a68c38813305b48ab407398762d2c0978099014602940398063187e0404623841504f23daa080c0990146018c67a8c3e80e7040402f807304764012080c0150056006c0168085189a0e9462584ef23fd01ce61d8b4b1886008c1cd805f018a01cc61f8101188e051c1618103215613c42bd410384f230ec16b8b4b0046028c1cd805f0922040c2ed840d18723f140db865d0d8a0b04620820d0a5232841438c44828f311c16b8b4b025e02640528ddb187a13c412a86651c09040661d8b4b00e6040461f410380ce31341d281648203017c2fd80231bf60b52039c02300be1d345b482790cc2311a011c245048e30fc5b48c46802b017c0148023006230dc1158c4b002a30e4080810300e60e6c1d683ab074a0e7c6298c51189a313c22d837506da149c2d985f51dde019c61d83e3048a08ec1238c3f1886311c5b48b4a80e7005461c8c3703de03ac011802900be07346288073028e314c13383c3018a076c62791391ea630ec6218b4b025e06220edc22b189638040a38c53039a31445a58c3703de017403981db04ce2c9c7f6414780e607346288023002a30e40a38c431ea6313c1158c4b046e30fc0ed81ef0ee5051e1158c4b046e30fc27081cd18a201cc0ed8c3703de008c014814702d230ec8018b4b1bee313a039c237187e08ac6258c3703de08f4039829718a613840f08c47047208fc6218c411c422e8c62786870dca45746e08c4d1dda3122039c0c3046e30fc0e68c510456312c61b80eb012e38fc7258c4f18862cac11d8235024e314c620865d09c201ca14bc237187e30dc0f780eb048e09046238c4102ea09f47fe423d846e30fc0e68c51002a30e461b81ef01d6116c626807d047a0a5c6298247188e05d47f34297847a005461c81cd18a2116c6268449046e) (ReplayFast.packedGroup 6 0x6840c3800900c61ebc3fe406380c618fc147467d8f62018c3f1828f04f60abc33e47e380121f8c3fe47af801244f43d782af20f621023f1c0bb0f66061c3d883850c8119f60c38065033a20dc87284691e85170e09d922b0f590e162e185dd0ece1a9c031826304e2300433e40bb8f6202ec2e78063052a0984004828f055e145428788390fc620ec2db90f10382212c0fe40bb8a1e145428b80bb0156018c00487fd107620e41c2825f03f90e160e0910b0e721ab41c2864098a730bc2d690d498a316dc3b44c4f951a45944934c4d8a5e14d41208d5291ff08fc47f4c4b85923572323c37b07f1020604086469893084c64342d58bfa0b520cbcdb3001e065a623c07700fa31b222bc45707760bf261dc4951875147e29e851e988b16dc2dc8ac09887102c2124c41972e335a61fc3a30b020f8257bc70915ed30f61de8d0298770e7406c8099204930e605680c107ed2e167918b8521a930de0e59196985711842d685308dbb0e8c36e4c278bfe338c3004c2380760344098806a97db01ec1118f928cb7039c1fb464d8cb619323f5c7eb1fe6345a5eac5b70bcd2f061b5909a837f13140df4ba58ab217f25d1c4ad080a431c2124b8d8382465a5c5c5b7061a1da25b4cf2d21a12d2e2e982ef109e0d122c4c3d10b112d1e1a98b2b8ace426a593c17d1ab92c8e62a8035098a4792589cf3515471c9c365818f1e7a343424c49c3848e0b424e0c2b51e7126e60ff8d70936716bc2d681048de702d462a85db0de636f24d6c89d0bd2436c44f49a19a52365c0968c06932f0ac46a5498d84ca2e2a3a6cdcb1b76370c6ab874d174926166a48424845f08bc1168e5292e315646c54959856a33fa47fc5ab0b6235a2427c48d2275209615f8f3e8db7059c36d46138b8a184a361c2ff0d851fb60b48fc48fd70e9492a42e786f20b9a3dec39f17d91e7e0648d4c8bdf00e42f747998762348a3c1c5d31af11dce03b8c6685bb16ec16e45f19dd217c23aac3b30ab51d4641282de8dd316d42dd89a48db7032c0ca46c78dca18d4035422b876208aa362c2410a5642b213dc5a904f505e60bc85eb23351a6e9228eb48243045c08981208d1f0c446b242878b6a0ff43b0886f0e360a1c2274199833246ac4e143ed849a15142c24199930a066428a89b30b6e26b44b88f350ea60fb44e083d51d9e23fa1f6c515136616dc3ae8735130a142c4dc84ad07da132a2cfc75d0e1a1cd42cf84ca8d0f3cd41ea872723122e0424b467f8a8246221f6c30d086e265a0ccc19907d907960f281e70aed066633f819908761a3a340c19d095106661f68199078a12a483d82af030e42e44b8463f855e42e20ccc68112b217542fe85390332270431f85e28d0306644e08fd30a7218fc2f04199833210d44cb419983320fb621d89c2833306644c6898506121a0434391e913721fac3f685c10ba617743b3870b03ea2684663814907d91a1e343868f968e270a343c199131a2614288850b136626e40cfc5b7095a3c348ee41998876270c5a38681109e0f9c3f587ed033e06642b183ed0c0616442ea91448d070b1c8fb46818a2e270c33fc5b508fe1ef2332c04f072919860e590f084eb13348d082748cb7196c58a85491631196e29e85411625193658b8b1d0a762c6a324cda5180d185670c8da3025e304a309c4b10a92139a308c5b70b7229b22fac4ad0ebe34d42fc457d8a6a14bc120857a8ac31d442c1455d8a820472161c4230585156e2538fbe8aab014c6ca451d81c6068227fcd8f05f109d6132827489fb10fc43f44fb9bfe13e66be812f17b913d612181e889a316dc79c449d855e181223ec48708eb103486a44598c461aaa221c75d1f3e1cd486444158b762f021dfc4ab0b3246b4298405f80be16b469f439b8b76184a1bacb8d14e60c2c5514361873e33ba1afc16903290cee13284d086471744240856f0bf90b0e02987a1065d0b060438215195d0a8e2e88600852f40bc300428786f21e1213ec20d073e48da133c1e3185509561008b66847b14848c282a68413156484841fb984627e20fbc47d186507ce019820b0422090402c41eb86d641ca0f0c3d10b05077e2ac85fe83bb15742ad41db864610920eac6cf0b0906a604283bb229105966cf8d31025a303a0a3ccd521c904e60c1814c826f01dc11182151ea90476256875481d3485c20e40a7a02a09c2051c53b0b0501ce29c8d1080bf0dac29a4023848e453200bc0d703e500560c08cc880230e2c87a80210fb5003606c907c800b013c64240039b923114001822503f6310a001c023001a005c625800300e644e2001c00d014e008c0748005189a30ec00b8c4b186e2d2c02f8c3f000618ac32a86db21fe13740ee874e800b30dc1d483a70021000e61d805f187e30dc5a5812f014e008c074800d002e312c063806b002a000c6248ef509ba07dc002405f9c1630dc5a5812f014e310c0518023018e02bc02f8fcd0c661a8c08e8c4103be1e7a08ec0a3001a005c62584f50cc9029e006802301ce029c62740a3801a09e40518c3f014e30dc0118b4b189e44e40738c3b0e9a310a051c279014630dc01180c71696376c61e80a7227230ec09792091f99029e00b8c4b00e70e847074017986e008c1cf83ad0756313c89c801198a601cc628400d9b92017c0088c3d034a008c057800d002e18ac36d9034802f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fc3088305050e0c4c51a84870eee1a741f489d50baa17f43008539055e26248278cff03fe04f402f846305462a6a1f4c7770d3a265c1e9c13d03710dd629c849c86272f8418242a386a6369a143c611050e46a453a4287860a0a1c1518a9d06ea2dca151c13f0c220f4c53387b315123e841a98d20850f0c1430891a9027e11ec30887b318a21df454b87330c82478454d4205850e280c4af839b040904fe1518517027d0a8e151830517c22624183cc3712550b3e25e8ce0854728445f08a08840b10fc452413f827e08145018a6d12f6099449081cb21e20a8a102c13f0c2208141678a7714fa28b44be892303961d5c3ae88330a720c1c53d42cf859e2a3c4948bc3130d0b3e1fe82cf0626244c5e1896686272d4c3b0871107fa23e443a84fc859f28c4493898110721d5c132877706a614e434e8f2f055e313c82781ff0a650816504875d0e6a257c485850f0396442c505413f827e08145398a2b140629b4308875d0c460c4c5388811060624841008ecf059e185a189ca6d0c221d7449087570a720c1c0e5897a860f1a5c39a8ec9099a07fc2558530840b081418283d315360c1c5d54305a3562a42143c611050d081610282a5a35629fa102c3fd0c22081414382a50baa179c35f831307a62a5c25e8b2b0ace14c41a981ff1dca11a430282af060a0a9a1e9c61123510c4e3ae87352216177c183c989039624aa182c26513110a961fe82a51e6a179c3b386bf060a0c1c2f08a34860f3b340ff91431ade2a5a182c9d31656159c1a98ee508d2479a152c3fd095a0a94134901a854b2d244ea4287a3522842102ca77040a2a2c595835307fa17dc772420596922a420a0c23f037a1ff46a7413f8282145c09f4203a0e61cac6874141827e05042868a67169229820a0c14114ee29a453f87cd16e505060a0813f0c22080c102828714e229d41ab87610e36177c53791e908d2113c2cd90d8850f0a948f4846915fa47a42348a9b050e2fec54242a58c220ff4188830506ae12bc57e91e105fa11a439787350a7217f438a87410b7a2de429282a50b490c163b48a9485fb0d5c87d4205828204fc308820514ea179c35f85df14de47a42ab862716ae11a41a982af03fe3b942d182a6840b04fc28682030c220c443be8733235e490c2cc868f152d080e0a0813f0c2229b454883fd04062a341ab8b5f1dce11a48f48a8b0b8212c47ec830484072a441fe855916922a2c8f485570c4e11a41a982af089e167438c4141941228144208a02827f0bf409f814114c6143c5328a5f14c20fa448f414185fa1844101814114d21f343c94141840604fc102814114e60d5c6d3853b0547143c537420584060bf409f8a7110ee31442878a9484070bf409f82030c2229b45468a7706ae0ff454787771dce1a743a0846923a20a8c5454203941a28245018a0502830c441ab8afd173a43ea09fc13f14ce2f8452f413f85fa184429b8a69140620d45388a73106229b453a83570c4a29bc2e88a2b06ae1ddc40886171b4e1c5434e83070626081410185390a7e0f4c09f8b5f08a6168c234849d055104fe09f81410c190f4e1e9825321ed18963128a728f27204453d45378c220bf43c9880710860c444088a9b0eba1cd429b4843951a29dc1fe87771dce1a743a0846905470a8c1008926900f28345048a0507fa210a3c9c793062231444088a948f2729dc5468a91151e2a2c1ab86248bef11a43204537965246ba17ec5370ffa2cac29b87fd0b5a0bf43088a2914ca14bc29c8757123d0bf617e853707f618442fb8a6914e629b45378921145631445cd8379107117de3c98311108217da3c9c80705fb14dc28c8567165616b42d482fd1dee115c06180c10f2618140f382d48ffb16a417e845720e917de6288a788a6f184429b83530bee143c3fe8a5d14ca296c1fe891f145220e63ab8b9d1dc91ff65b5836d05fe1ff441c8a731242184429885390eae28aa41cc611107229dc53c87cd0ed120e642088078c222a3c493883914611ff65b5836d006614ac77f8f2e8bef14dc77b85191ade12f42b383510f2514de2fb853714ca247c5148611109514de29b87fd0c22201c4208a73124228ac425cf350ea645c45a74841862221ba403c807124d20f621f88c2907715ac423483997360f4454188379e6a1d4c5fe8b4e900f14cc29c8a8f0c221d5c5184537897a159c29b45f78bee201c2e58f2f22c615b41054807965614623feca7714d229e43e68c508bef08fc10581bd037617da3f1c32723da10923eacc9901be097a3d9ca7517d62a423d8c5b30f5f002480b46cf969e093c36747ad969e2f2c3a9472b898634da039c1ff00e519f62e991de8c83159c8f3463f890e187a310c5cb18660a5a2e1cf41093d0a8e2e882a30bfa0abc29c82a70b42148205ccd6b221501965dc8c11092a303a031c44906d900262e18063001220ec05c863f054218842ed8435001220f42e085dd0ede1cac05c8065106e48742028d0b08651886004863f107a02e432087ad10d2188231fc5e500c5170e00491ab0a1e20f21c2c2b119863b3205cc063053202e205dc53b033102e6031800901720a7c41e40b9a286201a04bc09700d902ae256918080c702ac2e1810701761ecc32080630faa1882031c7b10c8202ec3d98009086a10e490e8063070a1ff2055c0bb0f661ec405c80ab0cfa) (ReplayFast.packedGroup 6 0x2c8e8d0924e95fb363c8f84ad38ffa312c0624acfa37a2ea429c8d04924f36340e684b7064e249a35ac0c30d69247e2d6891f08492b160f2828e92530c9c18f8928924f0c7c4934aab9b1241a254ac3530a72435a3a8c1770ea12a4e164872a8c0b12841f182c70c0115b66b78d4f0c0915ae2b6856b01892a361008a8ba2ca359c8be4a89849e2d022d3c55920e614bc2d382a2950b0f8c1ca4a7f881a1efa53ec08f072d29ee29d917c854729dc15184f4930b33ac2bb47b394ba1eca466c5b7203919de33b8b1089eb156446681de848b10144c241e983d213d41224a798562244253bcee11eb617fa539c2cb0b2529c60be8600945314c429984c306d9233683285fc9177233445d420d807a08323d7c36d1aa228a20eec1dd0a6107ce3d781f30069123e247825a84fb0b9413e41418ab2174c4b8814094db15640a0c1410bf929ae2ac8fd294d3159c7e945c3831e170a533c5b90ead0d961b2836b0af928ae56286ca93af45b45c748bd886a0ca2102c8bd040a230a294c4c50a51270e25e8351145514a63d785290106275a3a5c42303991bde56689c3142919e633c86f70e9529963ae90f90e1a1cd48ec4a63898607ce0f988c0941b02bc058857a8a53009c3d78529016a283252fc23b04bd19e65698679159d297652e8a5f1581298629a82410a5d297e184830d15552976185830d1549234655488d085f310a421782f894b7145c2234a2f8b6e3e72516c0bf015a097a515c4f10a6128a62b586028e671ccc5df4a0d8986275c788857a91830da429a48198a762062418c07f010a02a405b883084fb00fc13e48bf917e232423588c089d713ac6df45618b8e1582018c031065d234654e8a6707a22a2245dc8c511760f4446048cd91a2239c1e788cc9407280c5ee4a0b825a366a468c3cd07aa2342502ce331a3e03246564a039cbe0d2c73142418482082a4ebc5310a6602143d749d58192034463d49d38766196a4e8d1d322f125f601d80390005158629e85608d371a6c4be9021181d270e1008936930f0f34557497da4720d1c604497b8eca2e045dd47f18fe2490a4afc30d0b3f16e42cf4929893a249e22991e48f2735641908792924b14e43ab49238486091612285fe924311ec8f344b5896a2c8208ac11521be247e08b81130939242e08a90df022e044c6ac849c9197174c5be44f7909e13da191d193064521de06d8c3e9073027441c40a5874202921b0c0d106c1213e2e9884e90d304fc549484b80f2311a2dac5b51889210e2048be6826f033409b484181ea36d236ec2290db909f61a5827c8583092416048398136388a006c16d001902960b680a48c3716ec30d437588d20dd241ac30d0616232a418c3f7072520b61278fb6864711ec19191e70ae214921dac3b5076e0b5240cc53d1609123e247902a8f2716b43c9849c902311a48494179875e05e2357c6a50d5e3c72403c035093a2e5a3fec2c70aca47da3e6c1d1039e00d21fac0af01860fd23c9c11308491dc625b8c2c8ecf06044e143e587d60f9406245e38baa0b242f1472f8a7247aa0dec1bd0a651cae16380c48e33367c0978c0e8237046c10f429584da0a52379cfad221a3eda004c11300111b361278cce8d1f114c2d94627897a2c8220dc3fd08363c9a312d0db027e450c4eb4621a28224aa2ecd163042116962db918285f30be478941418ab205040ef413f8bb2145c09f8a9113120c1e1838a108b3b465c508413f8b4a04fc43f888d10d6230a2cdc201179104fe2ce813f04071ed410185e71e6a1ab43b385e1125618244c44203a2862a4209fc13f0f6a080c2e984050c4a18845f2859a8c4b244c5f289668c432c4c49242039462274454185d5162505060a082028b27164c2ff41dba3562a72082c10503b600d230bca11146a0ac44ea46058ba2159c302461184ca2f122fbc5f70c220dec1bc8ca68c233aac1bf8caa8bef32b475d837d1d59178e24186008bbf072c19d44cf899e1b322ecc5d9086e04fa2ecc5a50b3a04fc20285d9235626245f2892a8bb32a445478a311506230c2f1818f0ee21b4c59889268b4b10e409f4015852e0054300459d886a04fa2cdd1ab131100260048c42810300240404599801231022b1c009164514fe0048c268a6f002437941218012048212dc00904b506a600481a88a4b002485b41dd8012077227ec0091c49137e0048f84800b002400240238012008a266c0091b7912ee00485d8893b002425d40b3801202ca231c0090ac50f8e00483e288a7002462a444f8012452a20ec0092241102e00484de87d30024852431380123c0a062c009018900d60048034860b002420542a989362e748c4428789862e62102c311117504fe09f8287040907ae2ac836b03d630bc0de85a7054708fc0ef4287890e47a433e4205827e0a1c102840d090e11f41b28d8b0c4233ac2bb84ef21c90816143820514e610fc462839b130d081609f8487050e1844423853908763cd43a9820514b6078453542058c22081414382a308761ddc34e877d1e621ccc79a87530e4e187c15782a91452206451783110b120bb46d4870d083a3e8406b816d0b4647641d38d45054d0aa609f8205050e0a8c308861f055e450448f87770d3a187c15783110e1a0fec2d1882d05510a8e143813f0c22121c52f8a8f1e6a1d4c4238539087607845414287840a)) (q (ReplayFast.packedGroup 6 0x2647318111018e13ec275436f8222026473180c707b60ddc1b744eb80b61c0c37f862f001a0004036436f9dee044404c8e63018e0f8443b857f1cce13bc8218a7f141904de04c8e631cca0e8408880c700ee35f402e8177026d0b560808e6682f32f7401c80991cc60e840888d7a826f1cb466d86ff08920f6c1bb837b1dee3982088c111013202c409b84ef144104de08880991cc6031c0588e6707460dbc73286851cba3bcc17784dd09d613cc6be805d02ee2f7409b8e5501be038c6448dff09f601dc24a876b1a0e014c0bc8e5b04662a1a0bcc0ad015e02a422982d4826f01747328e670132398c06380ad015e02a42c081371912013c06e84531bfe0b5472d90a90f8205e209bc0991cc6399c2c082291cca05dc02e83a3018e01dc8f981790e46396c2a8851b11fe04dc72946858132398c1e3c34d17b90dbe21581118132280a072c2f1187a0dbc1968e530a3613641038e30813303846448bdd154641a45518a531cce2f740728dff01c232240738e55078a031c05880af0c5618b431786d50c72026453d83c71a0e2bcc7328685020239742c584ef022243fc2bb82e31cc2146c1be83a706b91a165ee805b2396297c02980cd1ca61a140d7c4d9035d2bce5ee8039094210ac8e580530b160fbc1bb8573011a38c410a84d9035e394a078c1011cbd02660728dff14f62c0c0788e6101322bca078c0e51bfe294c7338a7b1cd22c0a04cc0e51bfe29ec0638bdd154618c4339862b00b602640c980e71caa2a8c5ee80e11912092c07843c78c6219cc31686390c56016c59d83c719f206540c98f8b1c62092c72986c50f0a02647304b039cbe18c4339862b0caa2a8c5298e6717ba016c0728dff01c232240738e55018e2c0c1d28a5f1cc212846be90291b8a019c2fd8fff1cb52c0e31586670c5e0334729833920ba345c1718e5d1cc20e2461e4af388563992551c0e509f52a7e5ee8a9789f61e7a342c6851c61294e0728dff14a629ee0b48d7c94a7294c72f83ad01ce39541148bdd01c2322401c807701ca031c27d8fc894a7039c72a822917ba0384644803900ee03946ff80c70856399427d83af02da3f22510cbdd1cc6280c1a68ef31cb926f62e5884720ca17fa10dc21b23321a52148c5cf052107ee15a81fa929f12c453d449ba35629544fa82b114450b4e1698a2085af0abc30085ff08d214e424d82d70b0d0b4e4de82d31606300c8cb42d38a260b4c58b8a97129e26f42dd8a53106e2c5254bc94f152e144c58a4a9795e626f42dd8a531e6a1d4c5b28a9685a726f454f82d31f592a7e52982b5153e413c34e9104953f2a7c109894e953f294c15a8da085a70b4c4de4a998b72179a547c5bb0ef911061c483ef08820ca2543c0d120752a0e22d8d369467108c666426b8b6e09aa4d5c96f1132063c4d5441f883e0cba507c54b06b92316897816290eb46ac6aa44d19c923a4410c8cb083b7076c21d8a87087e2314519818f0a2a2a3c2688a0f0fb62a7c15a8a328503171c1408c1d1e7d1a9e0858aa304e71a9c38582730b4621d23f2c5b70b7626022eec5dd1f561f924f8caa1146a0ad450847e58b822a62112c22519b1155e541818f14610efe6068c11089a2e9a0d7c1af03a5017e02f89f703d6257448390ef13d22734132836b00be27dc2ab89f10a2627bc25689f90b8a2d5c5e591bb119a1c9c1fd83031709017e23e805f139d07762d081dd077d07ee2dd853d0a3e3cd43bb87890d3a17cc226895880bf07ec4fc89cd0fca017c234840d212643541a9851f13e9017e5a4895d04ca307c2f981ff0f121ae44ac813d00be2d023f2c9cd12ba16ec4fc89d90fca11a423c91b513d11f964ae85bb0eee1a743f28958968327d44ae85bb120e27343ae8201232e1d1c5ab8b408eb736b43ad4b57839625725a9c1cb20d52b3e79a87610ea61bf45674b498a7214f42a089f5178227c231ec5bb0c791a660e58698968327bc289850913ee2d9c4f84b2b911208044554b0b86fe3bec0f74781815e02b416540cd819a2fb21cec39d06f21e023edc515027d00c68f887da803b00740184af19836403254ec0af20cd251611c8f2e9233016c0308c0a82eb05d468f457b876e15ea441c91911062512532cd77111100be017801d03a5297e72f83ab1cc91da62db8768945f16ec63945698ad23442474c8e911e926164c28846852b176c14a499584ca08f225ec5d509a612f24c3c26d18e9253625b8c2e8ebf125c883875e91af134c48f468f83a634e45784529863a0c9422944bd864e107c18f868e86cb1504585426b8b7216ec4ca41e38b6e29920a3c17f028d06fe13581e31e12458c0df4301897a0d0c1b4830086370d9469f814b0a510c0618d830084eb12b413a48d1941a297a467c8d115f6261c54e476996663c3c3b4819903962532461c05103a5099e13582668deb14e484d46058dea06622d4c5e30baa18121f2c2c907c90a8e2d485ad054515b618d83690721123e8b585590f0645ec24745679f7a17ba167c5670ada10ac16747b986ce0edc1c847b18f720532182c3050f6100166b08d4900090a8e1518d0e8c3712b430d44819ac234e211fc5e30baa15ac2fe91f709021caa0eec1ff184902fe05f823f03b9230625681cb145d20d646788d70612230a102c8350409130e26188c0820b210c0824179846605e2594c7430a41) (ReplayFast.packedGroup 6 0x18ac31686550db20c54009874f1af901be28983ee80b735f427c8dff17ba04b40ae8d06804b2f74037862d0c720112006c00d014a3222006c05b1cca00346ff80991cc612541d08111018e00941ed87010c72022c01c8bdc804b0264731837f1cba009404c8e6301620ddc1bd91f91cc1003600680b1015a02bc1f480e31912395404682151ca606ec105408d815218ec05680af01620fa46448bdd0072009404c8e63018e4224323808d1cba39841bb91f8815302a468380ad015e02c41f48c8917ba0444317879f025a35f2054c05b1cca053c6e28173001a02a40d880ad015e02c41f48c8900ee2f7401c80e31caa0264731805b1cca0e840888a050446082c72940a9815a02bc05883e9191201dc5ee803901c6395404c8e6300b639941d08111018e38c42f78a05043218b411482230c72399c7298647011a03947304025889204440528c8901ba37fc5ee80251afa03c40a280a91b8903c627586688153038c72a8bdd022202a40a78451025a341a012c05b004a399206ec0991cc6016c73283a1018e061c24a816d08e21c9433a84fb0329029604c8e6300b6399406e8dff092a031c6be84fb06be19c431780a4815300342d585b1015e085405440cd8856397a02dc05b1cba02647318bdd085609f472f405b8132398c02d83a3073e03c473340a99aa6394a052cbdd02223f3a02dc00d0132398c05680a50856397c6be80a917ba016c2df8dff1e2a128c8148dc52236066c2438c62815304a40068bdd025a341c07e8a32814b396c05480b1015e03346ff844f1caa089c0528c8917ba00e403b8111018e05d46be40cd97ba026402d8e62814b026473180dd17ba37fc02dc42b00b6397a007c3db1df21ef2006c0a519120264731800f1cbe003408880b1015a02bc0548bdd019a37fc251844f02de04dc0bc8e5d020a1364730813f092211243f541798132398c1cf84690222031c17285ef007218b431a86d90e0e0c5c5d783da826f395471881371f7a15ca082c2f10946015426c88730aaa04fc20f832d00ce3164082416f814a2f74644811109d60ddc00680a519120264731837b1cc20dfc72e82f1150637145c38457015202c4057800f1cbe03346ff844f1caa0e7c030842d0b6635f4293816f0b1a399a066cbdd0132016c73140a58132398c0078e5f17ba0374050cdff00b70d846be400f88560036058800d001e0be472f400f815a02bc05880991cc6399424a8dff07d232245ee803901c63954088800f1cc2016c1e880cd1cce08a469d8e6306fe397472a8219042a38c47298055035d016e0078e61015a02bc05880991cc612546ff83e9191201dc5ee805b01c639541d081110142086410a8e311ca61b148568e670a3608a42c086dd0aea11bc81c8704814302b405780b10132398c24a8dff07d232245ee81110ace0fe2007c0991cc612546ff80e31caa02b405780b107d232245ee83a102220ba400786470a0218ea007c0991cc60dec08880af043208547188e53215a146c1ae84eb0de1003673280a11cbe003c64480a51bfe00340bc8e60801b2f7401c800d0132398c1d081110c0e03360718e5517ba026473183a102220394729806109d6009406640a5814a2f72072c37706fe30f41788e5c814b05b404c8e630742044406380b1014a1c0c39083db06ee0dec1bf8e611cba09fc8fc40a5830e04443178a96801b018404c8e63074204440638e6701ca39540718dff001a3984174837b07b630ec381870103ae1bbc507400d9cce039472a80e31bfe018408880991cc6003414284b30e061bfc0eb871d0a9e0292142c0e51caa038c6ff816d0132398c1d08111018e02c42a28547161639740eb87030e420f6c2398377041b11248fc41d782223e4419e400d9bfe01dc04c8e63022200343158a9e81cb01dc03080991cc60e8408880c7045221dc37f872d004b05dc6be400f8142397c732800f1cc22f7404c8e631cca044407280251cb903961d0803f17fd009673082e901ba37fc0b680df1caa018404c8e630742044406380e51ca600945f640e5809e398404c8e6301ca06bc09bcbdd041a38c2072c2e90132398c1d08111246d003e06e8dff02da037c72a80610132398c1d08111018e003c31586350c5e199c3838bed050a0f6c43b8e5305c60ddc61e8e66801f03746ff816d01be395403080991cc60e8408880c7026e0f6c1f0887706ee15fc73380e51ca6088c5f6800f1f220a12072cc3d03ae13b48f8400f81be395403080c70162003c17286451cba3e6c02780e4850b044404c8e6307420ce209bc0dd1bfe018404c8e630742044438186ff1f2204dc142800c826f037c72a82290446399c729852b061e2f7404c839d1cc5028604c8e631cca0e8409b82d51cc20bdc0508c8901be2f7472a822904460dbc7338e530e0630f4317839d871a0e72050ce65026e2f7416a8e610132398c1d084f31caa038c05044f382220dbc38184eb8c5e17ba050c2d51cc2028404c8e630742044406384eb0c5618d438e87070dbd13ae0888a9685ab026473183a102220b54381862f09d6395406f80e3153e3222275c22917ba399c04c8e6302020e760378e5c85ab044404c8e63018e0f6c1bd83791912397406f8e5504520b5209bc0991cc639941d08111026e322406f80dd17ba3954275887706de399c7308101073a3972275cbdd1bfe))) (q (q (ReplayFast.packedGroup 6 0x129c1f78c351cca05dc0128f6c801f003c01fc377000a3984006837b06f232248b48e5c804b163c2c5806e8027001c6838d7d0abe3c543188c2317b9003e62b8e62800b001464480131bfe009405280a8800b004c6ff80051cca05b4036838b1cc6003c002c0050199003e0098dff01b2016c01f8e64800b001c68380131bfe02646e2816701de01e4007808d00da0e2c7318377000a3974042805b001a2cec0508221018a061472d8233045e399c056c52b1dc102861a3839f05ca018406c80490e5a3e4c306864f0dae3e44087831703de071c6c04099801e0234036838b1cc6001472e8347073e004c6ff80d9010a016c0068183018a08846be8169032d003e036838b1cc6001472e8347073e004c6ff80d906ee399424a800e811b01b41c58e63002637fc06c805b07760232036c06d1cc6004c6ff80051cba001c68380990856397c6be839f068e417478b855e8133004c6ff806d1cc6036402d808d9cca05b401fc495032a00fc336406d802602a46ff40138026322403683b10716156a036ce63000a397402d803f0c5633c45ee403f800a397433386550f7a397c215802b1cc9004e5ee80c9000e341c0028e5d0092016c01284a70026472c050803e802700940038d07000a3974024875508560ddc732806d011500160028013191102065ee80811c62016c006857f0b1e0f9c2c58e551cce08a46af86330d4618748b48c888103136445e8377071e322406480071a0e00ec02d91128083032488940259cc6033c0038d070082016c5ee80251cc244a489840258026398c0128e5c80db18ec7c1802b800e341c02d808c800b0e3402782f100b6443c87980050872144c6c180988027001c683805b002600ac2158e651afa05dc16f8f150c621e7c5ee40138026398c1d883890152156c6ff401397ba033c0408e5f073e001c683804105e2016c036862b0c6a199c3838339002635f402d85bf1e2a0e7c04280071a0e00341b090291afe09646ff8dc51cb639940d48a83062608e41bb8e6707ba3952040c3c5140500ae2158e6500560ee487f800d015a3bdc22480811cc608ac1f88505117902060038d0700b60e846be875107ae12541e680811bfe054464440ad87720ddc1c4838d1cc6322406783a11afa020603b80071a0e016c00680ed02ee3db416f82210cae020431c86291bfd00ae5ee842b000e341c01d805b1b8a02b41bb8389071a398c64480cf1afa00ac04540ada1fe003477b8cc7026641141948e630a0e46ac28288ce814b029431d8f83000e341c2af8d7c81532f7406880a90c6219cc1d8800d07e2016c24984a1032a05b473240a9800e308c68340a5800e341c1bb838b0c523222046cd1b1af9001e00381611911001e063815d1bfe2f74003849300b61b6c338862f1f061e7c046800700b612847328d7d01ea0962046c4a90856280a037ce670452395201fc79f019241da015d09d2051001e02d80071cba2f7401f8dff0056398c678862b0caa35f4814814f1b8900ae015808d007e37fc09a80071cba00345ee806f1cbe0294315866720ba297c0bf81a0814b016c052406f8766296c1fb402b811a00fc6ff81350056001c72e83c7239601bc731850b0f42420a01fcbdd000e397402d803f1cc605842608c88807f2f740688161000e39745ee803f0056016c0068c890142022c31d862f0f3e472c037850b208a43fc1cb40a1801a0ddc1be8b9f153a137c730402b800e3974046805b1e0237fc5ee8d7d01a200fc050802b00da18ac32a82030fd900ae015808d1e0237fc6be8bdd01a2001c72e805b078e472c731842b0b16163c7328e671caa0ebc1148ced018d0286289802b800e39740468bdd007e3c046ff80d11afa041c02d806f00da18ac31686550db21fb43a7801301f200ac264923f06320ddc20c83ef0e22398c3b785e1119d01be0038e5d001a0f1c8e58ef11cc500ae13c813f0c4a2a844c48cfd04c61abc8cf40078056397c0468bdd000e0ca405081351bfe35f41b0806f1cc5028604680070652016c223851107de026645d8e62800f02b40158e5f011a2f740038e63015235f404c8f011bfd02665ee805b071e32241c48e6101320e9417480c90da20ddc59d80a1067e41a40b4862b066e195436a874f024a0d7407b80f90b9212c42a590a2815310fc66640a197ba032401c805b0d8d001e0158e5f0142016c0158e5f01aa0d2c1cf80070dca02a2003c3770056397c046805b1a2e0ce4730800721e601b483b8c88818f055c6e240ad9afa03ec6e2805b2052195c31c808d1e360ddc00e802b1cbe00d47808dff17ba03441b08e63071e421c64440358b9a134c07f402b811a014c177832b1fd200d4015802916de14148ff4035806a02340298fe909a610bc07f4035811a014c7f482ef006a127408c80ad1b8a016c09a8bdd1afa37fc42080c7036236fa063c63101a2016c7e68e30815b02340298fe905de0cac0aa85091b2102360468e63086e10e42118e5d020e016c5ee834d111a1dec463408d80b600340468423015a41141f783f1186a399486091cb08721e0c45f40ad811a00341d883f0811b0ddc209842302ba0232054c635014b1e7c0ad8c88811b39745ee805b001a37fc068808d23960ecc1fb858b0b1e399c72a8229085639941d781571b8a33b46be409985d20e9491b879e811b034401f805b00da) (ReplayFast.packedGroup 6 0x1e403d87730022002c6e8402380f201ec6e985390ee6000403c807b02be36ec01184951ba2162c3cc402380f201dc03d882310da02043e9861921d6171435d87e90d2e142c85a8864801712540af8dba800301d403c807b0b96080c5b580010016187c4238ceb0d8602746e980910f022bf40118dbb22b21dcc03c807b0ab21e643ea8dd11b96125441187d3049e2192048c2c9012102762958a76812301d4062827900f201ec3b98dcd07d2037c144874c8017024479780010406002c3b98b6b0b9601d431f8d5d013602743ba8d8f1e0d02762b580a9011e0db204dc07b00f2025614d8dcc81230004101800b0ee62dac2e58075030a02442438b6d0eda3c1c047872b1b1d024610180010bf6002c3b98b6b00ea121c2988a29098a02440f981611365002e5b585cb00f201dc1a88a770a5a14ac79781851a9e107422b808f18ca31c4218879707be31aa000c2030b96000453b852b108e3cbc0d58d4e8003080c0ac8b6b0bd202540058001013e026c04e807900ee01ec596822108b6060c0d5813922361ec43df8c5b01f6146c293800302a63cbc64e8c77055e157c09586570cba3e0c32887230ce2043c2a98193228242c43e2422180ee01ec30f8ceb03020b2c10ac29b1925080e101815900fa01e42f28de48407172c03e807700f6325c4258a770406187c79781ab06b63132101c07700fa01ec64b884b22220a6c65541f7904e21ec15a880c83df16e481f41dd80f201f403d882710f6203442b8b6921d5075e6488cbf09c232ea0d7c7870f5605320d4d0b517c62cc20d1c7f31026068603c807b2161056e1e2825b22d502de13b91971156042c50a40b582b602ea041c083010a02d405b857881a7034c4c4419b8f6a3c320cbc30318a105fe0108795026905f68cb802082f314a426b859882eb34846454173815e3f020b7cb230c1105a6205853e82b73c9c040415783f207320aac48314e233920a7c463018a17fc11c8590828f08ec4a2414582161ffa09bc70915dd04d609a88a9020a10dc081895f114d04d628a81048267339c86b41258a2e261208cc78315a504168d588aa818f031c3294103820604140ed4103820622b443f824f00421f6c45288c910fe22b437981cb01a504462358b88820b145c081d1ab118d033679a87890d961df435982bb15960b6c12980cc8203214c5a940fd880a0c0207cc17d028d02fe05a80be81df030407740f78532099a07ad1ab138d03c63d7837281df030c1da40e59a2207fc76440e3856a0772069c0d30191037651a824f1255034e28a85bb01a614243bc85dc81a7144c0ed85bb146a27c431040c9946203245048869056a26043f28f390cde155c41e8a90819b098c3cd842110be3c741d7816d1edd0326064843b1521032686d8868818f12b42a087890f161e34398873d0c46490c2fc83470b0502ee4bf91ab135e10dc006895f0a2a26a2039cec900e62d3a054cd8f050d02962cd8d67191902862538af08133237443788e2810302048d58a1c8103145450c896301022874435890e8103143c50d8a07143210dc5c5800c80df2c7415a8a56806301bc490857108f619048c98323006216c422f81f707c61f445f84031810201bc2e89193064611ec84580310b520e2c00a4031a11601bc191847b0c8217440184097920e29e448e408d92a214ec4a94081881a055c69e40719112240c085893680df11ec33e405f8176271a01fc05f120d00860378897007e0082037d1ab0a2a2272010c071086e0082012c73b0b0500864468081112e46ac44e889f112201bc44783110042226c1e7855d0049020628a8071935a227a037c06f112201c444b888d010210ec44a40818042226c44f8765177614e429e846908d60664629889280e31454037c891113e208444e403fa3562274446803f0b9610ec44a897b086e2242036c4b909b501864888955056a247202fcb5713dd016e331917c8093017c4f1403f8a2e226a015c7fd0b220f948fb40218a2e0082012c50f113100868d5889c802700cc01081d2801f33ec609400d9262004c4c9800d001d004e55e899310d62ae486c85c10a122aea007c5151571003620a81cb1261001e6b98bcf025e37d2002cbdd001e004c6ff80051cc201f40038d0700b6003401f8e5d009239941d3802b069a398c1d984a71afa0fdc0768177004a163c7b680d31ca900ae0248e65000e341c5ee803b00b601c401540498856003a01fc0071a0e2f7401d800f00b600fc73180d50856399417a802a807f003c00683b3007e411404083f2807f0ddc6be800f18ae32240028e610202399c1d48bdd007e01b4732403f97ba03240038d070076016c0bb84e8801f35f472f80051cc2001c683805b17ba00ec007803f1a2d003e02480071a0e2f7401d800f1afa03b40028e611cbe0ba41d28061002637fc03e805b1406040c733806d1cca05dc12c90470cae197c0d186ef0dca0d7419f851b2392152c7b680d316c23952036c0131bfe016c006806f1d960e3c0128c89019233b40a98dc48093001c6838bdd1afa00147308e5f074a016c0248e5c801f001c6838d7d000a398472f83a500b6003c72e8bdd0093472c024905d007f1b843728f150c6a025c16f400f9afa00fc73183771cbe003c644806d17b901be2528c3480db03240038d0701da001473083a5002637fc03e805b001a)) (q (ReplayFast.packedGroup 6 0x20408580e883270c7c03640cd819a003451f85d31332198c0c98acd142a3cd4132919722ca1d4c0e58ac10a2629d456883d505ad064e0c986631e6a1d4c2e982af03be2b44066800d147e2d9453a4193947e198c38989990a1a144c16988c1158103367e9853920f60abc51f80cd0ab21b3c56840cd947e266433180cd1582144c38940cd959a12bc50a86f71329000600080cc8313000481d40178002005a0c1c00103110606000860a82fb0004322417b8002192a0acc0010c1d054e0008f54829300047ab41439d5a13647234139955a24bc1008a12821f0b6451a40e592f2263a033c3d1172a1d7403385390d2e070407241058396211207dc1810306187a053c5e90a2e029a05ec0a7016f145456e40a7814e10dc05b8ab2814f029c21b80b70876003405e843f11a902f6428809a816f257c04d40ad8a1e267a053c437013628e44b58917061a072c92787370e721c44356896b147209c42d18416813f0994546409d814e3b2204dc0910fb60a92048c091150102561ea8142812346ac57380910a2a2b82048c0950122269a04ac09511ca10dc28a8ae1134e2adc18692350a1e1c3c0558ae28133042c1394095a3562b9a048c091012a2b9a048c091088a2ada04ac86b128502464d38a81061a3c3c0e5894280fb32bc16082171c7501ee17b82ff0a0501e6611862b0caa157c6cf4077962200c4575407584ca16ec3be8f2b0fce019e1e881cd06063e8454a9188806722dc03388f5006623cc2898889004220cc4774067806623cc010806711122994127821b0209019e444803311e600842dd850913ae0b4a019c1050042019c25b803311a600842dd817d038207341818103159e01d2019c1350042019c09a8033004201dc8cb81c1039a0c0c04c4077896e00845c690de80eb144c47a4033820a01d4477803311ee008403b807911e62cac1e990b080f3222401085bb129a07ac29c875711e901de01988f7006201d447780211112459c3a9851311ea23a47674075804201d42038be5111101d626480210b76179c3568a65016d00ce0828021006623d4289806794ca465a019c8890042093c7db86f30d92299476a8c1700471424169401f8002105c20083ff0c1900461b387b90a5d00068d581a308760002005c10b00190006000800b053601e403e8077195605646f240018016000403c807d00ee0b34008801f102e1fe415d8022803f00040058011059a01e403e8077003e200c15880239bd2056465a401f8002002c00882cd00fa0ad45a2807900f6440a008c07900fa201441588230ff60afc7d486bd0d7e1c6c3c890d11e7e204440f400b80f2002c234801f0022008c40287fb1f523ed44124023801611a400f801100020b340338079006602043fc82bb0d1a377c0c7829f0f51004600f807900ea00443e287c30046340203ac80503421f82008c001013e007c00883510002002c033846900f201d436585170066203412782d916f60abc3d4829d0522375c0dd8c8e80eb01e403b807b0d261ae485a90eb0a2e203200fc00110561f7c40b807700f6145c43d90b50d221a7419a87f680230004005806700f201ec008882b102e026c16688030562373a008c0010016019c03c807b00220254402807900f60b343fd82bf1b9d0046000800b00ce01e403d801101360b343fc82bb1b9d0046234807900f630c415a85c50b8e373c0c282d10486370c41c8d56801701dc03d800b0022007c0ac8c9a806701ec03c8c310b8a01d2011c7d30f8e063c21f87a2803f01d400581590016004400f84dd000201dc03d8023192a0b340c080bd21fe4392011c091004600ca048c2bb057e2012019c7fb056a1fe2011c07700f6085200fc00100ee01ec0ac80230066325410a801e806701dc03d82150599008e40b882b00ee01ec64e8767192a0ac410a88028023002c00881af08ba17342ec401f8bd620ac40b82b1100500460058159000202b401180330a2e004400587a700ee32e465f8cbd03ee0f541e88581194a323c11a8a2d003e143c05e879d063620ba019c0230a5a02b41a8800b00ee0ec406280330a161fa487f81d6806730e41f7803307ed008e00580230a2e30e405e852d015a0244617911b0eb1024605e83f50b9a354a011c5170122008c296800b013a323c51681bb017a1d6204ec00100221e9c03b809d092a03ec05e810f0b02054c63c410f80ee07dc2e6843f18fa19ec6a940fb80ee05240bd81dd0b0231e204ec077194632dc2f581f71056093c3ef409182b2002a011c00b02b202b40114033815e30bc3ce402380ee1794658400b801602b40058023041e0844061803322b1008e005800100f201dc296802318de2cdc6f78091018a37b428b87d51bba160404e40238046031403c80770bca31a2062c3b1071603841f84023804601e42f28de6812300040484023801614b40008023013f0044288885d0b6e0242011c0230a2e027685f81dc804712541e8809d004620ac40e846b185e207a04ec7cb0fbe30bc23587ce804701dc03d81a8802301e403b807b013d002e03c807b0ee6374c0118011013a002c6e8409f904621b404087d310ca43ac85990b4801701ec03c8b350002002c048409d87160ec46158a2880171dcc03c807b0015024603c807b104621b48818080802301ec03c8dd50002004443688610a9201d628787e88023) (ReplayFast.packedGroup 6 0x26c07a41bf86820d8c207406d863a01b20dcc435064243fc1a08b631e49010e2438072804b0094021414f837e07ca07ec529029d03ce07e80f281230f448658090835f11d403941a99b2601ca0cfc353031b117c039415b849a34220a7c0f70b3104064af8018813f0c2400c4077949e26d403b8677143e16ec0a74077943e027c2f4843500ed027e04f803315d6293c0c787b51e722e4415788ca813f10f40c68101013e10e40398aeb10e22b042e983fd03be2e940c28469033e41cc1a983bb02b61c5a0cfc5d303be353c77f80f70545027e50f89b50f6a2c242e9894b0202027c28681af05a5063652789b50f6a06342438a1f029e0abc405418d9622287c52789b50f6a0ad40a7c2651dd6465c882869d054e084c4a540779622124c03b85d30b6a46944da8a4f10e2252c8a08a2f161a2c246db814f14d905f6659919682933cd42f391970d961afc1c2410192962c340808a1e820706e40394101949e26d43da824f228235b415789ef23ee14e45e340d39d5e3aac2268de0818f072c080409185da07842c483af0452024205ec03100e5023651280811402244412781cb099e2dea02fc10f00be023429d8bc3161100461908d59123e0044004856d06d201642618c3903ba15f205bcfb704263092056c5d3080a0b3a048c2ed1b52034c0b6814880e701cc28a80190122290403980ad035227f448b818d12d502b621b8072814f1a6c00c4095863e0c9c2294091812a024405e899c8123025403980ad012a01cc28b89a3014e02440818095056a258204dc53d0331025604d8bc30129026e05e893b0136067c49e817d127e006406382b51219026e0398091014e025605e893b0b760254048809b016e093c05e8ad7033e2b6c2e285410bce2e542f686d317ad067e2878072817b145403940b782fa02dc039409b887601ca04ac073087601cc28a817d0bd202f4127809b15ae025421f88e082fb145c03940dd8c7205f2039d1ab134a01cc55380dd15be25040e5885b0b4223340c9c30b003103762898ae500e62a9c0c189410a262b94521824f01ba024450b875b1d9d03764a0851315ca290c1278073154e17a404d83cf0dd243da039c19301ba2b7c4a0819f142e290c12782b500e607520d5c4ab0b49067e0cf819383262b920cfc941033e2b7c5e189a4833f06ac56c8a17033e269404d88590642247c4a084db148607045b284591f5906ae21a819f934a067c019839b1569067e21e809b15b2064c57283d50122174c3748941148645045ca83750f09064e4d289410a1a144c16988c115bd063618685de83070f3c00c417b982a0062095c30d0031040e063801881e736343b884b7080a1f8c2b1409981321c9a06ec9a51786250206dc19f0031034e06d818d093d03265138a250a7a288a012c0250a9214ec587404395fe2064580402586ca2c1a00cc1d10086009400c80dd14de0e6c21f8102804b010c00c850f1305006606980c90326080c00c88c112590066064820f0f92080c0e785b700863cd43ae87530f12006428b81db004a15042c2865307da094c0d582bd1ec605ea00cc5b70bce1ab479a87890d62171425680190f36467c15d8c831e722b2c079854f0a9a04ac0c1420f81922304101c1cf0326262c47c8bcb0ea6010c28b8b5103b5074621b8042839f244c06980c91182259a0c9c7db0085009625685410b8a064c2fa84e5074200920c9c39f07563c8209fc24f16b10376287804281a71454021d1ab00862622000c5bb17ea0002021c043060e0322021c92b0406076c2ce81c101a628d40218a9b00462842069ca1101a62a8409f850905a6064c54d919703820372004d0df064207440e780090f99064e49585bb0406076c100894e81bb034c55080dd0c2e175409f883f096e073486f852914ea16cc1fd819281bb080c0ed892b1b3a28d2069c203146a076c2f4892b01ba1bcc0e580d2804716ec3ae874704aa008a101c92b1312144c06481cb0b3907de101813f001a46ac56081f70a2e2afa101d1ab08762b020fbc26b03d7174c34341dd8ad614ac53e41d787c6149425483bd02be0e520ddc3e7232a00c453590bd07d2218c542414f8ab20f9c7d7815504ba053a0d7c4ad09622c220c9d1970efe1c32024c04913e9043e58680f5144a2fe413a407d943e072c4b2404d995e01f46248c9e80070134461800281e318041e185fe80870734127857f0086064c3ab8f3521ee14e436590d70a120b4c2a082f11542043c46782af006203c20c9c5bb1311010e0e68303008606bc0c985970b7626441e78ecf0ea61ae437c8ba906a641540ff8c2512c9064e02181af0eae01ce2a080228087093c25b819306ee437c33187571e6a1d7487b87770a721b2c3a9869707aa0e8c38a90d71a2230bc039835303fe087402180cd1fa6219c56c9141166211541198d188327093c0c986630eae43dc29c8fd31551064e0e6824f032606ec3ab90f70a722aa486b803122820abc07841bb839a0c0c25b85bb13220f3c76787530df22ea41a985d3080a31320d7c24f035e2ac460a85bb139506be0e68303096e437c56a85b90eae14e461784e28057163c2c5802a8347068c0d4c1a90a1e28f20d4c1a30352145451d41a992d227ec13281a8835717142a084ad0e6a1cfc885822509cd06a63308914834746ac51f41a18b762c4a074c00d0176)))) (q (q (q (ReplayFast.packedGroup 6 0x44623586ed022217c41a986f486231854002800f09c2484c6cd4067841e080c033825a860f0ff40424067850e019c16a40cd862e43da042c0cd04fd01fe03f80850bee0c1a182c23903460774000828481670a8c0398305062202ca19bc3bd066d0d7e1af8eba86db09f458f80f486d7094c12c830d22810da609e81a88437142401f409b8136073c0e5821a86cf3ac41a08eb8840b081441a436596ee0d04696436381ea060c165436187760cda10dc0f10136073c10d80c886bf3af42268de686bb11a40c6435b8596144c0c98076827f026c09f434f8a722f44301406395fa018a00cc34f00310d1e1a38018869b0f2400c434b879600621a4c3d900310d061a48018867f0d2c00c433d869a0062034c06900310ce61ea8018866f11241b8414d88920532039c46100e50cd62328072865b119c039432b86d601ca191c48b00e50c7e22d8072862312140394305891201ca17ec47900e50a8e2068072853b00ac2c941f783ee2b0a148c40917d108162648204843b11a423581ae83d7087414881ea853711f4039429181ea1ed43318321096e437c5ae82bd03f22a220f5c0f5017607ac00c421d843a03d4078853b05a602ec07a82bd049e00641ea829121ed087618d80f101ea02ec00c83d52312160c2ca8b290ea5065e2ea831b01e203d4165843501760f440cb8073080e17641f78b3f172a0af20cbc0f51dba1d0c3a981970b0d04fe07882a7027e03c418d850904390a4628487b48337142403b4197849e0af209fc51b0136084407a82d30b8a04fc15e41198056018205cc02b04d6256413940ab97ca01da018c1cb0f5a14e46b881ff1d92027439986948057145c28682d30a2601dc015812b18a100ae28682d30a2601dc0558197052200c4180802b1e760462055c2910062144c03b850d05a602e443a81cb005608ac13f819b020e058479383990d560c0c055419b8a2601dc28682d31746144c0cd40b98a1a02e416942918a260a0e03b850d05a60a0c144c2cb11820b3a141c51300ee143411bc0db05a508ce0b7825a843b2edc03b42098bca384a052c0f100ee099c10e80a50601066627f83448283351c1974139836e07a205fc4ff23f900c628b813901e225c409c80f1028204e4078848f027203c42d38353054601cc0cc851300ee45ec28682d300620f141f58eed0ba6082427a8ba5017e11a42d784c5046610943db8113060908ce46082751b6209fa0ccc03101760664039813901e2144c03b82a7054a09a428682d30b9212b43da82bd1796179c77187270d7e265c225848f078a125a0ccc13912e203c2052c1cb1f5a1aac35287470d3a099405241398332144c03b823304ca04e425f820e8273066411985130f6a143416980310afe0a2404b827304ea17241328139232e3cd42f38d6d22e61ac435f8191031e062c1418ecd046e350434f428984ca1ed425882010ba62a2a119c5130f6a06ea0ccc2a7045608cc0cc427184ca098c1124233965e08920ddc2a5054e07846d582bc827307845bf820e806306ec21d85d30a2601dc01882cb059e29ac07884af0f6a08bc09c8265151500c6535843b006201cc0788357087603c428980771fa608cc29c89d0846703c400c84c900623f4c21a80730a7206ec18882fd03bf0b2c0e582ce83773f4c2b285d30f060f9c0aa81ba8173144c05c807683a30f3400c41998a2601da0bec077062a2cca0a5c14b00e503c600c8271053a074414880f103be05f414483d504660ad45de417d886a09c414d85b9046603c414e87770d3a077c15a8eeb02fa066218ec50905a501de8d58076811b46ac046405fa356017a064d1ab0191043e8d5810e809346ac024407da35601f2066d1ab0199008e8d58022827346ac09c4033a35600ca037d1ab00dd00fe8d5803e812f46ac04b4071a35601c2030d1ab00c10b4e8d582d2863746ac6144319a3562fe218bd1ab119d0c568d587b2862746ac37b4311a3562972187d1ab0c990c368d58c80861746ac6304309a356317a183d1ab10990c068d587f485ff46ac3f742f9a3562002178d1ab0fb10bb68d5887885d346ac41442e5a356280216fd1ab14910b6e8d58a5685b346ac55242d5a3562762167d1ab125d0b2e8d58990859346ac51b42c1a3562aba15fd1ab10910af68d58974854f46ac4b242a5a356257214fd1ab13310a768d58a54853746ac5664291a3562c62144d1ab15f10a1e8d589ce850b46ac4ef427fa35624da13ed1ab12a509d68d5894884e746ac48e4271a3562542135d1ab12a9099e8d587dc84bb46ac57d425ba35627a212cd1ab14b1094e8d58b1c849b46ac5584243a356289a11dd1ab13f108e68d58ad4846746ac511422fa356284a115d1ab1221089e8d58a24844b46ac4e64221a356285210ed1ab102908568d5880e842346ac4e5420fa356241a101d1ab13ed07868d5890283bf46ac58d41dda3562b420edc3d300e503c607881d18a26076a078d1ab12a229540cc8a2304ca074442d849b039603c403b41dba356288c0cc895100ee072c7d68f2b151e0662078d1ab144607740ed82af15f206642dd89510a262c641278f350d962dec01982990baa47dc0788ac483bb46ac0cc85bb0a26254441b8b1883b706640e891ab0332465c4a88513039601da0e8d1ab0b762c648a08950839f46ac4a989510a7a255204dd1ab1396) (ReplayFast.packedGroup 6 0xb3c05acbfd0662188c0c18582815b01dc53482d301b60a22055c60900ed0296191818c8137060c1c14081854e16ec015809b0eba188c113822b05ca02045c1822e81370a9c2dd822b0056089c41b82e4812b093c0bd4091821600ca046c33f141634b203fc35f077e0cfc03dceb71bc61134759406980be302419f8ea880bf0d1c19e8c0a80270d9469540098396066a003c439001207e40034009800e002421b80690a1a0b4c03d8033002600ac02f830d059a301c03f8423134101fe66e8ea106823a8a03dc43700be01a40158009000e01dc2408289061a0b340c98ea080d3001c00484050d1e06cc0d88009086e2c8428c401184fa0ce413a4007886e00240088069000e01dc02f843500fe0ce418c80f50676089a034c011000e10dc004807700be0c0c21a87d7020e01a403d84af095a03c405682d280f70db419c82750176041412d4069800e0cf421b805f08720a8418682cd180d004621c805f086e00ac003830d059a143421a82a10066192460d8c07067a0cfc7508ef31d45001e02f8439086e0a840048011011a01a40198077012210d4578807b000d024603b830d059a390428c803f063202440fe80e7049233cc12f8ea7046a35c404d409186a2270c0488e7e80d300cc2bf802b05420c341668e41180e163c2c580691d1207f4753850d06a20b4c73f821322660254344408d802210d41f7843700120a0a008c439011a0042048c0f10ac20c22046c43700be0a84723843500be10dc15080a5001201dc019807b80f609d413980970b8501ee01581cb03d5004621a8011020e01ea03fc0bb046609d203dc009048a10dc02f8405084a3584137830300ee2ccc0e8862701e10046004843700ee16dc02f801103be01ec59981d10232137415281e1054e09a45e585e70ec2475c3c28f0f0dce1afc37e821700320e0461082ac80f70b54165816f059d0046004843700ee064c0eb4009886e002421a8ebf0a260c5c1f7805f087200cc15081648013144c03f84350642356421b807b00a2017c3c981f9011a0b4c004801103da06e46c78b99004e0c3c1b3800e80ff10dc0558435062e0fbc089807b00be02d403f84d50f9a02446c78dbe816b07e403d40ab89b201ea052c2cd061a3a9203dc74b121610dc21c80330a26017c078843505420fbc289890b062e041c5a1807b0375023602f84050bae12d407f8f0904dd017e02f85150119025640d826a811b023408b805f011a0c9c3eb408d80be10e404684351832101421280950bb6235c2d9408d822610e402f8513011a356408a83210f2610d405287cd0a1207b40fc81bf037202ac0b08cc481570b4c0198af107ee02bc2bb83108123024475640a580be10d40798010811b017c28985db080a02346c684b7124e158c49481c1189a10d40ab82f707de0c5c0a18091981e0d0475a408d80be144c0838435087200cc2ed840503ae0fbc18b807b057a02ec18d80f5031e176459f8bd880f716ec3ca85e70456020417282270da62f3202fc437086a01dc04881070226045c055807b01e212bc21c803300be02343da80bb054e0af40d58210811b2c7c13a827304562ed4135407b94c6158c66f826706020c0c5e9405f8156024408b81130872176c202802b00be298c5b7856280bf00ac01987b500ee041c07884af014a01ec169805f021e02d4290808d063502d63a287431e561d4c10c80b480f7079c7a48117024212ec148872f00f5086619c8582811b1e5404640ab80ee0244083843503ae064c20281df02320784055837282332f4c08c41df84ea2f4c05d41d785961e5411741d1870a0b4a08cc7950455024608c8437080a10941818435012201dc05d85df0101024621b8091005601dc08c8405084a0c0c21c803301561edc4218be5060601dc2ed830104220a9c22982bd031e31fc36585b30e6239aa0a5c14b130d06ae0c789c0815700ac3da80ab04220b2c0e8875d0f0a1bec234846b033e0e0208cc437012210d413a843900661ed42f386d302323cf41394091847e10d403b85db080a10e421280330606075c0f0826705e209d4115833b17961c9c3a9809103be1edc4218453035616ca0ebc405084a0c0c21a823f048202ec19c80770b6e0a9c0eb82cb23ae2d5410c8f0e84831014055423f80ee10141bd827c841b30dc03b41bd817a08fc25b81cd015e02c410681bd0a6a090425e8b74846f075c165823703ae0b2c07a81e117961d4c2db87770e82093c155858901750aae05e8a69232203c20ebc1d705550c2e2e882d2855716dc07a824783c2084436682bc83af0af40f081eb08fe16dc07a834f0ead05560f081eb01ea0c0418584690556198c2e985fd0c0214e412381d7057a30140aa430b863a07840f580f50556198c18580f10636253a185c0bd060e198c0f0830b06a6435c29c875705790c2e77280bc8557078421a81ea835b078410887770d3a0ddc1ad8513071601dc1cb82a701e20c2c5ed81ad05560d4c1b443978a260a9c03b875d0e6a1ddc34e8ed5057a038c2654395a19201da1c6c44300ed0e2e15e82b5054d0e2614f809f0e190e16628807686ff027c437437d84263baa1b9c40506e50de61bc807686f72f9407a40c78216031a1bccbcb0ea62f0c07a82bd06c63b3a1bac54105a50dce2db8be501ea0af41b18b7086e301dc28482d3030619fa1b7c61b05a5)) (q (ReplayFast.packedGroup 6 0x1d7434b863d1db6087c086822d0196022c16286c10c6d004600f8011016a055403b4011a32e021401f86630382008c02387770e8200441748273039601dc28482d304aa03c4024c4b7039a0c9407e40118cc6011c01f801122820abc49291f68023011c3318f350d96056c3ca810d003e008c2e98011020201da008c7770d3a3cd43a984c90a120b4c21e827500220b5c051868b209d011e00f8227003e03d48cb801f008e03d4129802303ba00542dc803f03820c6403b8299087a09743b087950e22041c02483c50516061c09d404980da0bb4321845300920c0c0fa814b01ee201a024c50900da0a6466e80a6808f007c07a801f05b617a40ee822700de089c13281ef184a465c13e85b906f900fe03a801f007e0c1401f830d003e021c03a80810092011c1014049803e01d41388087007e0c3404085bb012208ec107824f22ca03c43be8f350eee1d744c682dd1e561e2438a869d0d2e305c65482d302ce018c1bb80490436044408d827680c7021c00f807504e200fc1868081012208ec2dd820f22ca1ddc34e8ca9027a30940ff8f350f12305c169875d0df603c416a80890b7a019c1bc90550ad2018a033c2d5054601cc19a82fd06a6096c03380710e91024618680810b7600041b5826a810316ec16d828704b2171c04083751e9d02262dd8a991e9e1afc29c904f03fe34444048076807f021c03a801f007e080c16d804784fa16ec0a4403f810e01d401f81a3050a0ac413f824f0d6e2d340ff831300ee344429c81d4807f00fc1398075007e0a1c2dd85e70d5a02ac01f808700ea011c0788015011207040e6830310de0a6a044c075232e021a023c5bb0eee1d04139825505a620cc0cd403f80ea16ec043875d0d2e1ddc3a0827101120ff4023803f238a0b4c284807702562cca01fc20f04023b2412a831d007d011e1fe80750b761d7434b87770d3a3cd43a9801506ee03c402382f9012207fc858904f02e20acc049820f049e07241758ecf0eae033c04583a301b9024e764820e8123465c2dd820f007e2494688404781e216ec2f386ad0eee1a7479a86cb0562217c766919f02b6450402381ff0d1635bc1b7408980ea16ec04385e70d5a1ddc34e801501120124158904110be3b348cf8eeb1e72345433582068113021c03a809105a6066c03a80870b761a6404440918b761ddc3a082550113083c04b81db2081021e03a801f05ca089c0438225011216ec115809101e23cd442f875300fa14245c782d2812308ac04880318062066a048c22b004604a411282150b760b4c79a8da10eae43dc36582b70572150c19c834903120b82044c24f0455021e17282250002090a03ac075054d02062e387771e9e1a7429c853d1ab626e40784075857a0a9400f80f50cc60ac48a081e0803f01d40448081010e00ac0f082110cc63cd436582a701760ad43b08711053e0bfc4e08fb701ae062c125851300ee0e3487c81e308da011c0e2801e810f022404380750cc61ddc34e91670d9609940159197012208e405b827e8123198c8cb851300ee071c3ca8109008e1ddc34e8265005621bc38684bf07fe09ac17880b902b227043348d148103020413f8081053e144c03b80751389020604480750cc600ac0488211054e0ad404982cb07ce00ac10882a7056a144c3ae838d0e6a11a41ca8681010200ca049c02b0422144c0d6846907190246354851300ee00ac04380911f5a072c13540918112021c331851300ee124c2bf8f271f5a042c0e585e704ca1b4c35f8c7f1f6e256461280d702ce088c12b86a10329021e03a822b0a26021a044c6630bce1ab4289807705ca0af47d681cb04e5021e4e2807680eb01d4110829f04fe144c1064081856a27040d58f9f030e2fcc05d40758a2601c60958076804700cc1cd8084802b001c0388663010e0054165829f07120dfc04f83fb0086067c7d04015802a03c40be80810cc601c424985e9010e00ac18b801501e201d4044802304fd02263bb869d0eba1bec1bf809f17b246d487c8fa1070e1c340b680cb08d204341a9835508ee0fec38f832d0c7204f46ba808880eb198c16c80910eba188c051831c802b02041328071092600ac18b86630efa3cac3ae8623010e01d416c8b391f5a041c0e08091002a04ca048c077062a167a00ac071092600ac18b86630f0a11a42e981cd060643cc386801507f643943208b4a80eb01c4043808100ea01c40158663010e0c547d08b470a31021e040802b01ea16ec3bb869d010e174c0818043027a33fc1578600810f00ac160800706fe0772038c081005601c416080f504ba02f400381dd087a024404f841a80e302b4078808100e202ec13a80cd004601da038c08101e2024c06d82cf06621e5437d8007020e02f41ab85bb060e01c45af819d027a058c043809a81b7024c05e80f1010208042dd833122ce42c451785e70d2e1d1c36582af0d5a036c76e8523057e0b241ac82b3216a2cc46938d1881270af405e80f105960d5c040831b03c200ac35b82a50baa178c53b80f30cc62cf40cb833706c2036c341809281e7439c8a082af01b714e429d830b0bfd033605d861104e902d60158237057902b6056802b057a0784127836321ee001c33140ad815a0b7c13a824f0b7600ac06640ad815a02d416440ad815a036c1278d8d0b7602048cb8d6d038202540de82d481b7) (ReplayFast.packedGroup 6 0x11e01a922a807f00cc1a0833f008200c400883ef008e01ac31686390c56195401f837700c6358c6cc8035071e332c3148c5c808f2754068838f00f500fe0318007000209e46c287ed024601ec67480eb199900ce00082791b3600cc0188e1301a21fb409782f4806700046cd806304f2010405380d5006a34b40468d868063018c00080f90cb1008e65884d11555002e03280a3182500260538af100f500060308063000e0024008800b0042008c01881a30002236a018c00b0022002400a805b006222cc45788b1116a0ce403c403180160084004800700b6004401182630b8e005415d809d0066239c47687bb00622f0c34682810f1e488c0c5819103b20d340a940338016008400480070002008e45181011141002e02d80070046002c01f800c8017008c00580090022001c00a818f00621264393870b00a600cc4ed89eb008e255a029c9dd12b627b4023c12b2469008e0058009002a171c15d8023031e00c45ef402380b6001c011400b80b6001c00a81a3008e291c522800b00dd011e00381a300b600240088015008e00c40298a4d1786246a029c033013d011e4b7896d011e25cc019812b008e0ce408e40238176002c5bf4009800e018c02d80750056008c0208083002a002433d8b2718360a5c28e8a730332109c0548069027221cc0fe402f909e0d12004c075004601040408083002a002404a80bf00d2014c01740098106030c0048923033207f40348055028100be02080830056025405f80691b5e00740a081e900aa013c0fe8a2d029a058a011c05b00ea020c015801507de30e40b98073052e29cc32d8427015204e40fe8873005e008a040c075002a020c1518043205602fc2194075815e02ac056805b00ee004403a8b0f0672001c04081f680eb01d405780ad095a001c05a890913c204ac06340b5820a2eb449c40af815e018c47840af80c6001c08088de815b01d4055805b136e02b40318020815b12b403b8129000e296c4cd89c902560ce42658729219501d600a8075013b001c03188d9020223aa03ac01500ea27cc58289bf04c6001c564812b174101d6003802b0156005402d809d001a07dc563818f00e90276041809d15d21a9c4d8409d805604a409580ad017626ac04e849f21da1c9a056c08302161a9c42a826313cd02ae00a805b000e018c0d18011015625bc52588b302560512055c0070346018c05680ab12ee02bc52840ab800e068c055896d131a27fa055c1a3025602d405d8973067202aa05ac1a3015f042c03740ad834622bc45c88b511620ce409580ab808204740b9853901290296073825e811f0fbc0728040807f04044f24031807e00c2011c083187201cc80683f7004602bc0478781053a0cac0a6800700c62312051c077026e150457b409f8202292a04ec0bb067226ea029c053028100260a38008813703ec00440999076002204bc441001102564de800881270494004409199d60022045cbb3001102265b58008810f173c00440838b960022040c099219501f62f2800880f304ac2ae4025804a04ac33c4041801210fc0048515001201f400380411d5a081403c850f014e43fc21580810725010603c8007010634c4607803b0012303c03e851506520ddc0af8041195902060a8808080f338540418d3100f2303a041c009006a3ab4041807d0a2a143c87f800707220812042c345000e1e82041c0a7006b28cc1618035001102061af81a880fb1c6470a815d02c901ee00485e504121d8c1a08e1080ef001c0048515001a2bb409580090a1e314457a4075801216dc19c82a880e700242e580ef176501c67228e4306822f3a037c12b0fe101b60048b6b0e1a21bc1fd80a480cf0534208843280c710fc00440618a2a002202dc43b001101265bb833f1a59011e10e8604807f11ac151403386721d7a018c0090b9a11a4235843321fe0632005c00b0175008e5b183ee803f034c1df834100f5005628780088023145c004c007001200540088259008e08e4126826b21fa188c00f4011804600440238663006203c4019822b04fe07841328a9921fa2ce479a91970da61afc39a810d0f12038c8d780608067004400482ce8063011c331801100120b3c29e81832311008e13980118022068c00482c90b72011c15e82e5232e072c1b84011808e0044004824f1b420ad411785bb0129007e0c18ece8023011c153829f145620b2004c0470022008c33182470046007c00891670d9600c44c680330012020c02d803f232e0704024406184e6056c3458c2480b7008c004801100ee016c0e5827f04d609cc8b38331220a1e2439a869d01c604ac265405ba32e008a018c0230022011c11c81a3105a09fa004c0f100460044023803f04f2007c0188201027e0994030805b04b2002404e405b80b612bc0cd405b8046011c29e820100b5018613280f104020b4c18784b104aa08f48c387450e863cac39e87531f5a070c2c28583171e09441a582591eca184a018c0f10022007c0e7804700460044135827303c207ec03082a322ce147c3c4835306ba17ca011c2210022007c023822b0046032453382e4804708ac17282a7006216e412182d30a821d5a008c047007e09e400882e5054e008c09482210cc617a4115824f042a0a9c1bb8f3522821b2c3a98b3102d6018c03e850905a60fb476780d906720d2c0c4406382d6))) (q (q (ReplayFast.packedGroup 5 0x298c1f7400b8006016c01580010016004c5bb8d2b09ee213c215800f067a30b46998091101640ac1a182f7008215dc697817507de21f40d7400b8f42003c030800a801f000c01784ef085640aa005cbb10006016c0158009014e05cc461820b001a002c0bf400d891a0edc815400b800600ac02d8173014a061c1fb80e1009a220c001805b0002021c6dc812b034600340d088fa8007016c001400584f60002001c015000600040118b770022018c13c8005085643fc5c98c11181a01740768177024e0e9c7c1800b13a602840b9857b17ee2ee400b8c128017000c000801900c6008c60c8005010e10a4784800f181209e45bb8b9301da10ac6088177024e195c31c86ef21fe3034008804105ce047c022851b077e2d6c01381510015003e00382ef00aa416c0bc8872800b00640038033000600040118b77002209e401883ef17720ddc0028c09071e2d6c2018b92800b000c0188bb9002205cc0528bf701ae15ec609822918160eb400f801903da001400787a51b82301c0b586e2803f008c00c8011000e00cc01883ef02c603841c780c51dfa007c0b980b28067029c26c802980aa36bc0e9402380c6000400c80070f4244bc0288029185a10442668537004643940c282d08033000c5e78019181624640088063000e00cc5d88035014e00240b98c39041602942bd82d117de2fdc6098c0701ae0eb40b582308067000c5bb8bcf00c6001c019803703e20d445fb8bef042623f4499810b110900de008800103fa28b47dc828e806700640088003006607f4468800e8067000c5e78b2500320044031800703e22fdc1a88bef042600cc443893502162402019c00700c6009433f888b12720e6c482402580c6001c02f833901d2220200cc01900470bec0008cd30d6a0d1200cc003004600645e740238856018c1d983c118361ad40018c1100ca304c60385eb00ed006600090ff08560044001806304f23bcc042834505c630245c98c1116ee012c02e817701da049c32b8181034a069c0028bef0afa06d2001c011000600cc841800700c61e841d983c50666274c05083ef02e60fdc91583770af603840108cc1026a01640308761232e1bac0e08019004a008a019c00300c6010419e80331b3200dc00888bb24c204b460d80851a5500de87f83908067010400190ff000e018c7798c1b008e004445d80610cca3fa2001c063006600ec0018041014e00d402440038002004401c803d007600dc031800707de000c1c7897d190e2dbc5d881790585000e0318007002601c40308bb1000500ce0198341067e010401f80530262001c074818f21f2068a023c063008d014e018806300f6) (ReplayFast.packedGroup 4 0x7c449181ed03ca000c02180630006001400080151696001c00e8daf0652002402d802b010e082c0a78a61009e025c0268041004a221c49a918f12010036001848d0006022400581a9000640ac1db808b018202c427e808900fd002e0028007003a000c18185e9001a002c191902b013215bc3b4806d03ed002e001800b000a001c00e800d1b5e003c0c685ad002a2984049400f800a001c194800300160074006832b002a024a005c003000a001c00e800b001b026c0a6400b8086000a004c005003600b40308007065d001603180070006016c0158001010e002c083800f0012029c0c383ef02e6003432d83f701c220c40028013055e48ac0108135002e06dc00881ed130e018409e8eff19fe013435f8bd51105005e001802b00b600341fb80e11872000404384270546019c0b140118006016c00581070056003c05383ef02e600341fb80e1106200140098009030e0042009c00300560004043880b2122109c27881ed052606dc2bb805704da07ca002c001051e000c02d8001052a0014015800f014e00341fb80e10012061c0058107002300440ba81628023000c015805b001a0fdc0708c390002021c0b1814d063e10ca007c00300b600ac00084f7109e10a4215800f185a0244405902b06860bdc2bb8175065a034c1df833d0082)) (q (ReplayFast.packedGroup 2 0x7b40f88b4b1b5e016c0158063084e082c2d9804d098e00442994013800a001c00080870006003c1469057009e005416381ed03e22d2c0068daf00b600ac2fd857700c610cc2d6820b14c20134008c097008200944a38887126a246c3538900801f000c000800d0056021c405909105263354669828f04c2) (q (ReplayFast.packedGroup 1 0xc0008087001e2a4c00880630586001c0fe816901be058a003c005000e00a2008c003002640ac00280070002021c007828d20ae013c1798015058e) (ReplayFast.packedGroup 0 0x7d00c2003400580050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28983 : (runProg 6 (evenMask 217) (s28983,get4 s28983 0) p28983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h68 h75 h78 h84 h94 h100 h107 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have good : Claims4 f s28983 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4361,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1032,(R (R Z5519 u93 93) u96 96),Z1032,Z1032⟩,⟨(R u57 Z2093 57),(R Z6834 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7415,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4777 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5686 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2435,Z6939,Z2435,Z2435⟩,⟨Z3501,(R Z7644 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5205 u86 86) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1706,Z5854,Z1706,Z1706⟩,⟨Z2659,Z7092,Z2659,Z2659⟩,Z3690⟩,⟨⟨(R u71 Z745 71),(R (R Z5357 u90 90) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6743 u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,(R Z7220 u75 75),Z2888,Z2888⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4442 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z5579 u93 93),Z1129,Z1129⟩,⟨(R u108 Z2166 108),(R Z6857 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3333,Z7463,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z314 7),Z4803,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5707 u100 100),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u108 Z2485 108),Z6985,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3548,(R Z7733 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5248 u86 86) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1755,(R Z5969 u68 68),Z1755,Z1755⟩,⟨(R (R Z2741 u54 54) u61 61),Z7121,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3753⟩,⟨⟨(R Z809 u96 96),(R Z5393 u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1986 7),(R Z6764 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R (R Z7254 u28 28) u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z3982 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4510 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),(R Z5626 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2280 108),Z6889,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3380,(R Z7522 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z331 71),(R Z4842 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1574,Z5777,Z1574,Z1574⟩,⟨(R u121 Z2548 121),(R Z7038 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3606,Z7777,Z3606,Z3606⟩⟩,⟨⟨Z618,(R Z5290 u86 86),Z618,Z618⟩,⟨(R u107 Z1802 107),(R Z6493 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2830,Z7149,Z2830,Z2830⟩,Z3801⟩,⟨⟨Z864,(R Z5412 u90 90),Z864,Z864⟩,⟨(R u71 Z2022 71),(R Z6787 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z7313,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4046⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4659,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,(R Z5658 u100 100),Z1235,Z1235⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6912 u75 75),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3434,(R Z7591 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z364 71),Z4877,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5827,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7068,Z2632,Z2632⟩,Z3647⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z5332 u90 90) u93 93),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1897,(R Z6725 u68 68),Z1897,Z1897⟩,⟨Z2858,(R Z7191 u75 75),Z2858,Z2858⟩,Z3839⟩,⟨⟨Z943,Z5472,Z943,Z943⟩,⟨Z2055,(R Z6810 u68 68),Z2055,Z2055⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7354 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4263 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4402 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1049,(R (R Z5526 u93 93) u100 100),Z1049,Z1049⟩,⟨(R u121 Z2117 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,Z7436,Z3318,Z3318⟩⟩,⟨⟨(R Z268 u14 14),(R Z4782 u86 86),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1372,(R Z5691 u100 100),Z1372,Z1372⟩,⟨(R u107 Z2440 107),(R Z6961 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,(R Z7688 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z450,(R Z5221 u86 86),Z450,Z450⟩,⟨Z1723,Z5858,Z1723,Z1723⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7099,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3707⟩,⟨⟨Z765,(R (R Z5361 u90 90) u100 100),Z765,Z765⟩,⟨Z1951,(R (R Z6749 u68 68) u75 75),Z1951,Z1951⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7230 u75 75),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4464 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),(R (R Z5587 u96 96) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6863 u68 68),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3341,Z7469,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z318 71),(R Z4820 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5736,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6994 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3566,(R Z7741 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z546,(R (R Z5255 u86 86) u100 100),Z546,Z546⟩,⟨(R Z1759 u100 100),(R Z6009 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2758,(R Z7128 u28 28),Z2758,Z2758⟩,Z3760⟩,⟨⟨(R u1 Z823 1),(R Z5397 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),(R Z6771 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z7265 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z3995 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4545,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R Z5636 u96 96),Z1182,Z1182⟩,⟨Z2295,Z6893,Z2295,Z2295⟩,⟨Z3386,(R Z7530 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z335 7),(R Z4848 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1598,Z5782,Z1598,Z1598⟩,⟨Z2560,(R Z7042 u75 75),Z2560,Z2560⟩,Z3614⟩,⟨⟨(R u78 Z629 78),(R Z5296 u86 86),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1822,Z6633,Z1822,Z1822⟩,⟨Z2836,Z7155,Z2836,Z2836⟩,Z3818⟩,⟨⟨Z881,(R Z5416 u90 90),Z881,Z881⟩,⟨Z2035,(R Z6793 u68 68),Z2035,Z2035⟩,⟨(R u57 Z3033 57),Z7325,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4205 u86 86) u100 100)⟩⟩,⟨⟨⟨Z159,Z4666,Z159,Z159⟩,⟨(R u57 Z1248 57),(R Z5664 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R Z6922 u28 28),Z2401,Z2401⟩,⟨Z3445,Z7598,Z3445,Z3445⟩⟩,⟨⟨(R Z386 u68 68),Z4887,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u1 Z1672 1),Z5838,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2640 116),(R Z7072 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3656⟩,⟨⟨(R u7 Z710 7),(R (R Z5342 u90 90) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1903,(R (R Z6731 u68 68) u75 75),Z1903,Z1903⟩,⟨Z2863,(R Z7195 u75 75),Z2863,Z2863⟩,Z3860⟩,⟨⟨Z969,Z5492,Z969,Z969⟩,⟨Z2071,(R Z6815 u68 68),Z2071,Z2071⟩,⟨Z3211,Z7364,Z3211,Z3211⟩,(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4414 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5530 u93 93) u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6845 u28 28) u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3322,(R Z7445 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z291 78),(R Z4789 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1389,(R Z5696 u100 100),Z1389,Z1389⟩,⟨Z2451,Z6968,Z2451,Z2451⟩,⟨Z3527,(R Z7696 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5233 u86 86) u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1729,Z5862,Z1729,Z1729⟩,⟨(R u116 Z2703 116),Z7104,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3713⟩,⟨⟨Z778,(R Z5371 u90 90),Z778,Z778⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z6753 u68 68) u75 75),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7240 u75 75),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4473 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R (R Z5592 u96 96) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2226 107),(R Z6869 u68 68),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3355,(R Z7491 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z322 71),(R Z4832 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1554,Z5752,Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z7000 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R Z7747 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z557,(R Z5270 u86 86),Z557,Z557⟩,⟨(R Z1764 u100 100),Z6149,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7132 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3776⟩,⟨⟨(R u65 Z845 65),(R Z5403 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2007 71),(R Z6776 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R Z7272 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1198,(R Z5642 u96 96),Z1198,Z1198⟩,⟨(R (R Z2318 u46 46) u61 61),Z6898,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z7558,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z339 7),Z4856,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5786,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7047 u75 75),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3618⟩,⟨⟨(R u78 Z680 78),(R Z5308 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6716 u68 68),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2848,Z7162,Z2848,Z2848⟩,Z3826⟩,⟨⟨(R u84 Z906 84),(R Z5448 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2044,(R Z6797 u68 68),Z2044,Z2044⟩,⟨(R u121 Z3055 121),Z7338,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4226 u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4688,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5668 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2423 u43 43),Z6931,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3471,Z7611,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z395 1),Z4893,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u65 Z1692 65),Z5844,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2646 116),Z7077,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3665⟩,⟨⟨(R u7 Z719 7),(R (R Z5348 u90 90) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1921,(R Z6735 u68 68),Z1921,Z1921⟩,⟨Z2869,(R Z7204 u75 75),Z2869,Z2869⟩,Z3864⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5501,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z2078 u100 100),(R Z6821 u68 68),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7398,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4421 u96 96) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,(R Z5566 u93 93),Z1088,Z1088⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6850 u68 68),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3326,(R Z7452 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z306 7),(R Z4794 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1428 84),(R Z5701 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6977,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3534,Z7709,Z3534,Z3534⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5241 u86 86) u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1736,Z5869,Z1736,Z1736⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7110,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3737⟩,⟨⟨(R u78 Z788 78),(R Z5380 u90 90),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z6758 u68 68) u75 75),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R (R Z7249 u28 28) u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4490 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),(R Z5609 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6885,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3373,Z7505,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z327 71),(R Z4837 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1559,Z5768,Z1559,Z1559⟩,⟨(R u121 Z2541 121),Z7006,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z7753 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u108 Z591 108),(R Z5276 u86 86),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1787 u43 43),Z6373,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2825,Z7140,Z2825,Z2825⟩,Z3783⟩,⟨⟨(R u65 Z853 65),(R Z5408 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2016 71),(R (R Z6783 u28 28) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7284 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4030⟩⟩,⟨⟨⟨Z88,Z4644,Z88,Z88⟩,⟨(R Z1207 u20 20),(R Z5652 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2334,(R Z6904 u75 75),Z2334,Z2334⟩,⟨Z3425,Z7581,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z343 7),Z4863,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5821,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R Z7058 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3633⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z5323 u90 90),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1885,(R Z6720 u68 68),Z1885,Z1885⟩,⟨Z2853,(R Z7181 u75 75),Z2853,Z2853⟩,Z3830⟩,⟨⟨Z935,Z5462,Z935,Z935⟩,⟨Z2049,(R Z6806 u68 68),Z2049,Z2049⟩,⟨(R u121 Z3059 121),Z7345,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4245 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4724,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R Z5682 u100 100),Z1341,Z1341⟩,⟨(R u107 Z2428 107),Z6935,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3489,Z7617,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5196 u86 86) u90 90) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1700 65),Z5848,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z7084,Z2652,Z2652⟩,Z3672⟩,⟨⟨(R u7 Z725 7),(R (R Z5352 u90 90) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1925,(R Z6739 u68 68),Z1925,Z1925⟩,⟨Z2875,(R Z7210 u75 75),Z2875,Z2875⟩,Z3874⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5508,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z2082 u100 100),(R Z6830 u68 68),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3256,Z7404,Z3256,Z3256⟩,(R Z4315 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4367,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,(R (R Z5522 u93 93) u100 100),Z1038,Z1038⟩,⟨(R u57 Z2100 57),(R Z6836 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7416,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4778 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5687 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2437,Z6940,Z2437,Z2437⟩,⟨Z3503,(R Z7645 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5206 u86 86) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨Z2665,Z7095,Z2665,Z2665⟩,Z3691⟩,⟨⟨(R u71 Z746 71),(R (R Z5358 u90 90) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6745 u68 68),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7222 u75 75),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4443 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),(R Z5582 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2177 108),(R Z6858 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3335,Z7465,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z315 7),Z4807,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1461,Z5714,Z1461,Z1461⟩,⟨(R u108 Z2487 108),Z6987,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3550,(R Z7734 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z5250 u86 86) u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1756,(R Z5973 u68 68),Z1756,Z1756⟩,⟨(R (R Z2743 u54 54) u61 61),Z7122,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3756⟩,⟨⟨Z811,(R Z5394 u90 90),Z811,Z811⟩,⟨(R u7 Z1987 7),(R Z6766 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R (R Z7256 u28 28) u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z3983 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4514,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1172 71),(R Z5630 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2281 108),Z6890,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3382,(R Z7523 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z332 71),(R Z4843 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1578,Z5778,Z1578,Z1578⟩,⟨(R u121 Z2550 121),(R Z7039 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3609,Z7798,Z3609,Z3609⟩⟩,⟨⟨(R Z620 u14 14),(R Z5291 u86 86),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u107 Z1805 107),(R Z6549 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2831,Z7151,Z2831,Z2831⟩,Z3803⟩,⟨⟨Z869,(R Z5413 u90 90),Z869,Z869⟩,⟨(R u71 Z2023 71),(R Z6788 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z7320,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4191 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4662,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5659 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6916 u75 75),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3437,(R Z7592 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z368 71),Z4881,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1659,Z5831,Z1659,Z1659⟩,⟨Z2633,Z7069,Z2633,Z2633⟩,Z3649⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5333 u90 90) u93 93),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1898,(R Z6726 u68 68),Z1898,Z1898⟩,⟨Z2859,(R (R Z7192 u28 28) u75 75),Z2859,Z2859⟩,Z3854⟩,⟨⟨(R u84 Z945 84),Z5486,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2058,(R Z6811 u68 68),Z2058,Z2058⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7355 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4403 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5527 u93 93) u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2119 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z7437,Z3319,Z3319⟩⟩,⟨⟨(R Z269 u14 14),(R Z4783 u86 86),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1374,(R Z5693 u100 100),Z1374,Z1374⟩,⟨Z2441,Z6963,Z2441,Z2441⟩,⟨Z3521,(R Z7689 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z456,(R (R (R Z5223 u86 86) u93 93) u100 100),Z456,Z456⟩,⟨Z1724,Z5859,Z1724,Z1724⟩,⟨(R u116 Z2697 116),Z7100,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3708⟩,⟨⟨Z768,(R (R Z5362 u90 90) u100 100),Z768,Z768⟩,⟨Z1954,(R (R Z6750 u68 68) u75 75),Z1954,Z1954⟩,⟨(R u116 Z2910 116),(R Z7231 u75 75),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4467 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R (R Z5588 u96 96) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6864 u68 68),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3351,Z7471,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),(R Z4824 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5741,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,(R Z6995 u28 28),Z2507,Z2507⟩,⟨Z3568,(R Z7742 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z547,(R (R Z5256 u86 86) u100 100),Z547,Z547⟩,⟨(R Z1760 u100 100),Z6029,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2761,(R Z7129 u28 28),Z2761,Z2761⟩,Z3762⟩,⟨⟨(R u1 Z825 1),(R Z5398 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1995 7),(R Z6772 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z7267 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z3998 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,(R Z5638 u96 96),Z1184,Z1184⟩,⟨Z2308,Z6894,Z2308,Z2308⟩,⟨Z3388,Z7532,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z336 7),Z4849,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5783,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z7043 u28 28) u75 75),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3615⟩,⟨⟨(R u78 Z632 78),(R Z5301 u86 86),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1825,(R Z6713 u68 68),Z1825,Z1825⟩,⟨Z2838,Z7157,Z2838,Z2838⟩,Z3823⟩,⟨⟨Z882,(R Z5417 u90 90),Z882,Z882⟩,⟨Z2036,(R Z6794 u68 68),Z2036,Z2036⟩,⟨(R u121 Z3045 121),Z7332,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4211 u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4670,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1276 121),(R Z5665 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2404,Z6925,Z2404,Z2404⟩,⟨Z3446,Z7605,Z3446,Z3446⟩⟩,⟨⟨Z387,Z4889,Z387,Z387⟩,⟨(R u1 Z1674 1),Z5841,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2642 116),Z7074,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3658⟩,⟨⟨(R u7 Z713 7),(R (R Z5344 u90 90) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1905,(R Z6732 u68 68),Z1905,Z1905⟩,⟨Z2865,(R Z7197 u75 75),Z2865,Z2865⟩,Z3861⟩,⟨⟨(R u84 Z998 84),Z5494,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2072,(R Z6817 u68 68),Z2072,Z2072⟩,⟨Z3231,Z7378,Z3231,Z3231⟩,(R Z4298 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4415 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R Z5540 u93 93),Z1077,Z1077⟩,⟨Z2136,(R (R Z6847 u28 28) u68 68),Z2136,Z2136⟩,⟨Z3323,(R Z7446 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z296 u86 86),(R Z4791 u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1390 u75 75),(R Z5697 u100 100),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2454,(R Z6972 u28 28),Z2454,Z2454⟩,⟨Z3528,Z7698,Z3528,Z3528⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1731,Z5864,Z1731,Z1731⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7106,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3715⟩,⟨⟨(R Z779 u14 14),(R Z5375 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1973 u118 118),(R (R (R Z6754 u28 28) u68 68) u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2933 57),(R Z7241 u75 75),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4474 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R (R Z5595 u96 96) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6873 u68 68),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3357,Z7493,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z324 71),(R Z4833 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1555,Z5765,Z1555,Z1555⟩,⟨(R u57 Z2521 57),Z7002,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3575,(R Z7748 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5272 u86 86),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1765,(R Z6213 u75 75),Z1765,Z1765⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7134 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3778⟩,⟨⟨(R u65 Z847 65),(R Z5404 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2010 71),(R Z6779 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7273 u75 75),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1202,(R Z5645 u96 96),Z1202,Z1202⟩,⟨(R (R Z2319 u46 46) u61 61),Z6900,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,(R Z7568 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z340 7),Z4857,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1604 u96 96),Z5787,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u116 Z2589 116),(R Z7048 u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3619⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z5310 u86 86),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1871,(R Z6717 u68 68),Z1871,Z1871⟩,⟨Z2849,Z7164,Z2849,Z2849⟩,Z3827⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5449 u100 100),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2046,(R Z6798 u68 68),Z2046,Z2046⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7340,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4227 u86 86)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4702,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5669 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2425,Z6932,Z2425,Z2425⟩,⟨Z3472,Z7612,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z396 1),Z4899,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1694 65),Z5845,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2647 116),Z7079,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3666⟩,⟨⟨(R u7 Z720 7),(R (R Z5349 u90 90) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1922,(R Z6736 u68 68),Z1922,Z1922⟩,⟨Z2872,(R (R Z7205 u28 28) u75 75),Z2872,Z2872⟩,Z3866⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5502,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z2079 u100 100),(R Z6822 u68 68),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7400,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4422 u96 96) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5567 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2161 u46 46),(R Z6853 u68 68),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3327,Z7454,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z308 7),(R Z4796 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1429 84),(R Z5703 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6979,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3545,Z7712,Z3545,Z3545⟩⟩,⟨⟨Z496,(R (R Z5244 u86 86) u96 96),Z496,Z496⟩,⟨Z1743,Z5871,Z1743,Z1743⟩,⟨Z2719,Z7111,Z2719,Z2719⟩,Z3739⟩,⟨⟨(R u78 Z795 78),(R Z5381 u90 90),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1977,(R (R Z6759 u68 68) u75 75),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R (R Z7250 u28 28) u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3931⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4494 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),(R Z5611 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6886,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3375,(R Z7512 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z328 71),(R Z4838 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1560,Z5769,Z1560,Z1560⟩,⟨(R u121 Z2542 121),Z7019,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,(R Z7754 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),(R Z5286 u86 86),(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨Z1788,(R Z6409 u28 28),Z1788,Z1788⟩,⟨Z2826,Z7145,Z2826,Z2826⟩,Z3784⟩,⟨⟨(R u65 Z854 65),(R Z5409 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),(R Z6784 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7295,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4650,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1215 84),(R Z5653 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2336,(R Z6905 u75 75),Z2336,Z2336⟩,⟨Z3427,(R Z7588 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z344 7),Z4865,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5823,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7061,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3642⟩,⟨⟨(R u78 Z689 78),(R Z5324 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1893,(R (R Z6721 u28 28) u68 68),Z1893,Z1893⟩,⟨Z2854,(R Z7183 u75 75),Z2854,Z2854⟩,Z3832⟩,⟨⟨(R Z938 u20 20),Z5468,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2052,(R Z6807 u68 68),Z2052,Z2052⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7346,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4246 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4727,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1355,(R Z5683 u100 100),Z1355,Z1355⟩,⟨Z2430,(R Z6936 u28 28),Z2430,Z2430⟩,⟨Z3491,(R Z7633 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5198 u86 86) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1701 65),Z5850,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,(R Z7085 u28 28),Z2655,Z2655⟩,Z3675⟩,⟨⟨(R u71 Z733 71),(R (R Z5353 u90 90) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1928,(R Z6740 u68 68),Z1928,Z1928⟩,⟨Z2876,(R Z7212 u75 75),Z2876,Z2876⟩,Z3875⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5511 u93 93) u96 96),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2083,(R Z6831 u68 68),Z2083,Z2083⟩,⟨Z3257,Z7406,Z3257,Z3257⟩,(R Z4319 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4371 u93 93) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1041,(R (R Z5524 u93 93) u100 100),Z1041,Z1041⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6838 u68 68),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3263 u125 125),Z7418,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4779 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1368,(R Z5689 u100 100),Z1368,Z1368⟩,⟨(R u107 Z2438 107),Z6941,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3505,Z7653,Z3505,Z3505⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z5207 u86 86) u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1714,Z5856,Z1714,Z1714⟩,⟨(R u116 Z2693 116),Z7096,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3694⟩,⟨⟨(R u71 Z751 71),(R (R Z5359 u90 90) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6747 u68 68),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7224 u75 75),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4458 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),(R Z5584 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6860 u68 68),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3337,Z7467,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4814 u93 93) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1464,Z5715,Z1464,Z1464⟩,⟨Z2489,Z6989,Z2489,Z2489⟩,⟨Z3563,(R Z7736 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z5251 u86 86) u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1757,(R (R Z5989 u28 28) u68 68),Z1757,Z1757⟩,⟨(R (R Z2744 u54 54) u61 61),Z7123,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3757⟩,⟨⟨(R u1 Z814 1),(R Z5395 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),(R Z6767 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7258 u75 75),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4526,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),(R Z5632 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2284 108),(R Z6891 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3384,(R Z7524 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z333 71),(R Z4846 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1579,Z5779,Z1579,Z1579⟩,⟨(R u121 Z2551 121),(R Z7040 u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,Z7800,Z3611,Z3611⟩⟩,⟨⟨(R Z621 u14 14),(R Z5292 u86 86),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1814 u100 100),Z6577,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2832,Z7152,Z2832,Z2832⟩,Z3805⟩,⟨⟨Z871,(R Z5414 u90 90),Z871,Z871⟩,⟨Z2030,(R Z6790 u68 68),Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R Z7322 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4199 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5660 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6919,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3441,(R Z7594 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z369 71),Z4882,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u1 Z1663 1),Z5835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z7070,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3651⟩,⟨⟨Z705,(R (R Z5338 u90 90) u93 93),Z705,Z705⟩,⟨Z1899,(R Z6728 u68 68),Z1899,Z1899⟩,⟨Z2860,(R Z7193 u75 75),Z2860,Z2860⟩,Z3858⟩,⟨⟨(R u84 Z948 84),Z5488,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2059,(R Z6812 u68 68),Z2059,Z2059⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7356 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4411 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1072 u86 86),(R (R Z5528 u93 93) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6842 u28 28) u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3320,Z7439,Z3320,Z3320⟩⟩,⟨⟨Z270,(R (R Z4787 u90 90) u100 100),Z270,Z270⟩,⟨Z1378,(R Z5694 u100 100),Z1378,Z1378⟩,⟨(R u107 Z2444 107),Z6964,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3522,(R Z7690 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z460,(R (R Z5227 u86 86) u93 93),Z460,Z460⟩,⟨Z1726,Z5860,Z1726,Z1726⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7101,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3710⟩,⟨⟨Z776,(R Z5369 u90 90),Z776,Z776⟩,⟨Z1957,(R (R Z6751 u68 68) u75 75),Z1957,Z1957⟩,⟨(R u116 Z2911 116),(R Z7233 u75 75),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4470 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),(R (R Z5590 u96 96) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6866 u68 68),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3352,Z7473,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4826 u96 96) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5748,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z6996 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z7743 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z548,(R (R Z5257 u86 86) u100 100),Z548,Z548⟩,⟨(R Z1761 u100 100),Z6053,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2764,(R Z7130 u28 28),Z2764,Z2764⟩,Z3763⟩,⟨⟨(R u1 Z827 1),(R Z5399 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1996 7),(R Z6773 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R Z7269 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4548,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1191,(R Z5640 u96 96),Z1191,Z1191⟩,⟨Z2310,Z6895,Z2310,Z2310⟩,⟨Z3390,Z7541,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),Z4852,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1601 u93 93) u96 96),Z5784,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7045 u75 75),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3616⟩,⟨⟨(R Z651 u93 93),(R Z5303 u86 86),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1831,(R (R Z6714 u68 68) u75 75),Z1831,Z1831⟩,⟨Z2842,Z7158,Z2842,Z2842⟩,Z3824⟩,⟨⟨(R Z887 u20 20),(R Z5429 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2041,(R Z6795 u68 68),Z2041,Z2041⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7333 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4214 u86 86)⟩⟩,⟨⟨⟨Z163,Z4671,Z163,Z163⟩,⟨(R u121 Z1277 121),(R Z5666 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2409,Z6926,Z2409,Z2409⟩,⟨Z3469,Z7607,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z389 1),Z4891,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1675 1),Z5842,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2644 116),Z7075,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3661⟩,⟨⟨(R u7 Z714 7),(R (R Z5346 u90 90) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1919,(R Z6733 u68 68),Z1919,Z1919⟩,⟨Z2866,(R Z7199 u75 75),Z2866,Z2866⟩,Z3862⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5496,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2076,(R Z6818 u68 68),Z2076,Z2076⟩,⟨(R (R Z3232 u61 61) u64 64),Z7389,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4300 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4416 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R Z5549 u93 93),Z1079,Z1079⟩,⟨Z2145,(R Z6848 u68 68),Z2145,Z2145⟩,⟨Z3324,(R Z7448 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z302 7),(R Z4792 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1391 u75 75),(R Z5698 u100 100),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2463,Z6973,Z2463,Z2463⟩,⟨Z3530,Z7705,Z3530,Z3530⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z5237 u86 86) u96 96),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1734,Z5866,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7107,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3733⟩,⟨⟨(R Z780 u14 14),(R Z5376 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z6756 u68 68) u75 75),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2935 57),(R Z7243 u75 75),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z3907 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4475 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1158 71),(R (R Z5596 u96 96) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6875 u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3359,Z7494,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z325 71),(R Z4835 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1557,Z5766,Z1557,Z1557⟩,⟨(R u121 Z2535 121),Z7003,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7749 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u108 Z585 108),(R Z5274 u86 86),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1768,Z6245,Z1768,Z1768⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7136 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3780⟩,⟨⟨(R u65 Z849 65),(R Z5406 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),(R Z6780 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7275 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4582,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1203 u20 20),(R Z5648 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6902 u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z341 7),Z4860,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1605 u93 93),Z5788,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 Z2590 116),(R Z7050 u75 75),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3620⟩,⟨⟨(R u78 Z683 78),(R Z5312 u86 86),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1874,(R Z6718 u68 68),Z1874,Z1874⟩,⟨Z2850,Z7166,Z2850,Z2850⟩,Z3828⟩,⟨⟨Z928,(R Z5452 u100 100),Z928,Z928⟩,⟨Z2047,(R Z6801 u68 68),Z2047,Z2047⟩,⟨(R u121 Z3057 121),Z7342,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4230 u86 86)⟩⟩,⟨⟨⟨Z194,Z4714,Z194,Z194⟩,⟨(R Z1312 u28 28),(R Z5670 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2426 u43 43),Z6933,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3475,Z7613,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z398 1),Z4901,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),Z5846,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2649 116),Z7081,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3668⟩,⟨⟨(R u7 Z722 7),(R (R Z5350 u90 90) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1923,(R Z6737 u68 68),Z1923,Z1923⟩,⟨Z2873,(R Z7207 u75 75),Z2873,Z2873⟩,Z3868⟩,⟨⟨(R u84 Z1007 84),Z5504,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2080,(R Z6826 u68 68),Z2080,Z2080⟩,⟨Z3254,(R Z7401 u28 28),Z3254,Z3254⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4427 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5570 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6855 u68 68),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3328,Z7461,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z309 7),(R Z4797 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1430,(R Z5705 u100 100),Z1430,Z1430⟩,⟨(R (R Z2479 u44 44) u64 64),Z6981,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3546,Z7713,Z3546,Z3546⟩⟩,⟨⟨Z499,(R (R Z5245 u86 86) u96 96),Z499,Z499⟩,⟨Z1744,Z5872,Z1744,Z1744⟩,⟨Z2735,(R Z7118 u28 28),Z2735,Z2735⟩,Z3750⟩,⟨⟨(R u78 Z797 78),(R Z5391 u90 90),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u7 Z1981 7),(R (R Z6761 u68 68) u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R (R Z7251 u28 28) u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4506 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),(R Z5612 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6887,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3376,Z7514,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z329 71),(R Z4839 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1563,Z5772,Z1563,Z1563⟩,⟨(R u121 Z2544 121),Z7028,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,(R Z7760 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z599,(R Z5287 u86 86),Z599,Z599⟩,⟨(R Z1790 u43 43),Z6469,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2827,Z7146,Z2827,Z2827⟩,Z3787⟩,⟨⟨(R u65 Z856 65),(R Z5410 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),(R Z6785 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z7299,Z3018,Z3018⟩,Z4038⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1227 84),(R Z5655 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2339,(R (R Z6907 u28 28) u75 75),Z2339,Z2339⟩,⟨Z3428,(R Z7589 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z362 71),Z4866,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5825,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2613,Z7063,Z2613,Z2613⟩,Z3644⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z5325 u90 90),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1894,(R Z6723 u68 68),Z1894,Z1894⟩,⟨Z2855,(R Z7188 u75 75),Z2855,Z2855⟩,Z3833⟩,⟨⟨(R Z940 u20 20),Z5470,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2053,(R (R Z6808 u28 28) u68 68),Z2053,Z2053⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7350,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R Z4248 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4730,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,(R Z5684 u100 100),Z1358,Z1358⟩,⟨Z2431,Z6937,Z2431,Z2431⟩,⟨Z3498,Z7635,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5203 u86 86) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1703 65),Z5851,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z7088,Z2657,Z2657⟩,Z3677⟩,⟨⟨(R u71 Z739 71),(R (R Z5355 u90 90) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1931,(R Z6741 u68 68),Z1931,Z1931⟩,⟨Z2877,(R (R Z7217 u28 28) u75 75),Z2877,Z2877⟩,Z3876⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),(R (R Z5513 u93 93) u96 96),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u57 Z2089 57),(R Z6832 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7412,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4322 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4394 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,(R (R Z5525 u93 93) u100 100),Z1046,Z1046⟩,⟨(R u121 Z2115 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,Z7427,Z3317,Z3317⟩⟩,⟨⟨Z247,(R Z4781 u86 86),Z247,Z247⟩,⟨Z1369,(R Z5690 u100 100),Z1369,Z1369⟩,⟨(R u107 Z2439 107),(R Z6949 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3506,Z7668,Z3506,Z3506⟩⟩,⟨⟨Z440,(R Z5220 u86 86),Z440,Z440⟩,⟨Z1718,Z5857,Z1718,Z1718⟩,⟨(R u116 Z2694 116),(R Z7097 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3696⟩,⟨⟨Z758,(R (R Z5360 u90 90) u100 100),Z758,Z758⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6748 u68 68) u75 75),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7228 u28 28) u75 75),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4459 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),(R Z5586 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6862 u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3339,Z7468,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z317 7),(R Z4816 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5730,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2498 108),(R Z6993 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3564,(R Z7740 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5252 u86 86) u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1758,(R Z6001 u68 68),Z1758,Z1758⟩,⟨Z2757,Z7127,Z2757,Z2757⟩,Z3759⟩,⟨⟨(R u1 Z817 1),(R Z5396 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),(R (R Z6769 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7262 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z3994 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4530,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1175 71),(R Z5633 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6892,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3385,(R Z7526 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z334,(R Z4847 u100 100),Z334,Z334⟩,⟨Z1597,Z5780,Z1597,Z1597⟩,⟨Z2556,(R Z7041 u75 75),Z2556,Z2556⟩,⟨Z3613,Z7809,Z3613,Z3613⟩⟩,⟨⟨Z625,(R Z5295 u86 86),Z625,Z625⟩,⟨Z1819,Z6609,Z1819,Z1819⟩,⟨Z2834,Z7153,Z2834,Z2834⟩,Z3806⟩,⟨⟨Z873,(R Z5415 u90 90),Z873,Z873⟩,⟨Z2031,(R Z6792 u68 68),Z2031,Z2031⟩,⟨(R u57 Z3031 57),Z7324,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4203 u86 86) u96 96)⟩⟩,⟨⟨⟨Z156,Z4665,Z156,Z156⟩,⟨(R u57 Z1244 57),(R Z5661 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2347 u125 125),Z6920,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,(R Z7596 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z370 71),Z4886,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1666 1),Z5837,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),Z7071,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3653⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5340 u90 90) u96 96) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1900,(R Z6730 u68 68),Z1900,Z1900⟩,⟨Z2862,(R Z7194 u75 75),Z2862,Z2862⟩,Z3859⟩,⟨⟨(R u84 Z952 84),Z5489,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2070,(R Z6813 u68 68),Z2070,Z2070⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7357 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4413 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5529 u93 93) u100 100),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6843 u28 28) u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3321,(R Z7444 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z288 78),(R Z4788 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1388 u75 75),(R Z5695 u100 100),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2446 107),Z6965,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3524,(R Z7692 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z5228 u86 86) u93 93),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1728,Z5861,Z1728,Z1728⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7102,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3712⟩,⟨⟨Z777,(R Z5370 u90 90),Z777,Z777⟩,⟨Z1963,(R (R Z6752 u68 68) u75 75),Z1963,Z1963⟩,⟨(R u116 Z2923 116),(R (R Z7238 u28 28) u75 75),(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4471 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),(R (R Z5591 u96 96) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6868 u68 68),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3353,Z7474,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z321 71),(R Z4831 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1553,Z5750,Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z6998 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z7745 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z551,(R Z5266 u86 86),Z551,Z551⟩,⟨(R Z1762 u100 100),Z6141,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7131 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3775⟩,⟨⟨(R u65 Z843 65),(R Z5401 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R Z6774 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z7271 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4562,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1197,(R Z5641 u96 96),Z1197,Z1197⟩,⟨(R (R Z2316 u46 46) u61 61),Z6896,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,Z7547,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z338 7),Z4853,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1602 u93 93) u96 96),Z5785,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R Z2585 u54 54),(R Z7046 u75 75),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3617⟩,⟨⟨(R u78 Z679 78),(R Z5305 u86 86),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6715 u68 68),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2843,Z7160,Z2843,Z2843⟩,Z3825⟩,⟨⟨(R u84 Z894 84),(R Z5441 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2042,(R (R Z6796 u28 28) u68 68),Z2042,Z2042⟩,⟨(R u121 Z3048 121),Z7334,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4223 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4686,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5667 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2411,Z6929,Z2411,Z2411⟩,⟨Z3470,Z7609,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z392 1),Z4892,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1689 65),Z5843,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2645 116),Z7076,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R (R Z5347 u90 90) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1920,(R Z6734 u68 68),Z1920,Z1920⟩,⟨Z2868,(R Z7202 u75 75),Z2868,Z2868⟩,Z3863⟩,⟨⟨(R u84 Z1001 84),Z5497,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z2077 u100 100),(R (R Z6819 u28 28) u68 68),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7396,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4305 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4419 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z5564 u93 93),Z1082,Z1082⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6849 u68 68),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3325,(R Z7450 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z304 7),(R Z4793 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1392 u75 75),(R Z5700 u100 100),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6976,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3531,Z7707,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z5239 u86 86) u96 96),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1735,Z5868,Z1735,Z1735⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7108 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3735⟩,⟨⟨Z783,(R Z5378 u90 90),Z783,Z783⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z6757 u68 68) u75 75),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2937 57),(R (R Z7248 u28 28) u75 75),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z3915⟩⟩,⟨⟨⟨Z35,(R Z4486 u100 100),Z35,Z35⟩,⟨(R u71 Z1161 71),(R Z5606 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6884 u75 75),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3372,(R Z7502 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z326 71),(R Z4836 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1558,Z5767,Z1558,Z1558⟩,⟨(R u121 Z2538 121),Z7004,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,(R Z7751 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u108 Z588 108),(R Z5275 u86 86),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1771,Z6281,Z1771,Z1771⟩,⟨(R Z2771 u125 125),Z7138,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3782⟩,⟨⟨(R u65 Z851 65),(R Z5407 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2013 71),(R Z6782 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7278 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4026⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4639,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1205 u20 20),(R Z5650 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2332,(R Z6903 u75 75),Z2332,Z2332⟩,⟨Z3424,Z7580,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z342 7),Z4862,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1614,Z5817,Z1614,Z1614⟩,⟨Z2596,(R Z7052 u75 75),Z2596,Z2596⟩,Z3632⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z5322 u90 90),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1879,(R Z6719 u68 68),Z1879,Z1879⟩,⟨Z2852,(R Z7176 u75 75),Z2852,Z2852⟩,Z3829⟩,⟨⟨Z932,(R Z5453 u100 100),Z932,Z932⟩,⟨Z2048,(R Z6805 u68 68),Z2048,Z2048⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7343 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4238 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4722,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5681 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2427 u43 43),Z6934,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3488,Z7615,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z401 1),Z4903,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u65 Z1698 65),Z5847,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,Z7082,Z2651,Z2651⟩,Z3670⟩,⟨⟨(R u7 Z723 7),(R (R Z5351 u90 90) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1924,(R (R Z6738 u28 28) u68 68),Z1924,Z1924⟩,⟨Z2874,(R Z7208 u75 75),Z2874,Z2874⟩,Z3873⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5506,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z2081 u100 100),(R (R Z6829 u28 28) u68 68),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3255,Z7403,Z3255,Z3255⟩,(R Z4311 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4439 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5575 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z2164 108),(R Z6856 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3331,Z7462,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z310 7),(R Z4798 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1440 84),(R Z5706 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6982 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3547,Z7715,Z3547,Z3547⟩⟩,⟨⟨Z514,(R (R Z5247 u86 86) u100 100),Z514,Z514⟩,⟨Z1746,(R Z5957 u68 68),Z1746,Z1746⟩,⟨(R (R Z2740 u54 54) u61 61),Z7120,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3752⟩,⟨⟨(R u78 Z799 78),(R Z5392 u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u7 Z1984 7),(R (R Z6763 u68 68) u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R (R Z7252 u28 28) u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4508 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),(R Z5615 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6888,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3378,Z7515,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z330 71),(R Z4841 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1566,Z5776,Z1566,Z1566⟩,⟨(R u121 Z2547 121),Z7035,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z7769,Z3596,Z3596⟩⟩,⟨⟨Z615,(R Z5289 u86 86),Z615,Z615⟩,⟨(R Z1791 u43 43),Z6473,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2828,Z7147,Z2828,Z2828⟩,Z3789⟩,⟨⟨Z859,(R Z5411 u90 90),Z859,Z859⟩,⟨(R u71 Z2021 71),(R Z6786 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),Z7300,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4654,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5657 u100 100),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6910 u75 75),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3430,(R Z7590 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z363 71),Z4867,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5826,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2629,Z7065,Z2629,Z2629⟩,Z3645⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1895,(R Z6724 u68 68),Z1895,Z1895⟩,⟨Z2856,(R Z7189 u75 75),Z2856,Z2856⟩,Z3835⟩,⟨⟨(R Z942 u20 20),Z5471,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2054,(R Z6809 u68 68),Z2054,Z2054⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7353 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4251 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4772 u86 86) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1361,(R Z5685 u100 100),Z1361,Z1361⟩,⟨(R u107 Z2433 107),Z6938,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3500,(R Z7643 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5204 u86 86) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1704 65),Z5853,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z7090,Z2658,Z2658⟩,Z3689⟩,⟨⟨(R u71 Z740 71),(R (R Z5356 u90 90) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1937,(R Z6742 u68 68),Z1937,Z1937⟩,⟨Z2878,(R Z7219 u75 75),Z2878,Z2878⟩,Z3877⟩,⟨⟨Z1023,(R (R Z5515 u93 93) u96 96),Z1023,Z1023⟩,⟨(R u57 Z2091 57),(R Z6833 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7413 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,Z4342⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28983 ok28983)
