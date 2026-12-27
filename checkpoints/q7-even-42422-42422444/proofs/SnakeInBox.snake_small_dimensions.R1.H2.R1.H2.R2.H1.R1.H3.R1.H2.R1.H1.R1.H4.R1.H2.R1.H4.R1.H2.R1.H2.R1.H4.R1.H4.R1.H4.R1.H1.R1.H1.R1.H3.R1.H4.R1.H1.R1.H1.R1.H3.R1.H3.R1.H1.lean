import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s36224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457387) (lf 7231979450987862016036) (lf 57349)) (node (lf 15235113123) (lf 8412679151501408124952) (lf 15235113123) (lf 15235113123)) (node (lf 5973286981) (lf 1116992771199549494) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023324234498218) (lf 8634112177562782056544) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1138699) (lf 131948911755271) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 117653516009500) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 1008916274136809530) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 137998776270870) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 8456192011) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 1117019159478976540) (lf 132504104607889) (lf 132504104607889)) (node (lf 136903762043033) (lf 9150593972437638709312) (lf 136903762043033) (lf 136903762043033)) (node (lf 3350935) (lf 2007120) (lf 3350935) (lf 3350935))) (node (node (lf 972865490711117960) (lf 1080947480969052184) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105565935550638) (lf 1080962874132086836) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709958062240) (lf 1080983764853276756) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211569) (lf 8781505939988143390732) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597573) (lf 3449251) (lf 104465013653546) (lf 1597573)) (node (lf 15369347237) (lf 9150611964845915668504) (lf 15369347237) (lf 15369347237)) (node (lf 12175328513094792527882) (lf 8265042165009354391606) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 69826572574827) (lf 1117018060370149476) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11611021453) (lf 1080958476085460999) (lf 11611021453) (lf 11611021453)) (node (lf 6936768500368374268044) (lf 1080969471201902620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641470487) (lf 1080981565829988410) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800631) (lf 16845635616) (lf 8523800631) (lf 8523800631))) (node (node (lf 98966046916740) (lf 1008916274136809479) (lf 98966046916740) (lf 98966046916740)) (node (lf 169328347742228) (lf 1026915279751823404) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909840411) (lf 1026930672914825288) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 1103500669518282826) (lf 3162383) (lf 3162383))) (node (node (lf 2214830101) (lf 8043591147639215128600) (lf 2214830101) (lf 2214830101)) (node (lf 1153027620231151792) (lf 8486403092794760036404) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15772442787) (lf 1117019159478976596) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 7969786154746709934100) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 864774695634010119) (lf 122058542137406) (lf 2483200005)) (node (lf 15503515811) (lf 1080958476085461020) (lf 15503515811) (lf 15503515811)) (node (lf 15906414733) (lf 9150548930943806783542) (lf 15906414733) (lf 15906414733)) (node (lf 131407411994799) (lf 1130514566271811592) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 98964502642699) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 125351037141020) (lf 7449600047) (lf 7449600047)) (node (lf 135804653068439) (lf 1080992560946430010) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905708437720) (lf 1130500274633703462) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 963870386017198226) (lf 9329164372) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11437512784544503480342) (lf 1035922479140995116) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701915) (lf 8412724213885960978504) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 82472499068936) (lf 3326231) (lf 3326231))) (node (node (lf 35736342732825) (lf 864774695634288664) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 8855401024664405458996) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 9150593984532266614870) (lf 15504007335) (lf 15504007335)) (node (lf 3195211) (lf 118757322850326) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 105562444922908) (lf 1071975465952673872) (lf 319495)) (node (lf 11812503688) (lf 100059450884124) (lf 11812503688) (lf 11812503688)) (node (lf 1827023) (lf 1053942376819408950) (lf 1827023) (lf 1827023)) (node (lf 140753663525040) (lf 1130496974890811412) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 11879587985) (lf 100064887291958) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 1080983764853276700) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865737) (lf 1008911876090396736) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884563640382) (lf 1130525563669954602) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10330573015638421438472) (lf 1080992560946429959) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11584834533905444192282) (lf 819754092120686644) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123160269340878) (lf 1053952272424058952) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162407) (lf 7969660049559096819724) (lf 3162407) (lf 3162407))) (node (node (lf 123158188531864) (lf 8265042148516679974936) (lf 123158188531864) (lf 123158188531864)) (node (lf 14430101705) (lf 1026919679543509044) (lf 14430101705) (lf 14430101705)) (node (lf 1621357445350457416) (lf 9150593986731289870426) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3277145) (lf 8781505947684724785178) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548869) (lf 3309935) (lf 96768163708966) (lf 548869)) (node (lf 55528894275619) (lf 963853891597418520) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852041) (lf 7896071254737473241142) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177963) (lf 1053965466563592288) (lf 16175177963) (lf 16175177963))) (node (node (lf 614411) (lf 136347495137291) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 126450682773532) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 981902380672499858) (lf 1117002666804314170) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1728691) (lf 1103469879971020826) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 105562445086784) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 1117024657037197340) (lf 3959857203) (lf 3959857203)) (node (lf 136903761928345) (lf 8855464081656258527296) (lf 136903761928345) (lf 136903761928345)) (node (lf 3383707) (lf 16846143582) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 7084324427007554584600) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819284142) (lf 7896071253637961613364) (lf 12819284142) (lf 12819284142)) (node (lf 1859683) (lf 1035951066443415636) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 7010456383720266088468) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3219847) (lf 8781505956480817807402) (lf 1335443)) (node (lf 125906229502117) (lf 8855491081263790243864) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698537163) (lf 900819989488533558) (lf 14698537163) (lf 14698537163)) (node (lf 69826438324303) (lf 1117019159881777254) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385035) (lf 864790088797028363) (lf 385035) (lf 385035)) (node (lf 8707709974640019669132) (lf 963880277192015900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856315822102) (lf 1053962166686400570) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 16712130791) (lf 1130525562998865952) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447000599) (lf 125353654517844) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 8855301941074556616748) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126021967331868826) (lf 1117002666804412488) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293455) (lf 134704670638160) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 8855247886883911794712) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620096835744) (lf 963869282075836468) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 6778560549) (lf 128651317035092) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 118757188632596) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 1008889888743620632) (lf 122060286967896) (lf 10000343173)) (node (lf 127005875298467) (lf 864790088797028380) (lf 127005875298467) (lf 127005875298467)) (node (lf 129755929673868) (lf 9150566945342316298294) (lf 129755929673868) (lf 129755929673868)) (node (lf 1080995317645164718) (lf 1130525561388253192) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957261) (lf 864791193341919286) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 136347495596060) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603593) (lf 136347898544186) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105595) (lf 1130514568285077542) (lf 2105595) (lf 2105595))) (node (node (lf 18143619768341) (lf 1080983766665396314) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 8265105209906579554348) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364418639) (lf 1008916276150272072) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244315) (lf 104462731952136) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293657) (lf 1053925882802421784) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940559313576148996) (lf 8486484157588052852788) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 9150611998930776129622) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 7010483408616565243930) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 117653515763723) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 963870381587218460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716473473078771784) (lf 900825483422728250) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 679987) (lf 134700107169812) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 5637619723) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 1035951066443415580) (lf 11879702701) (lf 11879702701)) (node (lf 53332287234073) (lf 1080969471202066496) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018081) (lf 1130507971886301232) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954929289) (lf 136348771008632) (lf 88520954929289) (lf 88520954929289)) (node (lf 105565801316524) (lf 8043600170231632674868) (lf 105565801316524) (lf 105565801316524)) (node (lf 6510338081) (lf 981902372551442516) (lf 6510338081) (lf 6510338081)) (node (lf 3309863) (lf 6493974566855176880140) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 9150485864056349065240) (lf 2617548835) (lf 2617548835)) (node (lf 15503843523) (lf 9150666023434607001652) (lf 15503843523) (lf 15503843523)) (node (lf 61030076604459) (lf 8855473103149164445786) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 747685504442744864) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 11140726822) (lf 286731)) (node (lf 10773348923200854310916) (lf 8412724187497681911832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495625) (lf 8486367065097252634678) (lf 13490495625) (lf 13490495625)) (node (lf 16175177957) (lf 8855473108646722584676) (lf 16175177957) (lf 16175177957))) (node (node (lf 1663115) (lf 810742494416699403) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 900825483422728220) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973385237) (lf 123151745450042) (lf 5973385237) (lf 5973385237)) (node (lf 2007221) (lf 16845586458) (lf 2007221) (lf 2007221))) (node (node (lf 83418980732527781374738436) (lf 1008911878976176192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 810742496564248620) (lf 12282405043) (lf 12282405043)) (node (lf 1117012018962432152) (lf 9150639008433912496192) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3260681) (lf 138001460625470) (lf 3260681) (lf 3260681))) (node (node (lf 119857170497674) (lf 8486276976612030644248) (lf 119857170497674) (lf 119857170497674)) (node (lf 175926223028256) (lf 8486367063997741006900) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 123153758814292) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 7010483405318030360596) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3408255) (lf 8781505959779352690736) (lf 1089541)) (node (lf 56628540203047) (lf 1116976278928293912) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772377291) (lf 1026920777310175286) (lf 15772377291) (lf 15772377291)) (node (lf 110620845065368920025317422) (lf 1130485978969063432) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81605370723245044590002182) (lf 981883680853491723) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 1035937872303685660) (lf 3288719399) (lf 3288719399)) (node (lf 135804653084887) (lf 1035951066443415610) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781943) (lf 16845668388) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279848181766) (lf 128652189450324) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 8265042159511796252716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794715) (lf 8855401035659521736776) (lf 794715) (lf 794715)) (node (lf 3227925) (lf 138004682096720) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 7084369463003828371480) (lf 2080595991) (lf 2080595991)) (node (lf 1614019) (lf 1035926877187506228) (lf 1614019) (lf 1614019)) (node (lf 1099008066820260004) (lf 8412697199984778100822) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522881) (lf 7969849205141493235732) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 98959536390151) (lf 972881979022901310) (lf 11074117765)) (node (lf 11208532105) (lf 981883680853491740) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 1008906380545622070) (lf 6376005711) (lf 6376005711)) (node (lf 7584210993) (lf 1130496974353940492) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288604689) (lf 1008906378532012043) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 1026938369496236060) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 8265042170506912530496) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105581) (lf 1130525563401519142) (lf 2105581) (lf 2105581))) (node (node (lf 48930482233367) (lf 1026943867054456843) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107986125593821334) (lf 9150611975841031946284) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105785658223678075989245982) (lf 9150611991234194735176) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522845) (lf 130851011411976) (lf 3522845) (lf 3522845))) (node (node (lf 87046201075363972919820304) (lf 864774696976515096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543875) (lf 8412724202890844700724) (lf 15369543875) (lf 15369543875)) (node (lf 6913040457) (lf 1035945570495938646) (lf 6913040457) (lf 6913040457)) (node (lf 3342673) (lf 7010528444612839030810) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10268778629) (lf 123151744991243) (lf 10268778629) (lf 10268778629)) (node (lf 783720904639398026) (lf 1035927976698888220) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901350691461298454544) (lf 1026926274868150330) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007267) (lf 1130491477466808342) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 123154631229498) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 123153758814236) (lf 12953460909) (lf 12953460909)) (node (lf 103972048106303450790821912) (lf 8412679173491640680512) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17248821441) (lf 1103500667773452336) (lf 17248821441) (lf 17248821441))) (node (node (lf 119307817394325) (lf 864774695634042904) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356211759) (lf 8855256909476329340980) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288929) (lf 1053959967663112276) (lf 6510288929) (lf 6510288929)) (node (lf 3244331) (lf 93467883945996) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 1008889885857841176) (lf 11208532131) (lf 11208532131)) (node (lf 126457663258818) (lf 100061195747382) (lf 126457663258818) (lf 126457663258818)) (node (lf 1630361895557480490) (lf 9150666044325327929434) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391845) (lf 855771895499833376) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 7231979452087373643814) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 9150593950447406153752) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 864791192469504054) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 9150639028225121796196) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887580933094851559428) (lf 94563637493771) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 1008911876090232860) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 136347495596090) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1130534358689366042) (lf 8121147479) (lf 8121147479))) (node (node (lf 810731505810817156) (lf 1116998270033264704) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388627) (lf 819749695819005996) (lf 12282388627) (lf 12282388627)) (node (lf 6376087627) (lf 1116998269160849472) (lf 6376087627) (lf 6376087627)) (node (lf 3195149) (lf 1130534361105285182) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 810731499703140376) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744817) (lf 7896107282434980642868) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772475619) (lf 1117018059967332436) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 7969741118750436147220) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 107764890763326) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 981879282806915100) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8634058124478159274122) (lf 1116992771199762486) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090799) (lf 1130500272620437512) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433739) (lf 1026919680415924276) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 109959619084316) (lf 4228243499) (lf 4228243499)) (node (lf 14967038163) (lf 1080989262411497530) (lf 14967038163) (lf 14967038163)) (node (lf 8121147481) (lf 137999715794980) (lf 8121147481) (lf 8121147481))) (node (node (lf 118209782161559) (lf 136347495596039) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579116744491030) (lf 963864884029325356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 794653) (lf 8486484168583169130568) (lf 794653) (lf 794653)) (node (lf 3211543) (lf 1130534362850115672) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 8486322012608304431128) (lf 6375596055) (lf 6375596055)) (node (lf 1663171) (lf 98964502904884) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 981902374967394390) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 8781623037976501747732) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 100064886702108) (lf 8781650082664010203198) (lf 13221798021)) (node (lf 11812520100) (lf 1053941275965161500) (lf 11812520100) (lf 11812520100)) (node (lf 7449862223) (lf 9150611981338590085174) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837104) (lf 134699570298892) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805715085) (lf 1026920779927552054) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 1008926169741606940) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882073) (lf 9150485886046581620800) (lf 66526426882073) (lf 66526426882073)) (node (lf 1941693) (lf 1130507971483648042) (lf 1941693) (lf 1941693))) (node (node (lf 48929945329673) (lf 123154631475296) (lf 48929945329673) (lf 48929945329673)) (node (lf 1414164371814629418) (lf 8855491092258906521644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245099727) (lf 9150620998433449492552) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277089) (lf 7969876220142187741192) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454617) (lf 864774699795087384) (lf 123708011454617) (lf 123708011454617)) (node (lf 15369543813) (lf 1008905281033994292) (lf 15369543813) (lf 15369543813)) (node (lf 8121098341) (lf 8412724223781565628506) (lf 8121098341) (lf 8121098341)) (node (lf 3490135) (lf 118757591285786) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110511187435657) (lf 126450682527755) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053937981793255562) (lf 100064014286876) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107619411) (lf 1116998268757737530) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 16442900502) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 128652189450298) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 1117018059967332380) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930391) (lf 8855419045659984740416) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227907) (lf 16443228222) (lf 3227907) (lf 3227907))) (node (node (lf 7969714099905612644488) (lf 981868287690506264) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823350956063) (lf 981883680853540916) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025179297) (lf 1008926169741606996) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391789) (lf 118756651761676) (lf 3391789) (lf 3391789))) (node (node (lf 11476983971) (lf 1116976278525345816) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1026920777309962294) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 8634103170363527299168) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342697) (lf 8191327234213792120864) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 90117) (lf 3539307) (lf 7969849213937586257956) (lf 90117)) (node (lf 8338730055520019054755) (lf 8486466127796380549144) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 100064014319670) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 8855473106447699329120) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 106507) (lf 131948911755275) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 119852807700508) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1026930672914726970) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 1103500666028621846) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 9329164346) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 126452293746716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930377) (lf 1008911878103760960) (lf 136904298930377) (lf 136904298930377)) (node (lf 3449251) (lf 2056272) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 1116976278524887064) (lf 1269787) (lf 1269787)) (node (lf 12886466742) (lf 98964502691892) (lf 12886466742) (lf 12886466742)) (node (lf 1153045214564909216) (lf 1117012562409111636) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244337) (lf 82473304375316) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3506553) (lf 118758665027626) (lf 1204363)) (node (lf 12148056197) (lf 1026904286380720152) (lf 12148056197) (lf 12148056197)) (node (lf 12175328519692063694858) (lf 8412616117599299239990) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 69826572574823) (lf 9150639029324633423974) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11610988677) (lf 1116987274916986924) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486564) (lf 1116998268757737500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104422856315822162) (lf 117656200593466) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 7986798679) (lf 1130507970812559392) (lf 7986798679) (lf 7986798679))) (node (node (lf 98966248267908) (lf 119852807913483) (lf 98966248267908) (lf 98966248267908)) (node (lf 103915996995749) (lf 7379562415175108132908) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245066955) (lf 1035937872303784008) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 1130522267282505802) (lf 3211535) (lf 3211535))) (node (node (lf 2214830093) (lf 8264952076524132401176) (lf 2214830093) (lf 2214830093)) (node (lf 1153027620231151776) (lf 8855337974269622157364) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8634112179769926238370) (lf 126452293746772) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522875) (lf 104463537258516) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 83568521052171) (lf 130854635290686) (lf 4630683653)) (node (lf 12282355879) (lf 1116987273641295900) (lf 12282355879) (lf 12282355879)) (node (lf 15839346884) (lf 963870384271835190) (lf 15839346884) (lf 15839346884)) (node (lf 1080995317913796814) (lf 134699301863432) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1140957193) (lf 100059450884103) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 126450682986524) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061571222) (lf 128651317035066) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754200461528) (lf 16443031590) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 117659959230615) (lf 1026938369496236043) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015642841239) (lf 1080958476085788716) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034719) (lf 8486511190180933402696) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490073) (lf 87970057289736) (lf 3490073) (lf 3490073))) (node (node (lf 53328528777241) (lf 900803493190123544) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 963869284760207412) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1008923972731666518) (lf 16577847527) (lf 16577847527)) (node (lf 3244363) (lf 130851950936086) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 109960491499548) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 864791188308672540) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 9150666024534118629430) (lf 1958095) (lf 1958095)) (node (lf 974947) (lf 1103478675661520916) (lf 974947) (lf 974947))) (node (node (lf 792721505079361672) (lf 105557411708939) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11216124826914795126800) (lf 1117012562409111580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972287513) (lf 1026926274868314176) (lf 48933972287513) (lf 48933972287513)) (node (lf 1720444884563509310) (lf 1130534359763107882) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88520954929301) (lf 1117021359777448042) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953559221) (lf 7084369478396991160372) (lf 12953559221) (lf 12953559221)) (node (lf 122610177982670) (lf 9150666034429723279432) (lf 122610177982670) (lf 122610177982670)) (node (lf 3211559) (lf 84671790792716) (lf 3211559) (lf 3211559))) (node (node (lf 123158188531856) (lf 8412616101106624823320) (lf 123158188531856) (lf 123158188531856)) (node (lf 15503843529) (lf 8855473082258443518004) (lf 15503843529) (lf 15503843529)) (node (lf 1621361844068073544) (lf 1008926171754922074) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3342681) (lf 7969903251635556663322) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155655) (lf 3342703) (lf 104464745218086) (lf 155655)) (node (lf 55528894341157) (lf 8265123213309972791320) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416009) (lf 8043645207327418089526) (lf 5436416009) (lf 5436416009)) (node (lf 15906726117) (lf 9150666047623862812768) (lf 15906726117) (lf 15906726117))) (node (node (lf 1155211) (lf 136348770959388) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 131948912001052) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5704933445) (lf 109959619084346) (lf 5704933445) (lf 5704933445)) (node (lf 9224480056518695862450) (lf 1130491477735243802) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801155093) (lf 981890281211904064) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 131949851967516) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454570696) (lf 1026926276613275712) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178761) (lf 16443621486) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 7379472332187444281368) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 8043645206227906461748) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1053965465221333076) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 7969687075554907602964) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3416479) (lf 118759067680816) (lf 1597587)) (node (lf 125905692565637) (lf 9150638986443679940632) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772278987) (lf 963870381587464246) (lf 15772278987) (lf 15772278987)) (node (lf 69826438324271) (lf 9150666053121420951658) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647179) (lf 98961684070411) (lf 647179) (lf 647179)) (node (lf 8707709976289488437388) (lf 981894675969933340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610110882003) (lf 1080983764853276730) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130775) (lf 1130534359092019232) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447049751) (lf 126450682986507) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098981675319574692) (lf 9150449846254446313516) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1126021967331803290) (lf 109959619182664) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326223) (lf 138003205521488) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 9150395792063801491480) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 981883680853753908) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 1117024657037197396) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408193) (lf 122055723565076) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 1026904284635267083) (lf 130856380121176) (lf 11074084997)) (node (lf 127005875364007) (lf 900818886352863260) (lf 127005875364007) (lf 127005875364007)) (node (lf 15839297676) (lf 981884782781349942) (lf 15839297676) (lf 15839297676)) (node (lf 1076488969238724782) (lf 1130534357481406472) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731785) (lf 100061195714571) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 8456405020) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 900825484228100160) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056429) (lf 137999850012710) (lf 2056429) (lf 2056429))) (node (node (lf 13745439023113) (lf 1117012563684425818) (lf 13745439023113) (lf 13745439023113)) (node (lf 855784546461073558) (lf 9150548925446248644652) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825364418591) (lf 8486529204579442917448) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277083) (lf 107761266884616) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293649) (lf 1116976278525132824) (lf 53330676293649) (lf 53330676293649)) (node (lf 11953940565910847266820) (lf 8855419039062914973748) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1108016365720846502) (lf 1026938371241181270) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244369) (lf 7969714100451206758426) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205143286557491204) (lf 119852807454727) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 981884780365135900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502259728) (lf 105558753935418) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1666396739890462770) (lf 137998642053140) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5570207763) (lf 9328820282) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 1053965465221333020) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769369) (lf 1116998268757901376) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018049) (lf 1130514568956166192) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307817394327) (lf 810731499300290584) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564735) (lf 8264961099116549947444) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1008923970718318676) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 7010483400919983849484) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 900803496814116888) (lf 2885984291) (lf 2885984291)) (node (lf 15503909059) (lf 1080962875072053300) (lf 15503909059) (lf 15503909059)) (node (lf 1630363545429098570) (lf 1035947769519194202) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3318163) (lf 104464342564896) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 118758396592166) (lf 286739)) (node (lf 10773348927598900822020) (lf 8486511163792654336024) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564270217) (lf 8633941017687197483062) (lf 14564270217) (lf 14564270217)) (node (lf 1974509) (lf 9150621013826612281444) (lf 1974509) (lf 1974509))) (node (node (lf 1155085) (lf 819749693805658123) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 105558753935388) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933972254741) (lf 125351037141050) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 1130507970409906202) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 1053947875249963072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170915) (lf 8412526040109193527340) (lf 12148170915) (lf 12148170915)) (node (lf 9150593986187843141784) (lf 1053947874377547840) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293449) (lf 1130522266477199422) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236565) (lf 9150359763266782461976) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 8855301945472603127860) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772459235) (lf 1035953265466703956) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 7969714097152671875092) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3441023) (lf 972874282441506864) (lf 872488965)) (node (lf 10846928735012479320070) (lf 819749693805658140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206509461699) (lf 1035927976699134006) (lf 129206509461699) (lf 129206509461699)) (node (lf 110621361578709332299202606) (lf 1130488177992351752) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187979) (lf 981883684142137396) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 1053952271081603100) (lf 4228259887) (lf 4228259887)) (node (lf 122610110881943) (lf 1117015860944044090) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577650871) (lf 1130507971080994852) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 131948912214023) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098981675319459988) (lf 8486403088396713525292) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 745557) (lf 9150548940839411433544) (lf 745557) (lf 745557)) (node (lf 3277077) (lf 1103503968992739416) (lf 3277077) (lf 3277077))) (node (node (lf 4228112411) (lf 819738700702728216) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1053941275965423668) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 8486484176279750525014) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3547567) (lf 8781505944386189901844) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 98959536390155) (lf 999903577189777470) (lf 13221601413)) (node (lf 11879637129) (lf 1008905279020367900) (lf 11879637129) (lf 11879637129)) (node (lf 7449747535) (lf 8486529194683838267446) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 16442818572) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 1008906381418037302) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 1035945568885194780) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 8412616123096857378880) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105533) (lf 1130534359494672422) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346057) (lf 1053965467436007520) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220062870) (lf 1026915281496997932) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025195735) (lf 1026930674659786824) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178785) (lf 7969849198544423469064) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919787536) (lf 8412580072309605793816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369576645) (lf 8486511179185817124916) (lf 15369576645) (lf 15369576645)) (node (lf 8121098343) (lf 9150666042126304673878) (lf 8121098343) (lf 8121098343)) (node (lf 3391829) (lf 7969759136447480545306) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110511187370117) (lf 123154631229468) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 1053942375476805660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716473473078722576) (lf 1035933474257109050) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2007251) (lf 1130494776001740822) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 125351036928007) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 1035953265466703900) (lf 11879686289) (lf 11879686289)) (node (lf 103972048137830297584074776) (lf 963875881829974080) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1157561459784024256) (lf 1130522265537675312) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 119307280490633) (lf 900803493189877784) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356211743) (lf 864790088797077556) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510223393) (lf 1080981565829988436) (lf 6510223393) (lf 6510223393)) (node (lf 3260715) (lf 7010528436916257636364) (lf 3260715) (lf 3260715))) (node (node (lf 11476967587) (lf 1026904284635758616) (lf 11476967587) (lf 11476967587)) (node (lf 126458200129730) (lf 963870381587251254) (lf 126458200129730) (lf 126458200129730)) (node (lf 13355938164155175485482) (lf 1080983765792981082) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457381) (lf 7969849211738563002400) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 7969849215037097885734) (lf 1138821)) (node (lf 99517413499043) (lf 1008889887871205400) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979639883) (lf 900819986669961270) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941677) (lf 1053967665586847844) (lf 1941677) (lf 1941677))) (node (node (lf 9887652990688889487364) (lf 94567328809004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 1026926274868150300) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775721043) (lf 8456405050) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121147447) (lf 1130494776672829472) (lf 8121147447) (lf 8121147447))) (node (node (lf 83572884127876) (lf 105562445430848) (lf 83572884127876) (lf 83572884127876)) (node (lf 1482805) (lf 8412535047308448284716) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 963880277192114248) (lf 6376087579) (lf 6376087579)) (node (lf 3244301) (lf 134703328395332) (lf 3244301) (lf 3244301))) (node (node (lf 1946378261) (lf 7379508360984463310872) (lf 1946378261) (lf 1946378261)) (node (lf 106115557105825) (lf 8043681235024925491252) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 125352782102612) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 93468420816916) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 83564762955787) (lf 111063425695806) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1008900880973791260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906463941) (lf 100064014532662) (lf 15906463941) (lf 15906463941)) (node (lf 132507192058063) (lf 16442785800) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695883) (lf 1035926879670681652) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 117653516222492) (lf 7449468971) (lf 7449468971)) (node (lf 14430134423) (lf 125352782102586) (lf 14430134423) (lf 14430134423)) (node (lf 206716307161176) (lf 1130525563267301412) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118209782145171) (lf 136347495596043) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578662) (lf 981879282807242796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 696349) (lf 8855419050058031251528) (lf 696349) (lf 696349)) (node (lf 3227927) (lf 1130534363252768862) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 8855256894083166552088) (lf 6375858207) (lf 6375858207)) (node (lf 1728707) (lf 8043744285419708792884) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 8412724221582542372950) (lf 7449927719) (lf 7449927719)) (node (lf 3260741) (lf 87970996813846) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7231862348606289805445) (lf 3892543499) (lf 972885277557784644) (lf 7231862348606289805445)) (node (lf 96768164659336) (lf 1080962874132037660) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695947) (lf 1026920779055136822) (lf 1695947) (lf 1695947)) (node (lf 132507124990128) (lf 137998105182220) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456909) (lf 1053942377691824182) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446959) (lf 1026940568519524380) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287332425) (lf 900825487046672448) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058959936815292) (lf 1130514568553513002) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 48930482233353) (lf 1080989262411497479) (lf 48930482233353) (lf 48930482233353)) (node (lf 1414164371814629402) (lf 9150638997438796218412) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708973774) (lf 1035937873914544200) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178789) (lf 972852292208951304) (lf 3178789) (lf 3178789))) (node (node (lf 123708011454609) (lf 900803493995544600) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026930679425286276) (lf 8486529193584326639668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584129097) (lf 8486511200076538052698) (lf 7584129097) (lf 7584129097)) (node (lf 3178841) (lf 7453340374375221149722) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13490069641) (lf 126453166161948) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 105557411708956) (lf 1417261) (lf 1417261)) (node (lf 5839151171) (lf 105561572507706) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 16845553686) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 131948912001035) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 125352782102556) (lf 12953460881) (lf 12953460881)) (node (lf 123709622509721) (lf 981890280339488832) (lf 123709622509721) (lf 123709622509721)) (node (lf 3252619) (lf 16845881406) (lf 3252619) (lf 3252619))) (node (node (lf 972865490711134356) (lf 1026904284635299864) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823216705591) (lf 1008905279020417076) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490593) (lf 1026940568519524436) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440941) (lf 130851279847436) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 83571340115992) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 1035927976698921014) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962027) (lf 8855464099248444571744) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359083) (lf 91270471270436) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 8781505953182282924068) (lf 155653)) (node (lf 1351717) (lf 8855401009271242670104) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 7379562420672666271798) (lf 4899512329) (lf 4899512329)) (node (lf 9224435015574619766954) (lf 1035951068054077536) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 221195) (lf 131950724382748) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 123151745237020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569923) (lf 1035937872303685690) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 1130525562327777302) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 900825483422728199) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1080992560946429980) (lf 1466419) (lf 1466419)) (node (lf 123709622395033) (lf 8486529200181396406336) (lf 123709622395033) (lf 123709622395033)) (node (lf 3514795) (lf 16443441240) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 83571339657240) (lf 50031738724379) (lf 50031738724379)) (node (lf 12886466734) (lf 7379562419573154644020) (lf 12886466734) (lf 12886466734)) (node (lf 140752589668512) (lf 119855223881812) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309873) (lf 7969669061156398088212) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3539321) (lf 130853293113386) (lf 1335435)) (node (lf 15369412773) (lf 8855473066865280729112) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 8486403093894271664182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574767) (lf 9150666050922397696102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 774698310208405636) (lf 819754091852234763) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 105561572507676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151126) (lf 1008926169741606970) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 1130514567882424352) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 119856096297044) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 864785692092792876) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610245001371) (lf 1053952271081701448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 1130525565817438282) (lf 3244303) (lf 3244303))) (node (node (lf 1946329101) (lf 8412526029114077249560) (lf 1946329101) (lf 1946329101)) (node (lf 9445602264933595480224) (lf 9150485879449511854132) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 1080992560946430036) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 107762072190996) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 83572212531224) (lf 13153992772) (lf 4630814725)) (node (lf 15503581351) (lf 819754091852234780) (lf 15503581351) (lf 15503581351)) (node (lf 13557596300) (lf 8265123229802647207990) (lf 13557596300) (lf 13557596300)) (node (lf 1080995317913796782) (lf 137997836746760) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2214731789) (lf 100059450884107) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 128649974677532) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 1117024657037197370) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 16845684774) (lf 2056427) (lf 2056427))) (node (node (lf 117659959222418) (lf 1008926172627337306) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015642742935) (lf 1116987273641623596) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 8855446071655795523656) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 720650712538939400) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293661) (lf 83568521330712) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 8265123228703135580212) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 8486529212276024311894) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342667) (lf 6493974574551758274586) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9739988966106397196292) (lf 5637373963) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 900819985864507420) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 1080963974583681078) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 16442884116) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 105562444922938) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678096) (lf 119855223881756) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426865689) (lf 1035933474257272896) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884026638398) (lf 16443113520) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84122774184073) (lf 128652189614186) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 7379517383576880857140) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1080973870188331080) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7010456379322219577356) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453030032) (lf 8486403077401597247512) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503909065) (lf 9150620987438333214772) (lf 15503909065) (lf 15503909065)) (node (lf 1621361844068057160) (lf 1026940570264436826) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 3211615) (lf 8781623041275036631066) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286727) (lf 3482023) (lf 107763280150566) (lf 286727)) (node (lf 55528894275589) (lf 8855419023669752184856) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973286921) (lf 8265006136212335362102) (lf 5973286921) (lf 5973286921)) (node (lf 1941739) (lf 1080987064327864416) (lf 1941739) (lf 1941739))) (node (node (lf 1269899) (lf 8455946251) (lf 1269899) (lf 1269899)) (node (lf 1351106279510409228) (lf 136347495383068) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5704933397) (lf 117653516222522) (lf 5704933397) (lf 5704933397)) (node (lf 2040053) (lf 1130494776270176282) (lf 2040053) (lf 2040053))) (node (node (lf 46732801187861) (lf 1008911876090232839) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 136347898544156) (lf 3691405347) (lf 3691405347)) (node (lf 1008925627905540248) (lf 8855473088855513284672) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 16846274670) (lf 3211529) (lf 3211529))) (node (node (lf 10403070090) (lf 774702704428941336) (lf 10403070090) (lf 10403070090)) (node (lf 35738356162593) (lf 8265006135112823734324) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 1080987063388209236) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 6493974571253223391252) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3359103) (lf 130853695766576) (lf 1597603)) (node (lf 8412526040113556504708) (lf 9150666008041444212760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698504387) (lf 981884780365381686) (lf 14698504387) (lf 14698504387)) (node (lf 69826438291535) (lf 1117021358905032810) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647199) (lf 98965375320116) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 1008916274136809500) (lf 1433647) (lf 1433647)) (node (lf 14564384979) (lf 119855223881786) (lf 14564384979) (lf 14564384979)) (node (lf 16712130743) (lf 1130496975964553252) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 126453166162004) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098981675319574676) (lf 900814489111822380) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1126020317460381850) (lf 8265105225299742343240) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178773) (lf 138003608223824) (lf 3178773) (lf 3178773))) (node (node (lf 4228128799) (lf 810731504266543128) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 1008905279020630068) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 131949851967572) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 130851816718356) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 94560953008139) (lf 130856782774366) (lf 13221568645)) (node (lf 1035927981531652258) (lf 98961684070428) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 8412724203990356328502) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1103466580496564236) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 100064886947894) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 981902372551442460) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603545) (lf 7896107289032050409536) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056381) (lf 1103500667102363686) (lf 2056381) (lf 2056381))) (node (node (lf 48929945346069) (lf 119856096591962) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974220161190) (lf 981879285223211052) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 105784551419033653416149022) (lf 8634103157169387765832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326235) (lf 9127460872) (lf 3326235) (lf 3326235))) (node (node (lf 87045020344130017658339344) (lf 83571339903000) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13490495683) (lf 9150566944242804670516) (lf 13490495683) (lf 13490495683)) (node (lf 7584145509) (lf 8855473100950141190230) (lf 7584145509) (lf 7584145509)) (node (lf 3260753) (lf 91269800181786) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9740205143287027277830) (lf 119852807454731) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 1008906378532012060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716465226540187664) (lf 963875879145439290) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023669) (lf 1103512760522489876) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 119852807700491) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 1080987063388209180) (lf 16174686383) (lf 16174686383)) (node (lf 66526426767385) (lf 105561572671552) (lf 66526426767385) (lf 66526426767385)) (node (lf 17248952545) (lf 134701986218032) (lf 17248952545) (lf 17248952545))) (node (node (lf 119307280507017) (lf 819738698689249304) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738356244535) (lf 8412535051706494795828) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 1026938369496236116) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 7969714092754625363980) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 963853888913047576) (lf 2886000675) (lf 2886000675)) (node (lf 15503909071) (lf 864791188308705334) (lf 15503909071) (lf 15503909071)) (node (lf 1630363545429098538) (lf 8855491117547673960538) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342687) (lf 118757993938976) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 122056931524646) (lf 548883)) (node (lf 11611185315) (lf 8634085116382599184408) (lf 11611185315) (lf 11611185315)) (node (lf 119310502109321) (lf 8855301946572114755638) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177901) (lf 1035953267077333092) (lf 16175177901) (lf 16175177901))) (node (node (lf 24740152582149) (lf 94561892663307) (lf 24740152582149) (lf 24740152582149)) (node (lf 95119232770189) (lf 963875879145439260) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704818709) (lf 126450682986554) (lf 5704818709) (lf 5704818709)) (node (lf 8523817079) (lf 1130514567479771162) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516071190675) (lf 1080969471201902603) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 8486313016404165951532) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454455960) (lf 9150666030031676768320) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326217) (lf 1130525565012131902) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236557) (lf 774702707247513624) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421873) (lf 9150449850652492824628) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789635) (lf 1053967664244621396) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 90169885884436) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 8191327243009885143088) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 900814488306286620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 1053942375477051446) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090855) (lf 1130494775062216712) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433745) (lf 1026919677798285319) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1080973869248479260) (lf 7449485359) (lf 7449485359)) (node (lf 16577667287) (lf 123153758814266) (lf 16577667287) (lf 16577667287)) (node (lf 1117028512710705334) (lf 1130514568150859812) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 100615582834835) (lf 131948912214027) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 8633977040986658373676) (lf 1499191) (lf 1499191)) (node (lf 745501) (lf 963880279876485192) (lf 745501) (lf 745501)) (node (lf 3326229) (lf 1130525566756962392) (lf 3326229) (lf 3326229))) (node (node (lf 6375596059) (lf 7896026202248525037592) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1080962874132299828) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 8855419057754612645974) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178821) (lf 7969903248337021779988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 98965375057948) (lf 8191327250706466537534) (lf 11074183301)) (node (lf 11879620745) (lf 1026919677798285340) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 8634103147273783115830) (lf 6375989323) (lf 6375989323)) (node (lf 7583965233) (lf 16845471756) (lf 7583965233) (lf 7583965233))) (node (node (lf 5436219409) (lf 1026920777309929479) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 1080981565829988380) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882121) (lf 8486403099391829803072) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007277) (lf 1130500274902138922) (lf 2007277) (lf 2007277))) (node (node (lf 18143619751945) (lf 1080987063388209163) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 8855473077860397006892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 8634112164368642523208) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 8781505937789120135176) (lf 3211553) (lf 3211553))) (node (node (lf 106113677861009) (lf 8633941001194523066392) (lf 106113677861009) (lf 106113677861009)) (node (lf 13490495621) (lf 8855446060660679245876) (lf 13490495621) (lf 13490495621)) (node (lf 7584145481) (lf 1080981566769725526) (lf 7584145481) (lf 7584145481)) (node (lf 3359063) (lf 8781415875692177211418) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13490004101) (lf 125351036682251) (lf 13490004101) (lf 13490004101)) (node (lf 1053937981860438154) (lf 1080963973643681820) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1728595) (lf 1053947873035026490) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 1130496975025029142) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 125351036928011) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 1053967664244621340) (lf 16174686381) (lf 16174686381)) (node (lf 103972048137830297449857048) (lf 8265123235300205346880) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3187075) (lf 1130525564072607792) (lf 3187075) (lf 3187075))) (node (node (lf 119307817394313) (lf 83568521084952) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956087) (lf 900818886352912436) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287299617) (lf 1117010363385823316) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326251) (lf 8781415867995595816972) (lf 3326251) (lf 3326251))) (node (node (lf 12013838499) (lf 1035911484024717336) (lf 12013838499) (lf 12013838499)) (node (lf 126458200178888) (lf 981884780365168694) (lf 126458200178888) (lf 126458200178888)) (node (lf 131407546245347) (lf 1117012562812010586) (lf 131407546245347) (lf 131407546245347)) (node (lf 3539301) (lf 8191210140623480274976) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 8781505954281794551846) (lf 1204357)) (node (lf 12148121765) (lf 8486529178191163850776) (lf 12148121765) (lf 12148121765)) (node (lf 58829979607107) (lf 7896107283534492270646) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 9150666049822886068324) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997286160605194) (lf 981879286095626284) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 103915460010125) (lf 1035933474257109020) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106587159) (lf 981902372551442490) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800679) (lf 1130496975696117792) (lf 8523800679) (lf 8523800679))) (node (node (lf 98966248267922) (lf 109960491597896) (lf 98966248267922) (lf 98966248267922)) (node (lf 169328347856932) (lf 8855256905078282829868) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107586635) (lf 981894675970031688) (lf 6107586635) (lf 6107586635)) (node (lf 3260685) (lf 1130534361507938372) (lf 3260685) (lf 3260685))) (node (node (lf 1946378253) (lf 810731501447970840) (lf 1946378253) (lf 1946378253)) (node (lf 141300197630113) (lf 8265042163909842763828) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 1053968763756265556) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 7010528441314304147476) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 83572212072472) (lf 12751339582) (lf 2483134469)) (node (lf 11745419427) (lf 1026915279751708700) (lf 11745419427) (lf 11745419427)) (node (lf 13624713357) (lf 8412679167994082541622) (lf 13624713357) (lf 13624713357)) (node (lf 132507192058031) (lf 16845438984) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695919) (lf 1080962874132037643) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 119852807913500) (lf 4228243495) (lf 4228243495)) (node (lf 16577716439) (lf 1080990361923141690) (lf 16577716439) (lf 16577716439)) (node (lf 1153058410315284696) (lf 1130534359360454692) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 100065759912082) (lf 136348770959444) (lf 100065759912082) (lf 100065759912082)) (node (lf 11437512784544503578646) (lf 1008900880974118956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 9150566955237920948296) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 81372987424776) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 9150404799263056248856) (lf 1318945) (lf 1318945)) (node (lf 1859779) (lf 8265105214304626065460) (lf 1859779) (lf 1859779)) (node (lf 16040911075) (lf 8486511197877514797142) (lf 16040911075) (lf 16040911075)) (node (lf 3342661) (lf 91269531746326) (lf 3342661) (lf 3342661)))) (node (node (node (lf 73735) (lf 9328607260) (lf 8191327254005001420868) (lf 73735)) (node (lf 11141415048) (lf 1116991671687872540) (lf 11141415048) (lf 11141415048)) (node (lf 14966972619) (lf 8855473083357955145782) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731837104) (lf 1130525561656688652) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805715081) (lf 1080963973643681803) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 1035947767908483100) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769429) (lf 963875879145603136) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 138000118448170) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10330573015638421454868) (lf 1080989262411497483) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1414164371814563866) (lf 9150666019036560490540) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123160269373654) (lf 8855491107652069310536) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195173) (lf 81373255860236) (lf 3195173) (lf 3195173))) (node (node (lf 105563922038928) (lf 7896107267041817853976) (lf 105563922038928) (lf 105563922038928)) (node (lf 14430052547) (lf 8855464075059188760628) (lf 14430052547) (lf 14430052547)) (node (lf 8121000009) (lf 8634085152666482901082) (lf 8121000009) (lf 8121000009)) (node (lf 3211609) (lf 7969849208440028119066) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13490135177) (lf 128649974218763) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131685) (lf 109955995090972) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151123) (lf 109956800512058) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 1130507970141470742) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 131950724382778) (lf 14161207443) (lf 14161207443)) (node (lf 16174817457) (lf 1053968763756265500) (lf 16174817457) (lf 16174817457)) (node (lf 136903762043081) (lf 8412724209487914467392) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260675) (lf 16443277380) (lf 3260675) (lf 3260675))) (node (node (lf 972861642219094152) (lf 1035911484024258584) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 96111964126363120197550110) (lf 1026919677798334516) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345441441) (lf 1035947767908483156) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457325) (lf 7231979437793722482700) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 8043744270026546003992) (lf 15235080355) (lf 15235080355)) (node (lf 5436416069) (lf 1053942375476838454) (lf 5436416069) (lf 5436416069)) (node (lf 131407411765419) (lf 9150612004428334268512) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391851) (lf 93469494558756) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 93469628776486) (lf 286725)) (node (lf 29140078338083) (lf 9150548914451132366872) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973352521) (lf 864791189650931766) (lf 5973352521) (lf 5973352521)) (node (lf 9224444022773874507946) (lf 8855491120846208843872) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 352267) (lf 136347495137287) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 125351036928028) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 1080973869248479290) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 1130534358420930582) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 105558753935371) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 1117021358502264860) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930329) (lf 8634103152771341254720) (lf 136904298930329) (lf 136904298930329)) (node (lf 3547567) (lf 16443490398) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 6715389545532692463640) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550638) (lf 864790090139303988) (lf 105565935550638) (lf 105565935550638)) (node (lf 140752589619360) (lf 1026943867054456916) (lf 140752589619360) (lf 140752589619360)) (node (lf 3326257) (lf 84672327663636) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597579) (lf 3187075) (lf 7231979454286396899370) (lf 1597579)) (node (lf 15369281669) (lf 9150620972045170425880) (lf 15369281669) (lf 15369281669)) (node (lf 13893198019) (lf 9150485880549023481910) (lf 13893198019) (lf 13893198019)) (node (lf 69826438324327) (lf 1080990362862747750) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 139275) (lf 98959939239947) (lf 139275) (lf 139275)) (node (lf 8707709976289488486540) (lf 109956800512028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104419557713788950) (lf 1035947767908483130) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986667575) (lf 137999447359520) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238247673875) (lf 125351037141003) (lf 30238247673875) (lf 30238247673875)) (node (lf 99517816152213) (lf 8412580083304722071596) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331868874) (lf 1080973869248577608) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260687) (lf 1130534361910591562) (lf 3260687) (lf 3260687))) (node (node (lf 10477894764999764770828) (lf 8486313005409049673752) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027620231053472) (lf 900818889976905780) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6778806309) (lf 1117021358502264916) (lf 6778806309) (lf 6778806309)) (node (lf 3350935) (lf 9932767252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 981868290979348504) (lf 15972810832) (lf 9463472261)) (node (lf 15503646887) (lf 98959939239964) (lf 15503646887) (lf 15503646887)) (node (lf 15839346828) (lf 8634058111277509328950) (lf 15839346828) (lf 15839346828)) (node (lf 1080995317913600174) (lf 1130522262853320712) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 3288473613) (lf 100064886734902) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 131948912214044) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348821) (lf 131949851967546) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056411) (lf 1130507971215212582) (lf 2056411) (lf 2056411))) (node (node (lf 1253401) (lf 1053962168901124186) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 94566456393772) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 9150593976835685220424) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 91268592222216) (lf 3195163) (lf 3195163))) (node (node (lf 35736342700049) (lf 1026904284635545624) (lf 35736342700049) (lf 35736342700049)) (node (lf 11953868501719538221060) (lf 8412697181293080428596) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911015) (lf 8855464093750886432854) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 87971265249306) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760533807327459983364) (lf 9328820252) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 100061195714588) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 1116992771602710582) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 16845537300) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 109960491499578) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333661712) (lf 1026943867054456860) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526963769417) (lf 1053947873035190336) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018097) (lf 16845766704) (lf 17249018097) (lf 17249018097))) (node (node (lf 119307280507029) (lf 1117024658312331376) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058221) (lf 819754093865517108) (lf 12685058221) (lf 12685058221)) (node (lf 6510338137) (lf 1117002667207360584) (lf 6510338137) (lf 6510338137)) (node (lf 3260711) (lf 7969687071156861091852) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 8855337958876459368472) (lf 1335331) (lf 1335331)) (node (lf 14430101699) (lf 1035926878798266420) (lf 14430101699) (lf 14430101699)) (node (lf 1925227) (lf 8634112174264247173210) (lf 1925227) (lf 1925227)) (node (lf 3244383) (lf 91270202834976) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548871) (lf 3359091) (lf 111061815083046) (lf 548871)) (node (lf 10773132750418740527108) (lf 981868290106933272) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564270277) (lf 8412580088802280210486) (lf 14564270277) (lf 14564270277)) (node (lf 15906726061) (lf 1117015861346893920) (lf 15906726061) (lf 15906726061))) (node (node (lf 1400971) (lf 9329164316) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 8456192028) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973385285) (lf 119852807913530) (lf 5973385285) (lf 5973385285)) (node (lf 2007269) (lf 1130496975293464602) (lf 2007269) (lf 2007269))) (node (node (lf 83417800140907063963435012) (lf 1008911876090232843) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405331) (lf 7379508371979579588652) (lf 3691405331) (lf 3691405331)) (node (lf 1117015867454570648) (lf 1035933475868033088) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227913) (lf 1130514569895690302) (lf 3227913) (lf 3227913))) (node (node (lf 14631002250) (lf 7895981166252251250712) (lf 14631002250) (lf 14631002250)) (node (lf 175926223028272) (lf 8412580087702768582708) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1117015860944044116) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 87970862596116) (lf 3473717) (lf 3473717)))) (node (node (node (lf 873787397950750852) (lf 3383707) (lf 7969849220534656024624) (lf 873787397950750852)) (node (lf 1368103) (lf 1080947481909264408) (lf 1368103) (lf 1368103)) (node (lf 15772246211) (lf 1008906378532257846) (lf 15772246211) (lf 15772246211)) (node (lf 69826438291503) (lf 1117024657439916144) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647215) (lf 963869282075574283) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 1026930672914726940) (lf 3288719403) (lf 3288719403)) (node (lf 14967054551) (lf 1026943867054456890) (lf 14967054551) (lf 14967054551)) (node (lf 16577781975) (lf 16443015204) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517438318590189256710) (lf 128649974677515) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098977826827436180) (lf 7896107278036934131756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956382669815962) (lf 8412679177889687191624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 134706147213392) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 819738698957897752) (lf 6375612447) (lf 6375612447)) (node (lf 5570650179) (lf 1026919677798547508) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820260036) (lf 136347898544212) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473729) (lf 855765298430066708) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 94567328481308) (lf 7969876249829001691198) (lf 10000375941)) (node (lf 11879637157) (lf 963869282075574300) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 9150593966940080570422) (lf 5436465227) (lf 5436465227)) (node (lf 7584211025) (lf 1103469879031496716) (lf 7584211025) (lf 7584211025))) (node (node (lf 5435957257) (lf 981884783653765174) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 1008923970718318620) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 8043681241621995257920) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105589) (lf 1130522264866586662) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768329) (lf 1026943867054456839) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 8855464070661142249516) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 105785658228184424664121374) (lf 8855464086054305038408) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440925) (lf 118756383326216) (lf 3440925) (lf 3440925))) (node (node (lf 87046200935750735069642768) (lf 7379562404179991855128) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907571876035) (lf 981883683269722164) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121016421) (lf 9150621006130030886998) (lf 8121016421) (lf 8121016421)) (node (lf 3293521) (lf 93468823470106) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9731907717) (lf 119856096296988) (lf 9731907717) (lf 9731907717)) (node (lf 129204361715875) (lf 1026920777309929500) (lf 129204361715875) (lf 129204361715875)) (node (lf 12396716473473078771728) (lf 981890277923356730) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056437) (lf 1130488178931875862) (lf 2056437) (lf 2056437))) (node (node (lf 5570224147) (lf 119856096297018) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607919) (lf 1117015860944044060) (lf 132504104607919) (lf 132504104607919)) (node (lf 103971162662587912732344344) (lf 8043744292016778559552) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17248952513) (lf 138000521101360) (lf 17248952513) (lf 17248952513))) (node (node (lf 88520954912905) (lf 83566776254488) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956091) (lf 8486322028001467220020) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332689952801) (lf 1035945568885194836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 91268860657676) (lf 3195179) (lf 3195179))) (node (node (lf 3422871587) (lf 981868287690965016) (lf 3422871587) (lf 3422871587)) (node (lf 117661570236610) (lf 900819985864540214) (lf 117661570236610) (lf 117661570236610)) (node (lf 1630363545428901930) (lf 1053962168028708954) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3514795) (lf 130852622024736) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3539315) (lf 130853024677926) (lf 548899)) (node (lf 12148056227) (lf 8855446045267516456984) (lf 12148056227) (lf 12148056227)) (node (lf 118760746287240) (lf 9150449851752004452406) (lf 118760746287240) (lf 118760746287240)) (node (lf 1941733) (lf 8855491123045232099428) (lf 1941733) (lf 1941733))) (node (node (lf 80999653353768227677749252) (lf 900814488306286599) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 981890277923356700) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544182333624451366932) (lf 131948912214074) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147495) (lf 1130525562596212762) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516071190661) (lf 1080969473014235200) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388643) (lf 7379517379178834346028) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 1080969472141819968) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 1103512763341062206) (lf 3178765) (lf 3178765))) (node (node (lf 2214830107) (lf 6715425574329711493144) (lf 2214830107) (lf 2214830107)) (node (lf 106115691323553) (lf 900818887158333492) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 1080989262411497556) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 91269397528596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 8781623053369664536624) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 94563637493788) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314768067) (lf 1080963973643927606) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090831) (lf 1130496974085505032) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695889) (lf 1026919677798285323) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1117002666804314140) (lf 3154468903) (lf 3154468903)) (node (lf 14564384919) (lf 1053967664244621370) (lf 14564384919) (lf 14564384919)) (node (lf 2039929) (lf 134701180911652) (lf 2039929) (lf 2039929))) (node (node (lf 118207768879251) (lf 131950724382804) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 900814491930394668) (lf 34638307581975) (lf 34638307581975)) (node (lf 794709) (lf 8412697192288196706376) (lf 794709) (lf 794709)) (node (lf 3162391) (lf 1103512765085892696) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 8412535036313332006936) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 1116991671688134708) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 9150566962934502342742) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195205) (lf 972858889278717972) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 100059182235659) (lf 8781623061066245931070) (lf 13221666949)) (node (lf 96768164659336) (lf 1035926877187244060) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731147) (lf 8855464076158700388406) (lf 7449731147) (lf 7449731147)) (node (lf 140753663541484) (lf 1130507969470382092) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731940489) (lf 1026920777309929483) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 1117010363385823260) (lf 1450033) (lf 1450033)) (node (lf 48934106505241) (lf 8633977051981774651456) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007229) (lf 16845717546) (lf 2007229) (lf 2007229))) (node (node (lf 48930482233365) (lf 1080987065200279648) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638576050203) (lf 9150620983040286703660) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 8855473093253559795784) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244321) (lf 882780299124572168) (lf 3244321) (lf 3244321))) (node (node (lf 123705863905425) (lf 8855301930079440338968) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907571875973) (lf 9150593965840568942644) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121016393) (lf 1117010363788755030) (lf 8121016393) (lf 8121016393)) (node (lf 3408215) (lf 104463939911706) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10268844169) (lf 125353654517788) (lf 10268844169) (lf 10268844169)) (node (lf 1053936882281627786) (lf 1116992771199516700) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5839167571) (lf 1080969471201902650) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 1130500273559961622) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 128649974464523) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 1080989262411497500) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622509769) (lf 8412697187890150195264) (lf 123709622509769) (lf 123709622509769)) (node (lf 3219847) (lf 1130534360165761072) (lf 3219847) (lf 3219847))) (node (node (lf 720660063086346376) (lf 963853888912588824) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956079) (lf 98961684119604) (lf 69823350956079) (lf 69823350956079)) (node (lf 141302345490649) (lf 117656200593492) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375405) (lf 104463000387596) (lf 3375405) (lf 3375405))) (node (node (lf 15235063971) (lf 1080947480969510936) (lf 15235063971) (lf 15235063971)) (node (lf 126458200178882) (lf 1008906378532044854) (lf 126458200178882) (lf 126458200178882)) (node (lf 131407546245323) (lf 8486529217773582450784) (lf 131407546245323) (lf 131407546245323)) (node (lf 3228009) (lf 8781505950983259668512) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 96768432144426) (lf 1335429)) (node (lf 11611185285) (lf 8855464059666025971736) (lf 11611185285) (lf 11611185285)) (node (lf 12175256455500754599946) (lf 8043681236124437119030) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856929895) (lf 1080989263351119972) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940485) (lf 1026915279751708683) (lf 9731940485) (lf 9731940485)) (node (lf 130303739076749) (lf 1053947873035026460) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 1026938369496236090) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 16442982432) (lf 8523800663) (lf 8523800663))) (node (node (lf 810731505810817156) (lf 963880277192015879) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347856916) (lf 981879282807029804) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107521051) (lf 1008916274136907848) (lf 6107521051) (lf 6107521051)) (node (lf 3326221) (lf 138002265931850) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 7896017195049270280216) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305052832) (lf 8412616116499787612212) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772442819) (lf 1080990361923141716) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 96766955749396) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 810731505138958360) (lf 118760007204926) (lf 4630618117)) (node (lf 12282290339) (lf 1035922479140667420) (lf 12282290339) (lf 12282290339)) (node (lf 15906463885) (lf 8855401025763917086774) (lf 15906463885) (lf 15906463885)) (node (lf 131407411994831) (lf 1130507969201946632) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 113261375783050) (lf 1116991672963498036) (lf 113261375783050) (lf 113261375783050)) (node (lf 7449468967) (lf 123151745450012) (lf 7449468967) (lf 7449468967)) (node (lf 14967038103) (lf 126452293746746) (lf 14967038103) (lf 14967038103)) (node (lf 140754200477940) (lf 1130496976098770982) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117657945956498) (lf 8456405003) (lf 117657945956498) (lf 117657945956498)) (node (lf 11437512780695877238806) (lf 1026915279752036396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 981894678385999944) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 7969660047360073564168) (lf 3293463) (lf 3293463))) (node (node (lf 35736342749209) (lf 819738703521300504) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161633475) (lf 8412679166894570913844) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 8855446079352376918102) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162443) (lf 104463671476246) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 105557411463179) (lf 8781623064364780814404) (lf 188423)) (node (lf 11812520072) (lf 98964502642716) (lf 11812520072) (lf 11812520072)) (node (lf 16040714443) (lf 1035927978309894198) (lf 16040714443) (lf 16040714443)) (node (lf 140753663541424) (lf 1130534357749841932) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 11879456905) (lf 1080963975456096310) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 1053962166686400540) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332377) (lf 981890277923520576) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884563640414) (lf 1130522265135022122) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10330573015638421454856) (lf 125352782102539) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1414162721943142426) (lf 1080958477025542188) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269373646) (lf 9150639012831959007304) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227941) (lf 7010429357724455305228) (lf 3227941) (lf 3227941))) (node (node (lf 123156108083344) (lf 8043681219631762702360) (lf 123156108083344) (lf 123156108083344)) (node (lf 15503794371) (lf 9150611980239078457396) (lf 15503794371) (lf 15503794371)) (node (lf 8121098313) (lf 8855446081551400173658) (lf 8121098313) (lf 8121098313)) (node (lf 3227993) (lf 8191210137324945391642) (lf 3227993) (lf 3227993)))) (node (node (node (lf 900803498022609028) (lf 128652189450268) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055131661) (lf 5637619740) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 981894675969933370) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 1130514567211335702) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 136348770959418) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 1080990361923141660) (lf 16174686353) (lf 16174686353)) (node (lf 119311441666201) (lf 8634085138372831739968) (lf 119311441666201) (lf 119311441666201)) (node (lf 3318163) (lf 16845979722) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711134344) (lf 1053925882802176024) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691372719) (lf 1035926877187293236) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589668568) (lf 1053962166686400596) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178801) (lf 7969849200743446724620) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 8265105198911463276568) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 1080963973643714614) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234498250) (lf 1026943868799320160) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3441003) (lf 118758262374436) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p36224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd441c446f5801a3a5400686f70dea1bec764471990521c624b0d11d05c51bee36286c721791bd678685bb12c1061e0f680610d8e1b146f68cc122e2061c37a80b10efe1c9417286fb07161d941c1833522411bde0c88961001a3c3437b85bb1d191bde78686f70bd2258428f8e8ea2e31c843b680b1030e09b2747c6cb0d921b1c3628e8ea2df2d647964e8f9bde188c32c8dec8def06448ae89611e1a3b9c15a800d0d8e1b1475f8e8f00c242f45ac91711db63b8422b81b50a4202c439087230e4a1bd437b86fb0efe1f043b2916f04660cd41c1838b05ca45ce311861f1bdd45be36286c7217a3b6c22b916c92c306447868ee7056a003436386c5217a2d644b08e951d7e3b847478edb08b202248b8806116b23b840da916f0162447c392838b0df60e0c3b28335047145c606a8edca2df2d647708521036a0224030827b22de02c406080cd018e38dc8b28e50a2df022403087230e4a1bdc37d87c10eca08d48b6c017083d3a56362808f059a09d413c821504b11d8e043806103da3954135876310521dba4b0cf0d001a3b9c32889608cdf19bc3b2496196b2064415a8e9508ae17a431888050df61d944b08ed122d7018472a49618d961b2432c86c70d8a25846f68e550a423a3274ac08716b21b1436390bd03220ad474a8ec91e4a018472a8459036a1d9437d87250162035478f5169816202648b3c721104e1c5a8b2c08b008e0292395c62116051c0605887010e55458e39280b0a2c31a04171514788ba158a72ac1ed04690646046819096b311843638b55897e158a006cf0d05a200348a391610712091c7738e5504fe1b2c364865d0ca21b145aa8b590c4e2d7a8b0c00d228e44b476b515fa17a3a528adc065000a04b28aac09705c2443e38c878190521e023c2c8190e751bfe39d866f90321c92006c2d1221e456c04591551e1a0e141c480bf07160d14892866f04f60032340c6ff0f09003600684610d023a5c0dc8e6e8d0306c40da8e84801b3b9c8ae844d001a0944340400d856a1b1c36282e1223e1dfc006805f0dea39d43b690bd04d617a473f515d810a021c747468181aa0334722466f83e2014436686cb0d061a0433f866f22320cb4081822d214e0f442d7515b85a2022c8aa8f0d070a0e241c58345221e02fc892915b1dae39ec7738e91057606c4042844d00be447c06a8f02a2b73b9c8ad8eb0a233022c88c515b84fa3b5a39bc8270e6d44f602f913ca2b3019488dc0b122361c2a8abc8070e95443e36686c901b2443a8aac6c503f209e285ad0b505c1454e16382f10709454615880610162447c392838b0df60e0c3b283350465453e1688350a29b0b8485a8232a297209c3b0514990521d1a8a3c6cd0d961b1415382ab011e0b340f98278a28b0b1c1cb8384a2871d4c0e751118d9a1b2488851418d8a21fc132885ca27f446c3a9513d81da02c439087230e4a1bd437b86fb0ea61d1c39d81cf031214fc097513b80a2029289cc0f1027944de39e88070ecd44d6096806522671cdc413870aa2631d54897c8290e5d44b63629127811e449a850c0912141445e36386c5222d44ae41887fd90561ff2894c76901621bfc39441918d8e0642893c2cd04e94496363818f811a063a891c08d032144860f68232832303e40c8511f85c24476058877f2237209c3905119809e029288bd0bd1e4d445605a8388a22714f42c25111816a037c887c3a90709443633f8677048e172a885c225217544263639107811a0642882c4610ac5440e1d886c907e24406230857ea1af0b541c2479985fa1982383c7070f3107f686b879a83f707ec0fe868aa1ff438c384c709105943f603b817ea1f704e41a850f98d2a1b8a869d0d30f3543de18490f58d760c7c879c81d0f1720ac3c550ef8d2243ba3eac7d50e131c2440d86baa1e31a8c25150ef86220cb2876c385017a1582875c68d0dce1afa35ec68d0dce1af2874c6950d75439e0fb802ea1cb1c243d450e38d421b8a870c1c90721437e38487a9072143761c8833d21b71ea43c9c82f0f251e3609281788e071e341c887030f59436641690d7905e1e2286ac307063d204e094833c8e87204c33547058e0a1d0a869c82f1035434634686bca19f1c0c3cb833ca19b20bc3ea430190421e32177c30105de02fa865c0290056168a864c2cd04e1431e306843108854316350837506750a4e0f9829304e142fe23090bea18712fc25c8102a1830c9c07a8118a17f12bc2ad50bd8122116c1dc8438a1771a441b1832aa17303c408c46c38dd21b0a85bc2e3216b1d84859c8270efd42c61b286daa15f02dc0ef50ad87e21abc1f750ab81ba05bc03f50a9900e1cf2853c0bb005d07de0fa81f70d154296357845b07e1428e22d83eea143117421c509f81ba05a40ee509d8cae198484dc2c92133119405f509781ee122284ac6790d0a130a849c6eb0d85424635486c0a11f03740b481dea11b03740ba841500fd422e0b88514a113058c843c0f10235421628186c2a1071a343614cc38d8a330a840c39b20ff0384181507d904e1f1a10dc115043600ba83dc2c90c91392672085211c9141e634882250b6d41de0ee81df0de21b6a83ac3b107e141ce0fc82708fe320ac3f850718dc241be40d906d905e20b2835c69909b21aea834c69b0d75419e35d866506394196185836d06b1418e0fc82cb0499) (ReplayFast.packedGroup 6 0x157c2b1836b0d0619dc1d29249247a3b4c5ac833706aa2ff21d2c36b0a7a1b3434186770d921b145ac84af06aa304c63a83a503b2272492081531e554926164923880db01b4923d17903a549168b882b903664894042805d0d8e02c439288190e76147c5ac84611cfe158c0768499095e04bc0a98f22a4871b1c23085630932017491e84af01da04bc0a98f38a48345bc740523f80ba486a91ecb591d0d48ae0d980852455487602e86c5243948ee329846ca46b01740048068a2e31b1c36290bd22e147361c68a90a2e348d48b8845308ae3c7a8b8d235058206cc912808500ba1b1c058872510321cec8b891bb16b2118473a856301da1264257812f02a63b7a8b8d235058202140d9805d01621c9440c873b244a1b1c779851f16b211848b88e7e9de701743638b5908c239cc2b180ed093212bc09781531d9d39de02e91cd1de639dc0a98130a4731b1c36484610ac6157c05f84af01c2161a91bc2c1010a06cc3638ebf16b211848b88e74a46b48949188f27246a113c79852359dc6023c86f8ed306d647c40d980850d8e2d642308e8722e3158c0768337093245c275ec72510321d9439088270e163b8c04790df1da60dac8f8805d0d8a3af416181e923b209e4119814700520cd419b813d1d0d48c6232923124670b4c8ea52318d8e11942b181b31db648bc5ac84af245a3afc76f8e7502a644d619b9134a45f0acc15e8ec0a45b1b2436586c5059e460276dc6c708ca158c24c855f0366021436482c916b212bc2c380e1017e023c76d8ebf1dba39d415e844f245703b419b9170a3870b0c8e1522981b6112a913c0330135473e78f86c90b0a3a942b78cb49d6b0174362808f21be09e4764802d03ce07cc15f8eb5016200dc3909129104e16e48e752258d8e1b1485e851b0a3e3c92902c05d0d8a437c13c8ed103e60af49028ebaa44715bc47852218d921b2c330517d8c9a0b928a8cf2d010a113c8a88ee1056e45f28a8cf2d089e0214362808f04ea45441788ef4a43f118c325521d8c96486e2dc9128a40b02c401b92049e333a1c78c80ed06ae062a90cce7d1cfe09b42125217883e45fa90ad0bd1e1e484e2f48422a3a71b748e952119e76148488b520f9d0e115c73f51d1a3a20ae415d91d51e3147468dd8ed923aa4742904d1d12411483636386c51e2a42f42908f0ea41745fc2908ee0a4133b6415d8f18a40f02c4902c721104e1c2c0344e619d3a064c730520380ba053c09744258bd210928e8c2b923a1480641387c708d947fe38787caa3f717a48fd51d58d8a4752136c2b906ae005400b818b083a09b28fec6dd01da14840c485390a9d47ee28f8ca8a3f3053c8d951f78e4202c28fad1d705663b628f9c357194947c68f882bf05823b1a8f8ced3057a3c628f7d0bd1e49473e38591cea3db172c1fa51eb8d8e1b741ab851b195947a62f48ca8a25344a411a51e78bd23b628f2c61d030d473e1f883f900d1204641588110cd531be36391cf06da0dd46564c0b8d8e302c67d837b18dd476602e91d886fb0d5c1be51e38e1e1e0a8f0d11b00d9477e1d883eea3bb032c8edc05d00d9476601b80649d7b3b8c8db8ebca2b301748ac51d785720abc77451d58b8e192a8e9c5e91e4947461608ee2a2b715bc238513580ba456c3f587690466004c0039134a2b70174389873f22b519be3378238a39f1b1c625836f17e944fe058913f03a5473677483371ced472e1638388a3931e143a451c7982631d28e2c2c90c953a668e28e98a36f07cc8db51c586ae3b8a3dcc8190f71470e04586c5052209d28b3d167016141f6058907d08d54706058847120fb41f439051bf8592195a8deced506ae3ba28ddc08f21bd46e68d08392a36f1b14047828f04ed467633f86770d8a46728dac70f0e3546ce076812ca3630b1c1c251af810e09a28d6c36f071d437e36290dea35706e40db90f906b646a6418879d90561e728d3c8070ee546963e887a70e3d0a6604580db053244ea8d1c1d90b0d468640f87ac8e031c043e850df83f20b2c13c479ba1be1e6a40fc821103d467e39480b0a3371f643f788368fa720ac3e950b382920c7a661c309063d304e1c586c51826466c661476d8eda42cc1704d1381b20772630d18d0709304e3628c1306da0dec6894c138d8a31841b78c12a1cb0e3c872879aa33b172c2318646a3370dd45fe5199849e0d32879d0f30639465e34f85450dc54656184831ca3273c3c22b8f18a21302343628277005244228c8c1e704ed463e8c483a8a31b0b541638186a3170c2c1bd835aa313036488c482d905e20b487c472f8e5e20a4386511181ba4442724ce491c65461e36486cb0d8a11948c0518585ae061c8c1c2d50d921b2c362846323031984323511d81ae4592738c30922391e063c08e6f035239c28bfc6c70d8a42f476d5151811e0b34362827504f209ec0f39150a2fb02c43379120a2f720643b251798eae1c3e40c870ea2ef17a476451758d8e1b1422b8cc0a2e3017c05886ff0265061e36386c5217a061c77f511d863a07f41ad50ab905e1e6a74ac41100fd3a3e1d9844a9d17020c141809a998342f47644781835606c474546f78ede1e0417146f5a24a3a420c3d1251d223c3400686f50dee0b3476b85e91982115c0448ee7056a1b2c364865d1e06035432981869d1b01248554cc1801a3b1237bc6830cee)) (q (ReplayFast.packedGroup 6 0x42f479684551e3d025e0d9800d010a017404b8edb23e202c439288190e763bcc04b83a508c2003476d91f10d8e158c24c853d2456490204bc1b3010a01741d280970eb647c40588727100e1fa439188290f821c84413870b001a1b1c36290bd1ce63ad41ab8ca923a632b275ac6c50d8e42f40d980851e5a3af48bf82c31d693af604281b30eb6003433f86770aa2126475e83f923d93af60068085084939ce0d9808500ba02c439188290f821dbc3a3800d1d7a09b488b475b8d8a0b2432391931d963b7415e81ed2439025e0d983a5001a021402e86c70d8a02ec05e846323e202c439088270e2e1c2c3ad8f2d1e621b7465683571dba3cac8db827904ea00cc75c801f0052079c13d91d9041e025c0a3831b020e0464735426d84da107a1d2c3a51ce6114c2279251222d39ce73983a5010a017436384610ac6494424c91f11e25486641487c09ce70e940068e7308a6113c76d91169ce706cc1d2800d010a017436386c90d8a39cc2b1855f09323b6c8f880b10e461c9441488190e8e1dbc3e0873b24863bcc85e8b59095e48ac90c8587246e0384902c08f058602fa76dc6c70d8a0b2485e92391db647ce1ab88ee9ce711841d24425a46a107a1d2c00d010a017436386c5074a31fc2128f151d8e06d485e8f0f1ce647c405887210e46209c414870b0f82107c1d58017246a0fe48f94e738d8a0b24323864b232616e476c840b056e479263fc6c70d8a114422791ee884b06cc1d2800d010a01743638c7f23e202c439388070fd210947688ed30dba32b44a6854f06ae15bc75f8e9b0586398607080be884b1b1436390bd010a06cc02e80b10e4620a43e0800d1ce610249028e6106ae32b421281b3010a003439188290e8e0d5c0c580e523c23c6479c921782d6484e25b813e9cc31c8c41487c1001a0214730520587f202140d9805d0756005c8f9d21b07e139ce36286c7217a1c8c41487c1001a02148f9920506ae32b47868425884a39ca902c6c50d8e42f439188290f8206cc00680851d7a485c161841f1d6931fe0d9800d010a017436386c50592191c325864d0b72464c9028ed11d7e102c15c8357016232b463f872107ca209c64e87c70a8a11c2902c1b3010a0af420591e580ba02c439088270e1601a40039128a3271b14047827505f202fa79ac0e103bd0e96006808500ba1b1c36280bb017a11341d28f15036a42f42318f0f23e23c3405887210e46209c41487170f82107c0048f3524263b6279ac6c5238609d48f28e56874b1134006808500ba1b1c36281b308c647c4058872310521f0485e8ecf074a39841ab8425195a39ce36e8f249cc31b2c20f8e6122fd0e9602e800d08c6113404281b323e202c4767872310521d1c39388070fd21b1436390bd1ce6481420483f90e4a20643b283ab002a005c0c58357074a12641f985b904690e960d9844d017a02ec362922b0aa23a147708f3504f212dc8c983a49d9f1c8c414876f0e8e06cc04291171d7a09b49124e73836611340428ed11d923b4c36e85510a9e12642b7856b23fa3a6c7678e7302d645c2902c6c50d8e42f439188290f82003436486cb23e6489490286dd1bde34fc1f18deb0c3e195c6f952058366113405e80bb001a021490252258e4620a43e0844d001a021420f9116a40b481479284251dc1154636e8550a3e71c84413870b2469479613d809aa3c31b242c2800d0d8e3cec7558ebd0ade47ca8c9c029230305ac09f51718d0619dc1a681429cc3470c22343a58d0619dc1d2834d02890e960d980bd01760214362802901ca03c413c818b03120d5c730400d874a003406580cd019e3c4477791451d4d0036912919322e2496c1689187001945c68c086c7244a45c42af8563074a47828c9d25d232647948c986c7244a45c492a5193a4ba18741d286c70d8a496485e9192a4bb4604363922522e2157c2b183a51e1a4784929925b874a460478851e18d92492492e5181a2e20e948c092331e1a114c92d800d1dd20ad48f0525ba2e2489436385630abe460436482c524b6451492ec4af0b0d496e8b8918124663c3422991d123c14606912917123023c34229925924ae061a92cd1f123c1495e36392558abe158c34186770d920b1c8a283890b0e12cc1a851e1a44a1b1c8b8856309320e94042805d1e272d642578e7d1e2603b40d881530dff02c437f812ea30345c491286c90d961b1492891e1055a46028f0d225074a45c492886c70d8a494c8f090bd089e3c3a929c6c90d961b1416a9180a3c3489436391710ac60e94042805d16b212bc73e8f130362054c20491e0a4a31b1c36586c5059242f4927d239249b022c2234781830606a43c08ea324970d141c45249a28a3c42922c6c70d8a10e60488438a47b1f1c235517188c248921d2d225074a030406680c3019e3bbc79583571cb6022c23091350df645c2914c3370bd22ff28b8c36b0a7a1a0c33b86c51e3e45bc9208ecb06aa0cdc9248bfd0bd23cc289ac2c5017d3cae72d91c31db90e9636386c5217a0e92791c6c90d961b14229911718eb0b4c8c04c1387fe11aa4e4c0910d8e1b1421c83b30d960b1491480be874b45c40d992250d8e49142268563074a2d642578e7f1e46054c4e492331e4e114c78f49c99cfe0ae489a8ec8874b48948b89245089a0d5c22b844f08360e949198f30874b1b1447c86c7089a) (q (ReplayFast.packedGroup 6 0x25c36486cb04da1134229844f222e3c8c929866108a6113c88b8c7f089a003436386830cee1b1432382cf22fe42f45ac8f0f1d920d5473f842586ae0cdc5fa426d812e33040c380970d921b2c660865d001a021402e86c7084a18cc4e491bb241239dc0d980b10e4a206439d826d0ca6153c6558edb06ae3b7c2b1426d998227248dd9209010a017400680970d921b2c32e84251cee06cc058872310521f043b7874704d9272631986c716aa33048f88425012e1b24365865d001a021402e86c513923c347638e770ca63a8404785b912c244a413d9190939333048f8808500ba02c439088270efe109404b86c90d96197400686c71392194c6f98cab1cf70dbc17249c9998247c4042805d01621c84413870b0c66445c76989c900d20fe420483ff1e723c741d883ef093212dc9158e869393021402e80b10e4620a43e0800d0012107a319c425012e1b243658cc10cba003431991bb241239dc0d989c89cef1b1c3628f0d1db2194c85e8e7a9393021402e80b10e4e201c3f4872310521f043b78747237602dc660800d08c23b6c74d826c8c6711843ad86c50d8e003466080970d921b2c32e8425217a47c405e80bb010a01743198f0d1e1e194c6f689610bd209ec13a8ed88c67003466080970d921b2c32e8461017a02ec362863304f209d40f3827b13923b4c2a78ed09393021402e80b10e4a20643b2800d223e08cc19a8c6e8c67021402e80b10e4620a43e0876f0e8e025c36486cb198219740068edb0a9e09b688b826d1dc5153e36386530dba37ca212c0970d921b2c660865d001a021402e86c70d8a3ba477b89c9036642f4160808f21be3bac0588ec10e4a206439d8eb30a9e3bd436e8ea70849153e3638563097e12642578e76884b06cc042805d058202c439487eb10121c9c40387e90e4620a43e08721104e1c2c00686dd0a9e18cc23384249d67025c04790df1d820b040d9800d010a017436386c5017a118413c8ef503ce1b748948ea79bde187c6f94cc19982025c8c14cc1812e3304740c46318e93306363846319822d560d981b116a933067538463012e021402e86c519823b1c91682b11db207b491f864b0c8602e405a864d12c209ec13f827d1cae44ec7594cc1812e1b243658661010a017475382b301621c8c41487c10e8e118c00686c70d8a190c740835703160054009923f083e3302740cea708c61b1432382cf08163a02753c097010a1b2436586c51dd206cc231922d24663b54760922f03da48fc33086429d43194c1a24c758d921b2c3628c749d03021402e80b10e4a20643b2872310521d1c39088270efe1c2c00686c51d7e3b648f280690b7200140038643031608cc326836d05c939ee78785e91bd9272636386c5237a3bdc6548cad0f03188465543458d8e1b146f98ded0c4e37a204bc097058a0d14226878123aa3c3422b89c91e3d1e062268453089e48cc88b4345812e0b1473d8345036649243c043459cf6025c16291bb010a0174750914507120cd41a28ea723aa3c347408edc9d4f021402e8edd23263a0615d80b10e4a206439d805d1d4e47e47404ea19cf6025c16291bb001a021402e91b723aa4744058872510321cec78891751dba1b1c75051b788c2118c76e91931e223b6c8d9c6c706ae1b74656519388c63cc2750c357195a1b747984e9988ca3cb273dc097058a1b1c7508e7b036606c43c0914516ab1d6c5aa8e7c9cf73a6404b82c507120d1419a91451d4246ec73d92331e193a667508097058a0034042805d0d8e1b148e880b10e4a206439d8e99246645d47868f15217a48e46238f0ea2eb0b148dd800d0d8e3b6c2b18edf06ae23bc91c4edf8932017425f84af1cea3b7c0768153025d3b6e36386c51dc23cec85e835723d23c9274cc08500ba3a8404b82c523a202c439188290f8246ec00686c70d8a45d474c8edaa2eb3a8491980969d333a8404b82c5237600340c186c722ea038405f88ef129a1b7474c51758e4e201c3f4853d012e46ec00686c723c21b74656854f06ae15bc74e4f0381163ad604884469d43025c16291bb1d6a0dac8a283890f020cd41a284631e1a39ee042805d1dae0aec058872510321cec73d91b3029e3a8264ec6c7195a32942a28c9c9d6b3ad4230875a9d6b025c8dd846324120034042805d0d8e1b14058872310521f0475a8edb9db23b3e90a8f0c9d6b025c8dd84632412021402e80b10e4e201c3f4872310521d1c05b800d0d8e1b2436586c51d9e3a6c75a8357195232b4310865719553ad62308ee09d3746ec04286c70dba32b42a783570aca15bc2b5917f23fa3a7476f8e7502d6077a3adc1b3036a3c5204bc6830cee025c163838906a23a6c75a8b590eb53ad6226925718fd3a6e7818edb012e0b1c1c29145001a1b1c36486c524ae161475a8e9b1da215bc6f18ddd128a0bbc3238ddf0c423c3275ad1451ce60b1c1c286c51d6a3c4e78682fd0c8d3b6e78180bb012e0b1c8a28edb247239ca76dc09708c63c3405d8ec5058e48e475acebd058e0e2419a91450d92161475a8f089d7b45147504eb5810a017415f800d0d8e1b142b78de31bba189c337c66f016139ce0da81a91d510e9615b9120812f0e9404b8f10988f1b1c362808f23ce251a04bc3a5001a1b1c34186770d8a025c3ad8edb217a2d641aa920f1e6245d419b8c4b0c52311a3adc6c70d8a) (ReplayFast.packedGroup 6 0xc4129854f801a38f2212c3b107b506460c88f0c80631bd40188efa883b0b3c32540319dfe00c428f854e83231b141ab81908837387c2e78e2684db187c6f542698bd23cea11ac061046902c639380b084771954236423389f613dc03f41918bd2471a04bc5050b0d00c601891c30d96111a04ad167013500c60188095012e3a4a04ac1b303621d6c5ac8e7c80634574391826d0dea08cc77d86830cee0d540c886c70d8a0d5c0188ec91cfe3c9c03081ed01da0cdc6018bfd0dba189c792823b08c2158c3b484990fd61cfc099403186ae1a0c33b835503221b1c362842501be00c428f8ca90aa217a419b8ed280630d5c36386c51186231c5fa8bfd083614842a885e9083a03b47698f3b08c207b42b18499245604cc39e88070dfa1dcc00c82690062025413d80a51cbd1ca6530837514f5109600686c51c6a38c49148e4a846709b437a86830cee1c8c1aa8191001a1b1c71b8ed91d7e39d4771806101da0cdc21284610ac61264099873d100e1d9c12a8ead03d208ca212c6c71dc2482c36e8c4a84db0034164826d05921c8c365873308c6493c16486cb084a037c39444258d0619dc1aa800d0d8e38d47188e3f1c921092399c2c9001a1b2c71b80df08c61ca692680be8e473b5c39986f50e8e1cec391877f213d1c8e76b87330dea1cec5ac874701be1b1c36287231e1e3a8c9068f0d188e17a405f872915be065472b472396b21bd43c087c123d61c8a3e0c3570d8e1b148fd478186ae2d6406f86c71d56484447780bf0e522a0c0ca8e5e8eff05a406f86830cee0d3409e80230edf0bac05f476185da02fa39dc7331dae1b243a387610e76118425b857f211d1d8676b873316b21d847878f251e4e0d5c36e91ce8ec31b242c287611e2a147c76d47618d8e1b1429091b70ec23a8c786856f0bd237723b0c6c706ae46cc652856f1d551d1e00686c70d8a38fc7208e4b06ae17a46548b591c911cce76b800d0d8a0b2439980e108c6192c05f8b5900361d843a38e328ec303840b4873b07ca01fa3a3c00d0d8e39248f98e3e8e7705a48b8473385920034399826d9c66037c231826d017d1cce1648ed70322457436284630c962d642dc87331da23c947548f2d00c207b422780d322511cce3648b590b0a0b2400687331c92483429080df06ae3c7c7529223017d1cce3648b590b0a0b2400686c70e660d5c71f8f111d46037c2b78945017d1cce164800d0d8e23bc6528c9d017e12dc06f8e470ad63912394c0df05d245920c8c19105720adc763419183223b62392d19d0c891c864038732812f06dc04b8b591cdd15462a88e868c670bcc05f400d801a1bd22a8c5e91ce909b63658f0283230af475f418b816248043904097836e06ec74281911d2d003604b80cd019e3bbc006809701963af2006c00d012e033406180cf03161b1c3628eef1e223cc47958357195217a42a8418b812e033c06180cd01823bbc72d82c90116061e23180be812f025c1368187012e062c13686c5089a0b54910864684db09b4319454f8d9a1b242a783a10e49153e3418677069909b62a7818b089a09b404b800d0d8e1a0c33b86c51e2231d41ab8ecb217a3c7c22a924122de0cdc1aa8bf48e4b31bc605454f8a9e18ca391c6c70d8a47ba319c18b04da1b1c3628f3108ae154685e8f1e8a9f062c04b854f1db245fc20c845524623b822a7c44d2459062e04b818b030e09b404b854f1d023b2a2a7c6330a9e0abc0c582d507120cd41c2838b04da021402e86c522421da43b087eb104e1ca43bf80b105ca06d43268e990c8d153e0c582d50c6609b41c48335070a0e2c02e86c51dba023c86f912d04f23b2c13d81e7056245320c5c63304da025c006808500ba1b1c36289c90a9e46ec8fa80b10e4620a43e0818b0aa23b3c1ab86c7195a1b1465486c90d9619743c08f308aa3062c13689c9010a017431980970a9e46ec8fa80b10e4e201c3f4872510321cec00686c70d921b2c7718ed9236e15442b18edb0dba19643288df28aa33b8c00684991dbe154476d418b84da2724042805d0c66025c2a791bb23ea02c439188290ede1d1c5aa8f1104da025c00680850d8e0d5c477818b002603a4134827b04fe09f47358e5b1d7231d402a80b701492d568dd8edc8a9f09b44e48633010a01745aa91f101621c843918725104e20a440c870b0efe1d1c3b2854f1e2200348f886c70d8a0d5c65486fb18fe45dc7694c7f84da2724042800d06ae062c00280e50d8e32b402e91211caa019419a8cc1028e04f478c454f84da3c4413689c9010a01745aa91f101621c9440c873b012e003436486cb18fe3b4c779854f1da131fe13689c9010a01745aa91f10c66025c0068c7e99831b1c36286270c4639ec6544c7f8d8e1b2436586c51dba19747988c7f0b7245cc1a24c7f811e02c439088270efe1b143379129066a079c637827704f60b825aac26d1392021402e809716aa475c058872510321d9439088270efe118c319800d0d8a3b2c78881ed224248fc19a864318de45f25aac463012e2d549168ed896ab09b44e484630c66025c006808500ba1a0c33b82b301621c84413877f245a45fc75f8b550c9a0b941a68c6e96ab021402e80b10e4620a43e08463001a1b14321916d247d27260d98f108c6709b404b8eee8a9f1b7432c86c70d8a37bc33f86771be6187c2e58dea84db)))) (q (q (ReplayFast.packedGroup 6 0x2240438f149e3f207c3ff4f1d85e20e8278cc81f0d753c562c685f086c30c2c1bd83609e27022c06c80be9e231b642214f0f8762103c1f74e8f9d1e10e2784cee11fbd3bfe39b87169def16642ff45598ab211fc2934ef581f20632779c0ff03193bbe44e86c303c53bae23f85530a4d3ba609e814509660602773c0f303193b8e1d884bf1cdd39f63058e7c9dc306340c781010a4d1bde13e81eb0ded3b7e1cb81e49d533aa484f474b8b421d2a76ec02b01ea03dc1fb8edb8b7a170c3454ed98c1a394276bc0f1097e04fa76ac2c706050eee1de83bb0d153b4e07081dc873b0e741cd86da9da303c40b2811a9d9f0b2405f4ecb8cf21afa764c31106553b1e209807e9d8311841fb4ebf88a21efa75ec0db22313aee01983ff105e019a75cc66b0e0e0cf2759c60d0c093ac686d838e9d5b1cdc8a14eab8b2616ba754c2f122393a9e2c585aa9d4b114c3df4ea38c261b6a750c11b024603d41954e519ca2192274ec5990c0918de31b80be9d371e9c3b54e9981e2051274bc5b907e13a4e09f802b07dd3a460e780990e321d52743cc1307b53a162328ddc9d030ac42dd86510c6139fe16a90989cfb164c3024e7b8c12181273bd1ff08d539d607892129ce745e40e74e6f88c20fba735c82f00c9397e18483589cbb0f6c30b84469cb70c743c587ab071d395e2ba81ce9cab04bc85480189ca3191c2de8604853f02d41c2429d853e0a7436d47358e6a16a43de83ca9c970ac42dd86511c9342dc11a4e478f7e450a722c4930221390609791c9031138fe25981429c7b044439080189c730e2c1c14e3787620fda71ac1f7045938ce38780689c63118c83a4bfd819a10245fe4de78dfa1e226eec2d50c913306014813e854b183439942a1854a1b6415046f7855e1bdc1354ca980a2036414e80a4993b183436d4c7f805203ec196822c98eb0b5405f480f8fb2203a637c70f00c9311e3d8839098270edc1da868a981706d43df4bfd8ca6114c2364b598f261e225aac6e72105208615880c7007a0a0c410482f8e1a1dc638c8098874b1dc48bd83a4905704fc1a9c6b306990d2e1a5867d06a520a632a84728aa301842a84827836a44f2036c05d00d91db6157876c9043020c8aa40958106025240cc061225119be030866e902f06c48d54815a14a130a10dc117043520360678c12901711448ad48098356480a403c083244d1d8e15b87628fef1a34842406980ba01a2032c05d00c901ae02e806a80cf0174033409b8106026a135c08704d50626042818888430224210423780c208da11cc061047104ce02f8132825f017c097413180be04c2096c05f0259107e044841e8847022421140998106026204ec08301391d0e41087428f2f20843cb477990561de237cc8190df11fbe40c87f68fbf20643ef475f90321d7a398c8190e611efe41391f68f67209c3df47b18f661ec23d1c7b30f451e463d987908ea31ecc3a847d98fde1f62400c80d10011fce40687f28dfb20bc37e47fb905e1fea3d3c7a710151fe63d387f88fdb1e9c3f647e38f4e1f8a3e8c7a70fa11ef63d387bc8fd71fac40447e9900e1fa23f0c8070fc11d6640387588f6f20a43db475d90521d72335c8170cd5203e40a866a8dfb203c33540198dfa006237cc6f900310e9603083a4963f023c86446c38d1a1b0a4e4c68d2121230e02a90c08527023c149489d8d1a424a2d8c68f0b610cbe348832e86631a4419846018d8a180213cc08f04f109c6047827084e7023c1394275811e09d23e2c08f20e509de04782768a531b1c29446058d8a1812295c6c70a5514b6363852c8a4f1b1c29340a5811602922d7c68f0b5d16de34785b68b671a3c2d945b58d1e16d2301c6c50c05181e36286068bff1b142ff432d8d220cb2199c69106650cae348832a8d7f1a3435f46c18d1a1b020c6c08d031914be363852e832310640c847c18772428a3d2c04d211900360068e4a8f030034723477f801a39023bec00d1c711dce0068e3e8edb1db413547698c2e1b6a3b2c15b039d1d6e0b1913880db15d4204806c8e97167c01747478de61b6a3a2c28b0e7b1e3c39dc80d0ef91cce37686608e4b186c15146f5856603441c682e08cef186c22143a7a0ee0d940ee439f8af242fa1bec55f0ac211fc2964345a34e1d2a136c2bd00c206cc1be91210eca20643d24269874e1b4c1cf419180620b1c1c48031058e0e140c882f1225906462a780310cee1a0c1a8826d04d22d6437a82c7070a0b1c363867f0cee1b1417e82550322172c78687250a4237bc1a286231bcd1c967688ee11cba3aec15b82810b761d8a136c0df22ca454c01842698cee1a0c1a88b590dea00c48a282c7070a1b1413680bb04d23a742f48f1284d31b1c134852110de23bc0ca8e5104ca0bc444e426981761b1477082690e4a3972136c031228a153c06f82c7017e09b474e85e908c63c32393c7a70f8909b601882c70cee0e1419a86c70cfe1c9c17e81910b963c341a2862104d91c9e16391451ce60e142908ed11cba018406291508e4b191c0ca82f72282213a391c8270e8915468908265216909a61348ee08063449401841918d8a1c92018ce911df600c48dd86cd0d0619dc36486cb0aa21c8c2a7825107420a8c77f87270e662d641a781908e670b4c8c3472786ae1b1c7738f090a422c7c13e8eb08e4700c48dd8ed68aa3) (ReplayFast.packedGroup 6 0x23aa42ac81d0f16465241fc85510ce20fc086884490cf042408388ac90ab20f442a810b10cd21be35388128a3f222c29d893c87030e0405c851f119e0e24011813d028a4824445808b011a237c7eb875b24010e06467851f118e008c09e814501720e04437888b0a6a23c44a5486f817602e40598091011e140447286d10dd21b9c478855f03c63944301890911de21bc439888f110a21fc2a0862120b123be0c288ee92130244047808d1fa23f6c7ee8fdf1f923f842b685e912a523be4a6890b128a25244a38621038a3fda467c8c71212233c29a88ee91f3186c1b2808b011e23e2488c8010f4123be47788589213008c4788144919f25341bd88ce91f30bc415348df811602348fe48db92ae244a28fc8c7004604f428f88df02d6059c48888da91bf008c28f8145098a23c44638125119e0c2c48488d28a3f008c0a288f1118e02e428f88df10de246c1c488f891a71a6c46948f98046051447888cf027a2424045892512ae076447c89599f6206647bf49579ebe3e440cc8f6a924b022c0468fdd1f123d9447c819f03b23f2248dc8c710de233c34d830b024a02e4045838112160db4473833d1ebe0d6c3ce8794922f433c4194913a4063f22464c8c9067924460c288e1811602347e38f63033e3e1a469c33d0d7623263838824916709541d448618d22437a28fc0b90712008c082814511e2231c09288c90a3e233c46983631166242447e451f91c2232446381250a6a041428f886106c6215447e88ef86f6223a28fc091011a0db47eb851f2075232647786d1119123be3ad83a30046051447888df11a5238629a885891bf14d446dc53310cd234e3ad88cf11a621ba464c75b0046051447888ef1192233c4a2886f0de2234e8fd890a91931d6c46380bb0172024404788c911a621cc37886ed10c23944447888506da180c821862110fd234e05d80b90122023c04691fb030a234c37786f112ae39444ac860306f624944a948d3817602e4048808f011a2444376891b1ca2245c1bd86031fc2188448948c9817602e4048808f011a216446981850de21bb44648e5111c2237c301836f11b624963108fe091df008c3ad8145118e23bc29c885891df1594478808b011a23bc47c890910de3f747f981951efd23c6048808d08fe14b2477c5651e1224941bd888f030a259447888ee92cb02ec05c8091011e023437789411ca213743018fe51fc63f4c2f489649e1347ec7844925924a0614784c86709ba23ba492c565012200c405d808d1fba3f242b6837d1e1124261bd894c920700cc8d9806691fb1a6c185831f16b20cf247cc92509ba2512478c90909ba2442477c08f011a3f648118357207d239e34d830b06da4372463c8c710b9239635590d0918f008c09e8145118e13ec47248c7918e239c05d80b90122023c04686d10d921bbc37888fd12060df472888f10a56180c47788f90a821884826520b8e8620ca473c0b90712008c0a2813d118e482447f801b24160e8c1b18121011602348fc818100fa239c27088eaa417008c0a2813d118e482447f808b011a07643ad88f123f2137447552098d56140437590d0a4073e240cf8f649ebf064c0ca8f5e9edb06647b648e58a7223c2463c8e5118e02e41c091fb11ca231c05c8381011602343ad890306ea47f67eb8f7703323e8a8fdc08b23fa47ec900cf77032a3faa8fec08d1fae47ee1b68375120547e67d48fd903323de20ffc1ff04021a2a8fbc123087147d60f4820ea3e7045c19951f182a604c28f7c69d0dc147b67d383ff1f4947ae23183f4a3d30b0c14791e783e609c28f2c3970701419e3d587ad0f16207c83351e1809601fa6abc5dd0bb2355a8ecc5331bd5353e2e985d70b9e353a8ead1d51b5d475e2998df0905b20b440d51d58a6637d28e8c5331a7916ae2c685aa9e573cac83443418d56474219cc3390cca0d023d3c521083d1dd63d38774a3a7171c12651d189f2469a887c03d221d473e30b85ae9c8b010c72251c9811e0b3405f51c7a17a470e30686008e5f100c249872f00cd46f616383808e5f1cbc08851bb81fe441a8dbc0b5070146ce3868719100d1bfe02f86fea35f09fc0f691aea357016401751a78dd243428cec0dd02ea01fa8c9c59b23231ac43455187816e02d4323510f8506026c88782e2a30712bc8bfc46107e9459e22d9166a2fb0c043d6517784ca188481450ff86f643fa8bac5070d8545ce10e832aa2e31bac36d412388fe14a208ec123003a04728b7c6210dc13a8e34686e71d450a4e1678292a2db182436d516787720fc28b2c6e70db545763088660a2b7434433c85b0a2ab1e4418e492b88623baa43cc92b10f1454e1b7835ca23f1a542c984310a4e447c2ff51518d660d3a8a6c6ef05fa19628a1c363044a0cca8a0c6f10afd44f6070909d0afd44ee37686daa25301f40c051218dda161a88fc61d0a7a1b7a88bc30706ea0cf286fc3630db54326188832ea1830d8c19650bf886214b285bc79f0602330a85ac6b302720d3a852c53d0a5117be31085eea147028422350938b2617fa848c4310a4d42362cb802ea10b1b643698656a0ef01f420b50758dde0bf41d45073859a0e1279dc81d0d751da634787689e633cc418f4f398b2e16540174f318cca1aea796c4cb20d124ae29d892a9e5746841c84f2785be0a22792c30906bd3c8e0f982729e2b)) (q (ReplayFast.packedGroup 6 0x37f42638dc8a5f7117c3254c47988e20e297cc22105454bde61683751b094bd62658acea1e70c1c87952f399860c7c1838bf8a5e307140e08a10a56f0d9495b5227a44e1aea977c5d90bba2e8a976c5d90bba2ad2950d2a1153525fe0e2897e9b6315146d852eb83824b7a974c5d90bb6357a973c79f1e331a5478c52e586ca45c2971c36d1e554b860e292df86ea3caa96ec02b0042047a96dc481005d46e68dc86baa5b31bb42bf52d785ea0aaa96ac6a106ea1b8241bc8370dbd4b4e9478e5e83fb07f472f4f1f8d2e3c7c7b152d1a1b21b82967c3d31ec94b3638190d4a59736943118d9ca5930c0419052c7970a0dd45b252c58c42189c70152c38c42189c6cf52c1821a042c4c2529789be4a5a95fc4d109ce346a913d22710394af6241868a9b7b151c6de4393a2fa0e4a8b2c68d22c94aee3768584a4b7117c92d5273a4e605fa8b8c68d22e13c9679281fd23294ae630f8da2905b20b435d45f38b1e189c2f952b785e20aaa95ac3d5089548ae9159068a567200441a86e0a563071479552af87b208ac2da52ad8c4647ba955c2f724b54aa611085b6a54f2adc2ec8ab4a54b136c26e8d50a54708842d852a18386274a94fc07d02f14a760fc82cb04f14a6e0798120a533136c26e84c71a654a5e26d84c713b94a5626889eca5270bcc155529186f6462c947d1a90dc14a361678646a517136c26e8ba4a1bf033c86f50ff8d4243fa88fc60d223d01b6067806c98ff03c463f476d810e1db2089c043022547de22f91f69d23031474850b1875a42c27f1c0831fc51d9606587649dbb118c76e526f8d3249ba92fc08b24bd3b7e0708ede9d1700f474542938db20a4a8fac03723e9355e2e78d56a513032404c5287858e3982942c6130cc13aee0648eba9017034c4055259889e4962148c0db0521490601d9240a36703e48d951d385a6474a941c37521c5201e06188068fef1ba43fb515f810a1b14363808922bd424e305909292a70d9c4a947c585961f12940c051045949fe47a927d810a021c792527b88ca0b3c05f527988c212bc787527784160a2a089c49302253c7e78f86baa4eb164c30585b0a4e7050c74c8180a4e30154090526f899611dc253495992b23f727b6c97512e613844c14f679ece3db47e5526d8d461a6434f8e28a4d727bc29a8974a4d31acc35883f2a4cf176c2ea85df1c2549969328d5b0c3e3582932c6230c423552931c9e90ba62792930c5cd0bb617646ac4d4f9aa2353c6a5525f81ae39fa768c0491da149760648453012916762ce802ea4b71bbc32e5259875a107a8fbc5fd23ed011602283fd0b520f2292bc60d0b3e10bc2ff464583e20932321c643017a19128e0c2b301aa19548e042918522495602980a4a4a7133426984d91b1d494601083eea49f1c6c3af8210a49b14a421c47098e121b7a748c03b1d21492e2929106a49306ac06886fe9ecf067c0c98f66825b06e4096524385be0e4a3eac6990faa128a739c1ab019639ca637cc6f0ead49060cf80c5013148fe30985b09d23067c74852398da2112a739c14f1ce6019240cc455103148de3088f648fdb15343f68740a46b1f4c24b47018e0211ba919c36f22ed48c61329064a45f1a6435d41ed83da20628b5c2b722d548b60a881ab03a548ae40e878b21a948a62c885b0a44f1e2c19052258d2a1b7a911c4310bfd48861b790f8a43b1c0c661480f8b1e203a90dc6110b5d485601c806707921edc38652118d5a216272dc3071cb5379e6f3831ca3c7478c171520f9e9e05447a0520d82923d02904d209029e05547c152099f1e052c7dd520386ea438c900c38f23fb1ec441c50f18f160c7a407c6a3101e43c28fdc2b1103143760d881b321b946ce25b816d027d45560f482bf0469437e2358e339c661f2a867c04701ae01fa858c44f083e0f1c3dc87c2a0b3429c1f8503b88c60fc27fbc2d124953f9605b80b50c953f8e15a80c722c504ce0d880ed02653f7e06c80a49fb70f04345465f81660ecc02b802e82c7058c09f465b8cb61b4432f4fd781fa12ec0a2455988521562720c1b101da064c0a48e409fa713dc2bf4fd18ff61e224d2c9a51fa225ec0858ac09fa3041c08689f2934b269452a8109175d3f2609f8023017d26e64dc85cf136d3f1e359868a9f231bc48584f898d5a43427bfc47f22ce149a7b8c6c51e1a0b5432242938b2639f414985fe9ed710c42244f658b2216ba7b1c61f0b1e17aa7afc3cf07ae00ba784c37507213a76048808f1d392596803900f0bd2405a4abc6a910b11fd68aa87f49293252442749538116023c30c822905512526045808f05e20874150485d843a0cca427c84f10b9251e03e8260928314ec4a049458a6a222a45fc8bf021a222a498c2831ee1233635486be90b31bac35f484f909e216429d88cc924b07640bd487f83b20ea2427c84f10fe02e4492853b071225041bd88c71282179c05d80b9011e24dc3239176924b249448d8930924b213c29d887e92370244045892490ff0244045891b10fe249630684469237231c44280bb0172023c2f38389111e191c1bd91769227184436d490b8c0a181c30486489213187437048ef8c6a1962475c2250b61226e27f84c2909f226c29d884e91bf1394467c10b21e9231e3098f02915b1fcc3c74873860e041c18f48678176024404688f10ac214aa42ec85d0a76) (q (ReplayFast.packedGroup 6 0x5116676853319f54a5e81f902b071a3fb2505c36d139927fe7a48fa302aa3faa4fec9fd1416151c4ff44d3a52e134aa21cc6b06f6301aa20c37518030dbc600543f86de0d648d486e4a87b1e5c419543b81ea03dc34554058d2a5012a1cc319069950de8ca836f03f94a8e2c9860f254550d61b792ac93d31a5c6e844e389b227da264c9e90992138c2668d32a8671b44a014dd39b5628b42668dd2a807500c2235431933a13b45cb498ba8621384272898aa8632cb4276898ca85f138427689eca85b50b426584e5131d50b659c84d913192cbea1684e109962cbaa16cb3909aa2cb2a15cccb09aa3372a14c6af0b9527a66ba89f909ae34a2264c9e90992281a5a5cb45169613344c95427999a301409489cea84b1a5434c8dd4a8471a5434d8c64a843173c2ec8be2a83f0c0c12b541d87620fcaa0dcbe90bb62e92a0cc58d0bd5505e12f91e104b150562e88e24a82704a47e049098d2a20c44845113837a444a6f6c5331bd950469f4832aa81f0dd41c7540d8a0a4482a05c4f70b0d4c4e3569312a81301f4a03c505082d501634f86a11881500e22e8e8ea80347f437053ffa4321f229fec6a927f71ba428190d0a7f302dc2b153f789d627ca9fac4d11ad94fce2a0882ca7e317745c2459d8d5e1a2c2cdc59b0b39123e105848ea7df01f412e53ed89b2286a252d19b094920b634a882ca7d7184c3cc53398dde4ce278cd1971e3220ca3fac4d109ba2ce22d5c7f50b554fa610b8223005d4f9e18386a10e8543ee35990faa7cb184c22553e38ef21eaa9f0c481232537f66fe85371b313cee8d2846a915b17644fb47f18d363cea247c7f1091e124445653bb85fe196a999c4e5099627fa3f4c3750c424cca058c0b10fd215326f3c3071bcd4d169a28d90a58b4b149dd8e0ca7bf0c1c085831ea7bb14dc6cd46bd8a6e36a227ec6ab09fa1af29edc4fd0d814f662a085451b694f5e94190d9261527f62a0854513f94ace959858d0bd94b2610592c905154f562988b8aa7a745f418f53c987760fda9e3c4c308c2157a269d3c71a36134c4ed4d2da79234b426689e0a7a302dc2b05071a0e21aea9e7c4e91a514f3611285b2a797120434553c98992138c4ff53c7899e13a44f653c58d7e420c355850ca7873d7c2d753c18c424b529dfc531277b14dc6c243d787ae16ca9ddc61f1c094ee631086a10dbd4ede23f937aa70f07cc9c353b58b2216ca9d9c30706794ec630892288033455c00c53af809a096a8c8c68f0b2246429d6c2270b6d4e8e9d19392a757137427084e513c14ea62738d88988b14cc29b8c44a74f0f4c2d753a58d421b829d1c4df09c6351a9d0cd9109ce34aa627cc4f09b6309a9cfc793273b08bc9cdc3070d360cea945d39b19c12f5e9458ba517ae136c5db528ba73a4a2c2738b96a73b2e742708baca737139c6655395985e13846105393943227a426d89f8a57f11742b05299a72a4a6495f9392a7334e5494c938b13f2494c6ba5395a7364e649ca539b9ad6363c26a8d1ea733132c2708d2ca72f2684299899ca72b351c2648dc0a72735d42678d28a7231a5434d869718bd4e3e09f834a978713ac273899a9777163c30f85ec9347268c5e7853f1785268e2a285411775267e4cf89a309b22ef24cfc4eb09a2267a9c6c5df17414e2e27584d109ce2772829d05309b213b4696505393c213544ff4ff5816e156a7f8cff120a615d47fa4ff18ada15ac7f8538985be0e3a9c3c2c304e54e1611385b2a707044489881cea7031a5487a537f8d62091c2c885caa4034804370537d8a8e48929bdc5cb26f3118c1f752cf8c2e4b3a964d2c90ef54dde28089c8a6eb14244e44e178d0a172a6aecd5d0a6e14e45624d5d9b1614ec5754d4d9aba17642ef8d4c9abb385c2ee8d5ca6e70b7c9b8c20b1cb54dbe41290689b6315046d8536d8a72297a9b5c10703824b329b4c58f1c254d9e2a385411b814d969b28de10a6a2bba9b2c5310a722b8a9b1d36314a614d45e253638a6214e45285361860e43d29afca970a622a629aed11d089536ee2a38dbaa6b7165c10c85b0a6b31abc34548ad915a16aa9abcbd70a7229722b3c37526aa15c42b3839123fa438a9aac37520d24b7c40d856920da438a9a9c535175544ae3139303225647ba984c61126111e663778798a6a330b42988c2ea55718549554d799af214c429a8abe9af335e429c8abca69f0dd472d534da60644ac9a3534b8a762a6a9a4c53b15f12b6629d85330a6e2b629a3c6270d3a1b7a79dc30710223cea9a2c5330a6e378a4d6c10913594bee8df92faa6870bf432d53418a8a1b7a99fc53714d94cf617f8660a67714e46c7508d8b6e16c41ec908ca6730bf41d048ad915a0c8299bc53917594cd629c8d90a37f46fc3305333a4024b528e2d1c50cc14cc6270932f89ba2ab2996c53715e14cae3588350a653140447253278b223dfa992c53715dd4c8e10590f3a1e641a2990c53715314c7e29b8cfc8fe31aec40e87f10f1616ac24a8320a63b14dc529531b8dce4c5298cc6b30272130a98bc4e120d11d8617f8760a62b1ab435f53138a061af2988c2d70cb54c3e0ec8582a61b082c985c30706393f6e1df8fdaa6131b9c32b5307840a48a2982c4cb09ba36ea981c58f0c4e17aa484c9090cad4c0689585ea85ef0bdc33052ff85ea4be2966c37525990f061e085a2a5fb) (ReplayFast.packedGroup 6 0x7462b781d0aa93176457955478d8e1b6aaa2c5412449129634f84a50dc5550e23b869f232e151426384a4a707039c0d59382aa8349141d98030aa7f0dec1858358a90f1664a43523b88a648eaa9ec6170b6d373e07980f70a51343e31a8ef698e7373c51384cd1b4130466878c7306f63042872c0c300d13c2616782789d1341941b690e49c9f47f47844e4d9c9e3a240cf8e4c9c9f06640c98e4e9ec33d847c581951f25493e01e8283249e3a2aa9dc363075154e616a8646a41f483c0ad814f1f8131be0198c6eaa6f03b4097553581da0622a99c1ff04e139ce0198e72aa6307fc58f552f8066019aa96c0fd02890d6e185835a85cb0abc17247bd8f7a1c7aa95c6ad0d81395e0698e56aa5303e409f55278092047a709cdf71b261374709552588b60ee41fb476b8b7645543b587f90bc1286e50d8d0313b2070c5524a1baa4a2bc40e08a1aaa4b07240e28984aa4718448a654ed8c1653b219fc05f00c20cfaa90d0cf04ad547e36c8660aa3b03c40a050f1821643c2a8dc5550afd546609c817ea3c703348f18068aa2f0b4c322551588ee1fc42d390f2aa270faca2390faaa23113c236550f80b208b2a86c63b0b954f6e35593da9d970894a86832b0db21b4c76585b0aa1b19f434386bf0da216c278cc4d11e31542ea24802f022a0cb2a84c2250b220cac36c85b0a85b1844112935b20f216c419783b700ae0454017520ba4161b8aa15c6890cfa130a5a5d42d16954526348942a8fcb15340c491490fc9541e362860d22e154162cc85caaa070d8c764550186c653fe1128ec8a9fb091c12c54fb80b251c2a2ec6a128b953e629b8ce2922f1a8448b90e2a477035491d520780ba481aa7bc7d10f0d523601a80e90326032c0c4948d00cd53d60dc849f28d5471e1dc90bd238e16641fb42cb811e0b2c05f54f381d206a40c4420184ea09c410085fea9e303e4925472f806a1cbaa77c493078d4a362fe928ca9db164c30054dba9b61eaaa75d013066e40faa74c69921ed0f263dc83c8a9bb53741aa54e786124e02a72d0d91985538e94194e1a3fa518aa6fc36d29ad53761b5882ca9b71e74a6b54d9821a4352a6bc30906b5535630e8708a2f3032c0e6917900cd534e0c1918aa74f164c30593a6a9a300dc86f54cf86160db419d54cd86ce43baa65c1492995521e3049486a9770d8c83a4d798c224eb256ccad91af14abe30d92ae9d17031c7454f6b8c1a3daa0b1c0f102c5437635686e9297515460d490dc84cf099c2a84827810a209aa65c1ab28d553261ff803900cd001e03280070469531e02590e687270e4c66154c585ea087413054c3809201fa8b9c36722e5530612285caa97f16bc9ad8f5ea97b0d9c36d54bb8a0e4342a5cc145296f0c5419654b5861252ce08390f4a9630b2473053d3a7a6518a8e2d1c50cad23ae2c888eaa95f01f409c84ff02f94e1618c83170b220f7c7af9385288d3ffe7d48f4f02963f027bcc54121c520868158fff1ef2208480954ada37e061c32b54ab811602442245345811a024429649fd93fa4d12a54d1670885529e17f8258a94b2f5c26d928b27ae3082a51c13b06a152861279460a8a3511ca28549f826a0d42a4ec351069e526e1218384a9330bb431e865aa92f18441ec93aca92b0bb431c865aa9271ac4123937aa923099472f548f8d0e19e41a7548da2921c329e5c4e1099634d29b3c5c50d15313e29e8582935f0dbc4d74c219842313a6f0c057023d36de9b38db71bc1319e6338d18a4db1acc9e549e9a4da27a2a45cfe50cb950ae1889192a5a30dbc9689194850f0994143520da856132c2708ccca413154c0915185a4123d0c9068f3c9fa33f442f6477da30a1df2a44c27d071d521e31a8600a8fb199437152bd84fa397a82ec6af2579407e3e2947c9ffb41748274931a03e24c47fe5485a04640ac13f8f78a9073f9432d5471812251c2a40c6d30cb1417e363905ea8ff0dbc1ad505fa88e3f1a82ed05d0dba417a9dbc67b276d51f6a1487c0a8f70b0c13a4fc788fe3f1a1bec37d0a5551e616182c90c0151de1618270a8eb01642d75289807e4a22a39c0f9027951c61d9802ea77f4efc64084e119214efe26e93bea8df0b541c4546d817a09c2a35c0e7025d0b361668278a48b49140185395827e0d42610d39509ce3082381c703063951a623b8810a8cf4afc296546588c20fc288bc6a1222d319e664836d18cd518e1b78390a06b164c30890930c0a07cca26482b90560d2a7fccff920aa0e3481a5461a076196aa2fc0ed249151769858b59222d308660d8c2109ba309a464c695119243a2a2dc265286d510635894470d154e8ea2093a2a8b30dbc5f754578ff617b29c5c3b128913ba67748176a0a74e2c82953bf89ce31f29a2d3bf268951561a8945381fa1a2aa28c6b32579513e2d8868706555136302863904e1512e59884dd165951261898315005d511e18b8319005d27864f089db09d6347a4f0c4e509ba2782838c69520e11c2634a8708a79f0b4c12653a398f20dec60b53a1a0e60d326dbc5451b6d4e4e9d19393279e363a947c6b309060c64345528ba892511c9d04d01993646545dc4cd982720d2a1aec36f251e0d725f9c36f06ea2fca627cc4f1871136e9458cd919d6136c680528ba516138426e8cd0a893359c6d784db1c1d511e27084dd1a91300696a8c010dc1))))) (q (q (q (ReplayFast.packedGroup 6 0x240aad5c04f024117a6a8885e90f92486421055a980ae0482a2cd1ff00cd4dc68d2846ca583014c9fb50b98c6a5412859c97d1586042c52b49af935e26c24d6d2c1135a297a7ead0b307213e361b7959497ef0dbc1ba8bf69eeb0db49b84f6786ea5162679cc3b19360db46764ca39946310c1b68cf29ec3348c2998d3897f70dbc5fd4e7b81be02fa6f3c057217124de34d8de692530bf4130491d848e097a475c091011e39ea445c26505be3a22442c61711d521ee83490d320c921de7b38f6090c708949d84027918e009c44285df0ba621dc431853b11162472431c863259e21ea43bc027110a1764494853b10ed221649b853b1109393e7279282928b008c00d811a9117024404583d308890df6045808f0da21b4c1544027804e02ec048808d15b21b1c1be40278176009c445834107de4ff41fb488b918e222a47cc2f50cb1222e44588a311f256a2445c88b11fe25147ba8f8d12c53dd64b38969017602e4045808f011a179c13286210c8e3f540ce8f74ab5302e41c289451f1a246447f896312ce02ec05c808b011a25a4323862106de3e047f0819d11153e363068e9c929702e47c649458176009c04683f7241225144a55457850e0994a2b8776a92342aca4855a79fd6053c7df559d82963e8a9e9c6d30d7d3f1618493d29f1b0e24ace4f6983823e347b481991f89569630b8f028f3318443cc55a38c2e48a2ad0c0b90709242e05d80b90122023c485559f832a073aacec08b011e213c1b282f11e3a1b441534f1d86ca3c72acdc8c71ca1423630b908cab33459c2235597848e0bd412c5595ab2a2a1429b8a7eab2b14e4648c53b1921564e01584852b230634296558f99c214e45495325a64a2b22ac6c5390a6e2b02ac5d58b0a6a14cc53f558b9506562629d8c8e994b562465285391505562629a8531150933d69af85390a6a33d22aac4290aaa149aac3c08f012239f2ac2c367043a0a8aa00c36f2802518aa6dc36f29b6518a4cbc0dd23c125b64cb89b3021a25b2ac1c6cf0daa1982ac0c5cf144955fea108bdb0ba62f72abec0e7037204baabdc5250ab53bb606780cd1dd955e689a85ca83df07a40f7831caaef0bd494255719ae202faa64c24d04ad4a960db946a9fa7033ca644eb583b241d2726cae30a662b2259cc2d1070922ee6a092a51a4105e60bc88bb1fa62ce475a86cf0daa198417f82fd295a0234045886303c63932a56c6cf0daa52b275ac68f09c217742738d8696732ce40bc88bb098a1b3c36a857f237e161cab885571e263ad2abac5cf2ae7348c558c53b156155c636786d50afe46fc2c386610aae39827e9cfd32acf101c20684010d1e3c6c721955f809a10929fbc68f08493f4e34684911a5122ee7e984910d1e1a3445d4fd38d1e12447e985dd0bbe365a7e9c68f125b34842ec8d26917736646d585db1a5105e659c868f0d1a1a440bc83e5107e22e445d8a1d125a557a50ec68f0d1a24f245dc8bb143935c62ab8fd2943b0f9441f83e1017e35c4ab348b9898a1a3c9fb84e52ae2559445c8a1d0ba6287aab8c4e509ba55ac2e78a10a7ef131434795692aca55bc2e793f71b0d55be6c484eb13e924b64968bdf0b9a2fa2ab6c9ab04162882ab5c4dd09ca284aab3c68f0d1a1a444d288b92ace260c709cac90216297245cd5690bb2173c45c483f8d2220fa646c4dd09ca285a49ecd991b5617346d0492d8d1e1a34aaf810b145a22fe2e68a2091731394512417996720f940bc868d117222fc2488da0917f22ec248956891771b3c36a91be917305e445c88bb117e1b3c36a91bf2acd22fe3468491159122ee347868d0d2224f245cc5cf0ba622e436786d5237e55a245cc0b9098a1a3c36786d509ba22e445d91bf1bf522ee347956515ed22e6262868f0d223234086956517b905e659c83e1020a1a3c34888bf07ca05e445d85cf125222e4086887691771a44496887b021a22ea0bcc3e5098a0f8434780bf2aba35c4ab484dd1c2637ec2e781789c271a3c34685d30bb2384aab4c68f2ad2174c2ec8d92aad31a3c9ddcd970b9e367a6b8c6cf0daa4cf20bcc3e500fa0f8436786d502f202fc7e9933d1c0505e61f283e10d9e1b5425f81791cc202fc330955d1c053236347869109ba04345e848bf8d1e1a3434888bf127b36645ef810d15f122fe45f8b39191a0f946b848bf8d1a1a4445f893c9ae31a3405f93bb1ae1323659c8c8d098a19b436786d50ce6118cab484c3263255acab3866105fe0e0405f556baad61734ab7807d2ad955be346888aaadb1b3c34686d5017e55bcab880e12ad955c634680e305fe2c22ab7c6cf0d1a1b5406d956d8cc22c22ab5c68d160155a603e8105097e05f26b8cd712acf1a3434895670b9a36ac0868be8aacf1a343488da1021a2f9275ac6d51d6935c658085cd161132361f28b398d1a2ce42488d7497530bb4121825e9673124434786cf0daa1a446b68ba90bb2173c6b98d6f1aee195c330863505ea0bf46b88b3919ba082ca2d8c8caacb1b3c36a913caac752c432b513d8e6644f4890556189ca2802aafc68d0d22289c0858be4aabb1b3caadc1d70b0d5566358835486bf09941af5557895e1f021dfc3bf0a4610e2aaad43b005d554e773852caaa318641149228aa9f088430c85b0aa9b03740ef5451a8a200baa58c4652961552e30886569e8b033406880d51e89) (ReplayFast.packedGroup 6 0x38b67148e2f0c3e38b2ad3d5a71e915976415813caac733b40868aa49dc33b842954f6b8862554c243811b00ae013c7b5542f8c0a17fc696c2cf0c912186378886093bb277426a942e93bb277426c84e51a3527764ed84cb13b927c6ab1866089a7134c6968d1f13e2135c6b5565b80ae0f6ab2cc22f2189595e7f38fbd029e3d1ab2ac2572ca70b441265651865619f486850dba1b60ceab27c539146d59360ea963cabdb182caf6564b861620423dec03f078e1ef404c5647a6761a1485f456986de43a441688250ad2591ab24c4eb21d115c61b786952c8a1b8c41688390ae2591e3d894629c83245c41888390f161e743d88e411985591629e85690246060ca6d4e41a8c63904a3f485590aa43a2b21d1570b95465e1b79196ac83348427289e2ac7f176c2ec8d66ac7b0bec1d4563b9b5614dc705548d82aa523247cc10702162a4a351c6e711f119ae2c586a30cd558e62189552ac6f1bac1b183a2ac6b0f4ca9e4931812609fc498563387760fbab18c01f0052046ab17c0b503b958b6014802d211a0f6a859c0571d0d269e859962d021204344d3562d93ea041c5d8562b81ba4722b14c36d06f6336a898c1571cae44c4722562781d21cba3d3c4550f4d58968db81e2ac4702cc0f15621847e43ea96dc0f725b55756aea834aa1fb075487e561f84860dfc66c561d8bda24441ac561b81e6441aa5fc6ed22d93fb650d81e11fd950563489449248a1a2a604cbf31811499e16482c323853876302843d0551383e6db8e0e9a9f353c9338e1d0bba175c7084e1da4ce505470e52238c1a488aa0ac5a524ce50529d6c02d04e209dc1679256a277184c89d52d78c2a087c96b516d8d8a45b286cd4bf26b63ce47af93ac8c734c2c86c92d485ef1bbc30a82f68c6f18e431b561986c60cca1ebc59107ad58561b1950300aa43bab09c311022e0cba1c9c1c1020e0e4a7e7c311216925367e7819b1f35199633286950d2e37ac34c8db907ca1a544a68de50bba34faa53c7051045524602a804b02f937be2d886d91d91253634a869b18961a5c9bf8dea8d270c4487d46658d321a5c34d86950cca1a4c6dc8c4b1bd62534a538bcf2c2a18d46f79613276248dc1028059138208641f58b4d005e511c09d831d069e1e241b594911959584e34a8de50d2a1a5c6f586991b721774b0956158d2a58546f9561789c23612b0ac6950d2e37ac34c8db90bbe584e1f28d3ea94f1a5434b8deb0d36312c18894a71be61764a848de4a94f1a544a686971bd61a6c62586991b721a4c31e863b0622091c1a883eb027602fc9f494a6ac23186ca5e560f86ce0874764519986c60c44a8191990741583629d8a96955714ec555556faade04240858a5aaadf2b1c0838bb4aad7494c55e81071755494e084810b14a1137e92984df09ca13ac6b55333aad655ba94ac09108ba02fa6e0c6d10db20e8226fd2531b82494c26f8d749bab14fc6ea4db39b6615146ed4ddf9bbe4f646f94fff9c0615047134f83a52a28644fc84c7140d3d067ff93331f0605647a0533382a6053479e5295a52a4ccc4f8529589ba4a52857d0af0ac1483e38b880683db0adc0f64f43a41e3d0ab05c18306ae14b420c912aac130c1ca59473d8d8e52f2142c2850e7a0c72a5ec6912979581e30c85b4ac0b1874a7656038e620442b00c0d112c10d1619e849f21c509aea9f918b04d60d140c45467a8ce14a2affc37b061604a426c88c8abfb0994a9f55fba1d20dd441290710f624c4630e9311071d57e61b59070a8af0c1c878881d20d54cee2188eb2a64b4c9429d933aa4c31b4422151578d0e19e41a64a0b8c3e163ca2b49c18c32088491449af828e04748c2474d935e282c1ba837b13811c9e0248ec680131144064852103121d348ab87270e3a107c00480989d7f034c75f4d5786c643ba6a7cd4f1aae49846b155f78c86192422f8604aaf715e4abd423b8e2a1f4411d4c1383e2304aafac3f90f8157ce01c83ff00d157c601380be9c6700e41ff8e32abdf0b240c355ed8b2616d2abdc45d2af557ae854871100d544ce899812e87ef0b4c2e3824d07ee0cd424c81328b9317042e4868aabd3158c2918525217d4d9e3068ef68b7f16fc9b355e78e2a1f4440655e588a60b048b155e38196056c03355e1804201fa899d13323b5577e20580cf08a2481aaeec4b70a21576e0679206abb3118c1fb55d7889e0eb421055d584a609a2ae9c6552a21574635b8514ab9f0eb4022545381f6514aae6c1512491572e00a8017025e44dc11a51ab810e0ae48b14c13982646aaae4c03700d1571e00e919c80d3033c03455c581aa19542384775857609ac3ba8630877f11741df41ed810e07b2ae1c27d0ec54eae29290bc9d373a6c11a5393a72627864f093ab09da139c4f855c1865643bc02a811aab7f13942758d86ab77185417a9584997f25d4633c53312f1317eadd95bd1822173c6334c11982232fc1b68c5eab7b316c685836d197556ee9d18fbb897a173c5fdcbfb181e0dec6384bfb86ea0dbc5fc44bd98220dd45fd44b5896a12b434541fb897212f40fd4a0b935e282c4ec46458c8a09824d7c9af137d3d0e7f68f4302a63eeaadcc12315b156de9d18c66ab6b41a462d55b399d62a8c0868b94937326e44de55b1935a27eaad7d44722a156b635984c29c67033c71995108263053c09849038186)) (q (ReplayFast.packedGroup 6 0x3244ad8969b2d292146084810715d62ee21c9c9fb10a25a54085969b159508ae54c8571150a13ec27b84c506ce482477a81830aca145c24c839313f608ac428ca5f148e214c42890e906de5a1c41b882520e211640df81c70f6202c415a91ac84570d9c2b8920903062a1426284fb15323bd427b83930aa61b5c64d8a8f157243dc34d8a790bba08ac57d4c9ba1d24e04b4d881d0cd20c141838a7f14fa1f4c24b8a61078a27a49938a8693f726144b5969b12dd0e4e90481830726324429d89fb2d362712648c53b13390e4e1c98aeb18a314ec5dc4aeb838220dc29d8b7687270704369855308fe1b6429d839321d220dc9669381104a2fc418287b10d660e447bf836b2d310e4e7758419193643dc1c98cc31256198c16b878f1b5220042f5861d0ca219646d64a99ad3e15c454284fb06ce13dc904855306ca11fc6818a990d662bac7bf4b6b96d6384c0848107176d2bae77a8ef315d52a6608e838327463e8c54c8b6b93f2260c08689aa95333e8c77a8fbf057a052c0c695c71e912a1636996930ae35a7c1b28367150a4cd454c8539264a14dc53f857115252a6629c8a5d18a213745264a8586ce32d454c8c9115092a665b586b306ca5a7c35793351b1e14ec5778a9915d229b42e994d315da5a3c2488cc29b1f2dacb4f86af0cf2363c6c4954f0b9e361a5b5cb6b26692dee08395b096d72dec1b2932106ce2dac65a8b6b06ce4c7429c8a4c96d72dac29c85370ae229fa5b5c47f16d614a429e959524420dbc18490a52d0e20c441c878b0f620c7c1c8849103262afa5b5c18316d614f45bd8e4126694d5e64b85d3192939061b283671c8214e429d941b26ae3382a0dc36717594d5e85295949c8339045298a851532429691091a929ad39069908537149a15c4aca4b95972a0dbca3e947e972b56cc6618b9496d75a7c5b593249a072c3429d8dae96d711fc77a84c316d613fc209836706ca078426281831a06286c08e89af2b623e3a681d595264215a4b4d8cb5a63a2eb25bdd69f26492dae77a8f7f08fe2dac29383b9268a2dec10f944715d52dee23f90911dea3dfc5b582470a4e116c2619597069654e45bd4cb3a0e60a82628ca5d2836297a575c6d70d9a2baa5bdd69f048e145487d868728512dae23f8ef5098613140c1969f06ce31449ab8cb317b22daca698b7a99670d9c9b6836706ca506a628c3652d3e13147208cb3214a32d46818c5129be434c83450a5ab2a5a6ca698c0c9967131423f8cb3214a363a720c517093214e4b528a8d14ee2a8c58696451c815a9629c96a50d361aec40e879d2d4e2a3ca6f8aa4ad4f14e48c5935514f55a965308a792d36298ab51c36d06b5506e29c8a470ad22922977d2ef2835429629d90a5264a14dcb4d8af0ad430dbc1b68a78a14b2a8c8528a62ad3f1aac9e9531d8a764c7299bd33714993e367c69320a66b4c049968acaa60314ec99a46e5a6021b9240ac47f1029563e5e9853914ad4c86ac7853b26414f0e343831927855a762188446845711fc29383b9268a1b3436c969d232248a41159446ad3b11fc29381231dea116c1dc95ad0db20fc420792a8ad374b9ca6b56998dae1b342e48354ad2f11643f64837906e43a2a69c6a106f620b435d853d103a048c3ce94d2aac704344e850a58d361aec87b881d1036558c3ce906d06f6462c85290e2ad2b5a5453f810b12dd5a5608681071389205640a85269c830db41858e4125055a4e2a9857ead23154c96c568f86ea1a8436986d90f121e2c83687ab0dc20e3c30e82d70cb133fe64994d9150d2bae2e48350857b3e8c7f581491f7d0ae615e82b9200d285634a94b492ff25fc67f8aeb03822852b46ca1713ae07144c0568b92e62a440e48aac902b11fc0918ef510295396a729220ad13064ca31568786de20b2b42c18d24115a0e2598ef502455a066cd95bd8a762bea5fdcbfb2b7942960c190a4a9af0dbca6b567f992614ec54352eda5da2bda89bc35b06b254dc89b916aacfb03ec0a2567b8d0e19f4341868903fe4a7478485caacf3114c86f4c438d361a5462156659b6e37d2acfc1a92b3d46860e491a0a35f0ac48d7548d83525232098c1ab02614d0634f9340ab2710b4ac951c788b6471a7e3c6851f8d572620595c8aad3186cb32473d8c361cf2393c1730e4d2876ab48a1caa5f030ca9750e580664392aaec5052ab94a3622f928ca9eb0534a7a54f3832653ca4eec6b713b93aae3058eaa9a1f182468754558d8a118c36390bd2a7200c2a26c31928a94ede304944ca21f031c8874fc7890a4eda036c15b00d931fe00e8c7e93d31b1c7e349dd8d2a27a2264c9dd09914bfe30c92fea4b7184c92d52b5813e4ad23f6c7ed28d559de3e084468c8b191412f50e780aa439aacfc0c52b3d59d61628e60aa6f06c4a9b567383e62c7ab38c39507321b6ab24c52521412a7e16785fd1e45275630b83d3088525fe4bf81c303922a7a4bfc97f13a94686a3191a12c9159be3cb833a92271a3c489566d83e63c22b35ce37082d59a6185886eaccf1a7c1b791ad23fa1b8ab32c3d32551434635490d0a8271364a095663a99e1d8c8324bb385a6097a52cca590a762ecab30c1c120d620de8d094628fb31a7c23b84a30fb220da97cc61906ca0bc497c565f9bea0614586502da04a3dec13f902c9c4b597c71286271c55597e31086231c45) (q (ReplayFast.packedGroup 6 0x2a142488aca950b1264447836d16c22a643ca87ab030a4e6c1c78e71045e0b5c4c2c20504b1223e4478c5114bd223e1b684c50aca23e43ce835b0aa21244526455186161a6c2a88185032655aca008e4f2d2e239a39fc6d3098a12645fa873f1b5e0434586473f96d6051c39f94db1c9e223c28d8ae28e7f0db41858565037a160c29e92832406245c41880d10356532c3ce878506b61d5c44781ce80e726641c9895906da0c2c04a8073068208ac24c83670e7e2fd418f87890f1641b43c990ab0f5641941ad927d2cbe1a847e28c012506445c8d6845905760544a2f473f93320e4c4ac822b0da60254262834109320d9c13d873f15d62a140de899d13092a16262858691f31b4c3d58831072223e491049a1949614d45cd48fd85ea457239fc69b06da0c2c47e831f0f121e2c3c990ab0f564e6c1ad8391071e0ac42a880ed02a2034409791370e7e174c8b0499987260d9c039822b012a0d044cc89a116c614f45428b7b29ca29dc29a8c4896f72a145ca810d16f630e40c990a496c71b4c2628583037a2d8c5428b7b172b12445334b7b821a30b40c294da96c73f145424b6186161e2c3ce831f06b6061454c4a8596d214d4522496b9a5614ec55c48e58da6547a039ca8511ca1b4c994895907260254115836706ca01cc4b5853d098a2d8ca3181bd16c12d8e3d587a90f161e748369221172a3934447c1851b0604345e6407386ca239404a84c5150a041409c86d902f62ce40be888f154a50ac2ab8073017d2a666c2810d179d2a161158b6312832a1454c488f9282223a5b1c36511ca0254262836716c62d865b0831915492d8e4ac839311ca25ac36993290a7a08ac1b381bd130b0dbc7e283910f5241b487c8bf492d7239409c8095098a0d94a158aa491cb025411588e512d62a144c28acb09ca2c324fdc9ad2b622b2c0838bb892d70d9c115809507262564472896b16d627ec29e836f21f220e43d8946302ae068465f49fb812a13144fd496b92b20e4c1b3822b012a239426286d312d6267629e857e92d72dec5fa8b63133a14ec4b54b6389ca2d8c5264bf5979a14d452e4b7ba9ca2dec5f6c9f90a76260a5bdd4e51f8a07047264b738a662b8a5b1c36f038214d45e694e121f12bae5758a5e91cb1b4c04a84c511c9040e09d810296c304e40bd95190092048259cc6d32ab52a9685a8b3921f529ee66785dd19ed1ca63208ef687ef14ccb06439386ca08ac1c98a970a76337a1c9c3650a6a0e4a150c53519bd025604a86d309f615fc2c3855703ae1ca4150813902fa0fdc36c807380e60ee41d8844280e704e41b282cb292201cc023946504960d2c8a28cb287ef075caf842cb8172511c1fb42a186ca0d9c1659145070a41cc16890fb063256ac93882a0859704e41b386d70d9a523c66c928f05960484ad59271003659d415049598456562a394c09504560d9c1b283410e5121465b08a61021a2fc2394c6d3070613ec2c381bd0afe14f40c7872912b229ec5f68b7318f231ec183869b10a220b24acc95913332fd429a8a6092b3393c5c18cc9151e0c1c795869b133243d2394c1bd09f61ca44ac836d1e563f74a71965e92b31ca427d89591343312c29a8a78933304346794959ad0e0dbc53b8c49030a3f72394c7291832305c5318b630d2a20b41848851a1ea0434a21472989f63f6481f833706f6061467d4571866e1ca210ac215043e00ba19bd6a1066e2a921fbc6b3229e56ba19bc37b14c5025662784bf01290676ab589ef021a268204ac85106ca1b4c04a829f026707742c340958456313c0c7855706ce04740ce857110a212641b286d70d9a1b4c36c827b0b0e0e9c06080dd01b203844ac83f71f163e1479f8f5d012a3e6419b81330e6e483a1fbc1fb06de0fdc083956287ef14d45c541fb96f65a544cc40958dae1b347c58f851f423edc79f8f5d0366017c1598033012a3ed492e88071f721c6c3c281fb07720fda627c85113f52dee083810916ed0676627857110a208ac1b38365031e2dec0ce8c910a6a283a648c1c1020e33ec0c2811d1f1506765bd8851033a08ac0c78c4f0ae20d9c7e58185141e041c08e8f9296f708ac5bd8570812b113c04a419d8ae208ac36c86cd0dae0d9c4288c4f074e03640ce4b7b8a6a32b20cec18f023a2dec7ae819d1f15313e2b8822b06ce2bae29a8bce8ae308ac1b3897104560d941b38a99197e15c457583411c992a6654c8ae496f32ae42ee8afa953314cc56548f9837a313a428c22b06ce13e442888f9153225c47268cbf15d7562c34a86bb103a1e2c661969b2d0e146cab54a9991f2214427c836704562a649cb81c115d632442998b789923070429a883717992bae5db883716ed2a6654c81c1020e3f14ac54a9995322dac08696952d3606144f74a998a7627e4a7389c491f308ac47c8a858a7614d46c24a158a6a360a4bcc3910f561eb43c5881f1e6123e6115836711f225c65288533149923e61b384f904562b2c2998ae312f22a0c332925321ed214627c822b06ca51141b28367142a15c654b83938a662a4a115c36706ca5a7c2b8855304560e4c4fd84c510a22a945518a7b149225c418488f9270121462628851142b14ec4e88b8718d6285467549fb8da615fa428c53b19d90e4e2b886d309f65a4a115c571150a13ec26292090306159428b849906ce2a64115839310a2) (ReplayFast.packedGroup 6 0x1f94a448127028e25ac874881d0f3a53848c592eb284f4b7c0cb8826a5d72a4495bc53b1995049e34d94891f2643a440e881b0f3a1e4c8e8830b23160cf495b92df024e065c4b952b783062a44a1381852412333a093d2df0382049c55351d198d229f497589c29f272ae466d8f9313d51f96532853b1835049e185906921fe2fd441b88d3104e207422c81af234257fc093879d0a661f94a3f4827861641a487f8bf5106e234c40e882508b21e743d8953f28fe46b415788269f6b06bc22c862b038e359e29980b09aa306f46a84d5989ca3ed26a8c53d2575351e13292b29a53151c23c8d289a6704a42a389169a53482c2d393d6904f03444134c8985e2548495b487f8de221fa464c37b06161a5435d90f51192207440d810b0f3a1e4ca8a91372735309e55591d11ace35446b18c27191234a4350837b1a8e1e8c6994d4790721b84956916f0c3a35644478d5e9a670dec350918b2a7e060c13185371a8e4824b238d331abe11dc8b7858d2c9620c28e8c92d23a2539e29d92a6983b13146108c1d0aa63bac1dc8814a9cb166499d54e3a3a23482a70d25318f9537e1bd830b0d2a2fd483492e3103a206c41290ff035e1e743c987b108b254fc19d91ad01a207b268ec61d111d2aae5558d1ca9b70faca2454d39aa658fc6b254918a7634a2993d327154d190631f8641017d52261ad8c0506b658a46344f678c7e116c77b435b86b60db47b38c28a8fb14d469d4c1f8a6a307aa2fc1972d1518ce1748632a8a702d4169807f04b5513e05a81e2a88b02dc0ee4ba5974a266c26c8b98a83735444f184d91a5d5036a238350a7ef097412c80df00fd320e6418c88a72f096473d825c866358c4198536585f61dba993cab709962aa298cc1db0b0d4ba6309913ca5cb1a4489d52cd8a72347a93dd27b1a3d48760e0810724392ab629d8537155949ee29c8aa6a4db14dc6a0525d8d220c44b1952538a7629f2335c7910cd5483e0ec84c8a3a314ec5574d1d954e14d468e50a18c264b642c3940301b23f7c5428021214146be29d8ab4a34b186c9724aab8a662aaa899c36305e208748994c8399061764643516180a63f7a351c6150d45453e185869b0e8544ce42e82611d1a0ea286dc3d91d5542d66149323166d3a1630684312676180c2cc8e84a14b085c9f4859f19bd42561319604890f10c4848852b090e0632839c61708950e961d291aea0df1bb432b506181e204fa82cd453027d40ce33e86be845308a430c944e9fbb0d8c7e5c6f103b20e8a430c61710c13f1630688609f6f48e41d44fb5821643da7ccc0ed1f313e8601990de9f33145c0c44f9383823caa7c5c22524e93e161b6948920c93e0e376915c9eff53ac7e04f618dda1854a5e4f3fa4461a148484f3183aa0ea2738c5ff0c0a0b3ca994e4d87a6473a720c12928b938a628086ab0d812ef618c90b496930c243c59195102208142c4923e8feb1fd45a484cb1679092671487c1177a09247164e2f8c9e195481b4e2d8cee4472714cbbd0116091403b83ed017d386694e82a2977b091403b8bbd2be135366a68e1925d238aa5e2c08d017d2ef6124845b0889268e4d18bbd17893886367857e9c171b3c36b83a8849309440268411076209246f88411009a0ec4128941d07e202ec05e80b700fe04e47104249882201341d882510492382c1f880bb017a3886b16824c9c17104402683b104a237c6ad183da84931044026824900fe0134208823f0762091c82c941d04a6120ca3083f128ca4c6428084fb0ab238846f88e0b1c5214dc2ef8da09c53376c2998d889c1737a42988e029be338a42eb8e0b0a6237c2714c5d326c938867b08e211a7614cc6934e218ba64744694424987621044934804d27ee02cc05b944707e20fbc1a782490b8244446c74e13a60a35b2621c6991885381e227846b234a026a6ddc6150e65363e936945089bf137c7c14cdf8d8e1a2c242c487090a00ba664c5351b01318e6318d1506da331265fc4530ca611c265ac0f724e132ce2c98729285d16d693895a90b6926662c989989937075c0714c918a7636aa645c153226531ee831860098a356747a4485d86ce2172627d2c51c0d31263e291270699138e26584e2988f03541fe95d298834254a144c2b811e49ea605c085181515c624f9536866f15c419b8a8e977b2f642a38bbc983336ec6ff4c018a8214fc69a4bf5a0d241bc96a4bcda8ca4252598c4e109ba2cc24dec0492aa926d623f84c28edb09fc3b649a9aade260408689a8936726cc5e689bd099626d25e6c4cd09ca31024d9c9b31856136461c4b9b890e046a5cad0610ca240ca5abce291c5e17347104b5196ae2d742e68b5096f7021c157916296c738947164b618dda198422380db15092bae62392ac953319f434385ca950b111c92a844293330884b0349598bb62be247cc6d30db21414a0689f10afd223e21893668f371684101473fa1b60e4228dc2f50a351cb629a8bca8aa307140c283928a371b4c8ae439386da1e6cb51435b9ece322a115caf109ba2b2a04ac5412d0d01ce039822b15b101ce115849906ce159404a84c507260d044cc895906da01cc39f888f150a23e43ce835b0aa2146c2488abc8a370db426288f90f3a0d6c074878b2616010418584910e5a146c727472d898a1b4c0de81570b06044429e872d122e1cdca654a858e7e)))) (q (q (ReplayFast.packedGroup 6 0x4a9c01386b1048e0f7c89b941a8c7f12940b092a7048e1ac449685d928361a44188960f069a0d44a948c61027e416401480f10b322c7c31f853b192d18fe4a6853b168609946d244a582c2091c3588bd5125a177435b949f094a18fc3e08d371555129612386b1293e009c93892ef09471a44188927b069a166c9664161925a17645ea94250bba0c6c0b084a31a6218fc5e044a3a54e24b42ec94250946041c25249d78a6a32aa252c4d90bb2439c87b8c968947275c49685d9254e14ec4fb447988f21ac425285470d0e128a4ebc16117aa4a9c12386b1125a17642ee949f0c7e1f0469b947c82c32f5449685d90bba05846989271140a556c2ec94271409058649685d90bba2f549538a7d09c624b45ea92a70bba176453e942513ae14ec91789f71046209408381c10e0a1ec491391b907220584106820b0566478a53ed27114f94a9e12386b1125a1764013933915aa4a9c9768a5b07be44da953d2a7125a1764aa184d91301550e953892d0bb2550c4c0556384ca408a953d33917aa24b42ee86b70c7e4a9a99cc92d0bb24ce456a555b89ca35caa13d4251ae6042c91ac6bb244e43d440e85a90cd248d299ccbd5125a1764a1392ed2ab64ce452d555b8bb2260426c9543a1ce2b1aa90c78b061246542d3881093af275c67490e788ee042c34c922f103a1f4c8739226a84f2f5449685d924e24bb2701ce030a6e367aa0dc53b17692f565ea892d0bb214e429d8d8ca44b14ec6b9519b88ee151426886b109461a1c8ab835106d60494aa144a38d2a1ac42e5861d0946466c9124bc19ae62f045028d5919412e7e5cf8bb4a1cf16a424b4bd5925a17645768537158d2e7e29b8bd4925b24b46414aaf89ee04e403e951903b2075c5578243069646c412f4aaf804e278e1f080be925b174c4968b9f155d24b64f18aaf0bbe24b2557c5d315e6177c55789e387ca278a70bc027293e0eec0174d379f8e56424f1c9e319072bdc29d8d9693c7174c4f18af30ba62e7e29d8d929403076c17d826893c71ac42ef8f93004e385c4f18d2f1b96091c1ef863f0d2a327c89b8a01284e2efa4f1c6991c2e1ac42ef86b7004e091c873952129a62abc64189e3283652d45cf8311226e45242528d36a2931b1c7e39148aa43009c358824707be44dc34c95212ab614ec5d7555baaaa1a6429d89f3296a324aaaac4d9099627caa90cac114aa25eca75cd59150d439e70b85df1f2618fc4968aae8c7f1ac4123949f03b2009c1ef863f0a0a01f4342867f0ce2097487381809c2f385c835cad10a7635b270bd06b0bbe538a252c54708f20d341a8836b024a129216acef5070a14a416a8e1686ab1ac423a868906aa0494253532f8a7614cc56d526f8d6253aa835c2470d623e4c938952124de2ebc67189f3134a2b046cd81c109b241ac9c0932f10460c141b5870506aa04940ae526f8a762a6c9378a54aa4349c499cc2470d620c441a89339053e077409f91b101e2247487786d30826161aa8fc53b14a949be2658699063648bc4d2881b21ea4334182853b15f64cbc1b58355024a49ba938c3df048e1ac4013850500fa247412e949f27d20854938818120fe53ae16382c92c85527e18c949ea2fb46548be91aca99b0f8c05f549186de4cbaa2fc5371b2d509e6ac8d6ca56f1ac478c91d10c3a0dacb21463f80fa247417582470c7e4adaa00c5371b254efe0929558a70714dc4f95067a0ce0e3a9acc53719254ce6123834b0d6250e41f2813ea65f43a441287b120e24bae328838e90ef0f7c12386b1004e0c44b07834d06a20a7c77a81e32362247412c911d08264fa40788876a26f0c446ab913725c303c41a852b78d624adc2e552cd98c20eeca4952b787c6191a958d44d272918fe3588247123a172c175863f004e097c17d80bea55708fc10b825ca4f7088cb09520f9a82177c6fd51d18a8a13443845137a7d2540a7b6cf6d1b253e4eac68f7995ce14ec6c3421b86ce0c44a66821b06553db629d8af2984f351429b8d268b3b4b6c9ac44818902167260fc1db2c793076079811a956f2ab493d492d8a7624b2559cab514fb14ec6934a3582924e0a0e5c37b1ef215044188e4f24064f5c3ce81cb0dee4192484c12711cf524455b48178c6a45323f3d11503bd15363768613121114ae17e9284824f309c093852b0a9a239c2628aab2d22483c890454d898a2a9c2a684e50fce3db2295c96b0fca14ac40b48e7955a4b32295d0e9103a1e748c5818321fe14f455581230f8214aa40bcc27024e1f944b588170a7631f240bd0e9103a29f41bd90710c3a4aac3ce8a35231654fc132818304c62accb238aaa8fcf0764890458386c64ce21c9c553136907163768582824f52246138127183a25ac1c993bf27264a6426d88bb028e126460f854d038a14ec68f454da65e2a9a1c9d48929c244dc8e892b70aca13147c9830b0d360e44727940111ce0e4c39f87ab0b9e116424f8817030a1e742a6953f0fce45ec8b551d1a26e14ec6905137898a2a9c5578a9109ca132c60f8f93837a448260fc30b0d360e44473873f0f56173c3ce9136983b049c5328c1b0996307460f4127a9121f9434d81270d7620743ce8f93028e4744958918b284e4c82958cc6914fa4b8464051d19572336c9588d489f271f9434d81270d7620743ce9489070614547c981e123a23fcca2f918a824f) (q (ReplayFast.packedGroup 6 0x33440b082d521d2206c83686950c3a1b84aa2836b14f618ec1f59245004e1d842548b8880c3018416a83ed15e205820afc6ed250905764e185dd138d018616a84790d62091c1bb8a991412018429e84bf29b901860b082d506aa1adc28a824707da50a43388685221a0fac3588027098604ec3b0806106d6419ca63825880c3058401382d5048e0fb4a14868506aa1adc28a87610d62130c09d859b12ee049487488250f6220743c587790b720cd47fe86dd02ba406c817882d20e243841c88061057e07bc11b80d108b206bc725917b03da19bc7f1927712a1057687488230e0a0dbc1bc815d02be042c2028c7c8dbb1adc28a90e9104a1ec440e878b0ef21b7480d902f105a41c41c88061057e07bc11b80d108b206bc725917b03da19bc7f1927710951b761b786dd0a6e27cc2ee8c7c8dbb32042ee8a1086f306f41c68ff90dba40da1bbc16105aa0d5423c824707d61adc013861d0c7618f450490710e1243a41b5837906ee2074922878b15ca556405f87610976030431d83eb0d6242e42dc85151db62e2421c8ecd1e4207bc0448818971311fcac18eda95cb058416a83eb004e12a62549446941311e46a48537144525de02c93ae895318f431d8027017e1d84037891c88f30f9416a4355848e43ec66c8a0925da2a6216ac1610d6e12a45c4835508f2128c4bb899d05aa13545d2499da7e22e3a16ac16109520d545c4847909460d5c4ce869505aa1bb4572865b05ae16140de91b895cb1874838897986de24b65ba85dd16f9128e12386b1233511e61aa8b8902c212a4251897708f2132c43b447982c212a416a8b8908f2091c3588a9917a20d4423086ed0afe05ac95d447982c20d545c484a909460d5c572892c86ab2e240b084a912f248340b084a9171225e497782d5048e11e44ce83550c3a33c45e84355a1d2206c866906d199a1a54838937d06d629ec1aa87c10a4d267629e87090c3a11845e8447982c212a45c48979199a4bbc123847914f63f1c4ce8bd10f821184293499d8c7a0e14496497997121adc4bc84c902c212a416a8b890d72131412386b1004e527c496836b177e267441c87b1071e0b5c48e807100ee166ca4985cb07d218f405f499d8dda26743714bbfa796288a4bccb8902c212a416a8247177e25e4670861d17a21184678d445257533860b087090a7a1adc28892d892f327ac5bc8dc3020e07044bc836b0d3248bca53938e97b3158c2c24bd1848e1ac48868a990b9619c4b194bbf82c212a48a44b9985ea36ea5c4c16107c612a416a8af18dda009c3b092848953091c358802705fa0bdca7e891d009612a45049319132e52ec1164a0985fa2474a7e804b048e1ac4013949f125a01dc2cd837f2a1a02fa254c04b048e1ac41ef807d226e4c6411642d5848e1ac435b8ce105aa282428990531fda466c82989770952267a504c2d519c2091c251835712ee4adc4cfcb9d0bba2f424bbcb990bba2efa43bcb970bba2eba1abcba70bba2f8216acce102c20d5c96682d512ee21dc5c64977848e1ac41889023069921de1238b89133e12a21abd2cd0d6e137c670897706ae2eb443b8abe92ef4b34504897709d64c424bbcce105aa4b345048af110ee2a048d0897695e314e45274ae58c3a57e2504d34105ab33849668a0905aa2f6443b8af085ab33849668a090d62091c298936d06224a9c1a890ed10ee0b545724ccd99e217746664cd199fa17746684ce1a44a0d5c66e9339244a0d5c6709341848e4ada254d0e91036433483686951e324d042a2836b0951370e6e585dd1a6935266ff85dd1a91288e69585dd1b3527ae51185dd13d528269df8dc309d628229dfc4d127d94e3e08394b30382057418293bea62314e44bb44a98c3a2a64aac81250951489691286b702c24ce426f90e9104a1ec4953836b262241c299cd2250d6e137c91286b70a1e3fb2912c357244a4b3499c85dd19954ce61ab8ce2a5df336c2ee8d0aa44b058435b922525324526977892c86af091c358816106ae452417e82f729fa24740259319045a0c441b1835118fe570298cc029062e4e528cdc311069a0a7c8d89416a2930d5c0b092a7204752641c24357848e1ac40b08027293e24b41ab837f05fa247403b8071017e166ca864357a59a128c35b929902c224b412383570bba408c9778cd1199a466c66d5023973a2e9c8cd8b98925b091c3588027069a2a64231863d017e1d8403b891c86af4b342518247125a0d5c8a444a3848e1ac4a4f802709450d5e35b850b25320584358824721723c14977834d069640fcb3d8ef52cfe408c1ab8fd8a5df091c358949f004e0dac83380710b36172c976c63d07094b369128160a0cf091c48e825d05ae081483352a7848e1ac4938d439271d489603e8ba9123a0bfc01394cca2932f845e8919b177d24b667e8cf12336342a0b0c92d02c2173c2ec8d9f0b9e17644a650fd804e04e427f961f21fa278a0b0c161125a17742ec83e51a4e177435b94e69a63176469890e79b1a14e45634d378a76296a698c5d915db14dc29d8aec995714ec4c04bd58a6637a20b0c92d0b9e17640b08bc195fe29f629d8d9e929b14ec57f463f88ee132c91795211039129698c80be82c324b42ec92a7244a058412386b1125a17642ee86b7004e129431f894d29a6279c97784d9226e11e48a48d3a929b058449685d90c7e) (ReplayFast.packedGroup 6 0x185c09c80610b62523c1b5835512ee25e427d84c50ab2304c64085d71a8a35949f98d3a9903389c6f48fff1059156603085b10d0e43ec1218139291e19fc34780270ab202fc03b82612ce246c2609c5d30bbe49948388d5a92ef1a3c0138591048e4dfc1f283eb28aa0fb49478c131902327c30589770c8d327e1138219005d25de16493b512ee514a640c027183348a49ad8227005d304e12383ed26fe009c66c951321b654e25e8c3d313aa3aac85e4bc387a2514240cd4450b090d56030861106aa2064399906f004e436401586ed237e2f0caec86ed0c2213dc2418bcd027656b42ab91c497870bfca66439d873a161240cc06106aa1bb447e806106aa2064376868f250a282417e9275297e08941b448198d6248dc2c8824707a24dec9d886110dda198414c8819246e01642c883ed0d1e009c82f8e8f16c10d561aa8bc300c12f3634786c50b264a3a55fd2f5157d2f0e1e98611259e58d47559497255228445dfc6110895284605282992905271e27093a88c5f28446d141e39fca078a1aac35500c21844317935b292e271c5d4c02b07e525ce4b9853b13b5271e0138ba88c5f18bc1aa80610c22009c9ad9497138e04ec5d4c02f1e720f4490d49c78c22271a552c53d29a918be31795d08dbf0b2c1c2462f8d6e018430880270dbe142c55283d107b24d6c01781350f3218bc0be817b00ee078a317c0610c222efc55283d907a2009c9ad802f026a511ca168cb5253618bc03b825504a20d2c32d8e7f15e314a456c462f8d6e018455283d90c22009c1e886df0a161e645df822126b600bc09a8355175205fc8c48af10cb6111c22f864b0c5e2b625dfc061154a0f641e880270c224d6c01781350d6e1b7c28585b10f3219e4a47949f177e01dc1298bc303c605ea5e1c0270cb639fc6e78ad8977f09840bf8af185fe078a552c6b70dbe0184308850b004e54f42d78679255235e479c949f026a09440bf817d2312112a4e3c97924361e061e8878092f316545e646df80c21e6401386df07a20f64a238aa48f03459ca3082ff05ea2a1236fc35500c21844a9e85af0d0e1654a5090fa86ab0d5436f8060897702dc0f143558d6e01841f684bb246e4ec402c802707a2511c1aa8515272625e4aa08781053e47824bcc0590b221a3c01382191b1d12ee25d86dfa46e16441e8949289770fb491b93b100b20f4436f8515272612ec3c095412222478225dc027246e4ec402c83d1288e1a3c2c886b123224a3c60984bb06a11b7e09c82cb12f118b6a8f8bae837f432ca1d4161a1d220943d8881d0f3a0dbc42a92bd235901863168161037e2e644e3806115e21b7a5ded5552ac235b236fc9dd0dda0de40f692850c2628245b0861d098a0b5c2188bbd0dbe5a025decce30a6633da5d2c97b0a7627ca501d34b19c51c265018d6f09b227d236fd1b91aa21c22316c5cf02c206fc36f8b9900c218b45788ba5177a368c5618d6f13ea598464a4a0389ca132c5014bbd93ba173c376837903da4a143098a0916c2187426282d708624764572907123721c241b781c109452e96376850520ee440471b4af182c206fc36f84f703d92b9629d897c942314ec581462d8b9e271c030862c8dbf284457885d71aa606fc03089c715ca058436f8b89898a07b2578c061138e284457281bf02c238546a58d9309c21b7e874881b20da1a543768379250a187416b86df222646e2572cd050bae334a216c42d1dd528462ee80612ae9282637683790c264bec5b048bba1964a3a316cce50a762a720dfca091ef228240df862d27ba22ec6498c9f09ba151423b87d491770dbc2b48f191c2518be242909108624f44542462d94122e920dfcae50bae28244e381610d6e06fcadf88bb15e2071e50884dd13e506fe24c8ae50bae28244e38161171232bc6ff894f12a233f46a08d8706de2bc450888372d0e41c40df81c70c5e18b46b34b8994122e249ee8ba5270646849ac4ba5938e53e25c4cae50bae28244e3816115e249b46904af180fa2ea44f04ae5941201844e14a838a722b0a540ce050a722c0a504c5cf00c2282453dcae90a763622504c5cf00c214e429b8ac293c313fca5783851f9e2ef4ad4907693a714dc69149cf9af614d4560484b85fa212a4e3d3eb02c1270ea008df6933730646ec42018402180a4bcc6ef004e0bbc05f88e51e61212e37788e5074119be337835090473784a9384169033182431a865684971ac41a6834f04963f22382d3f51b0d1b7636c94808cdf0c4409f80f1065912a63098b6089472a042a38a8288f3111c293809f09090b5669784cb1a4101863588161004e091c16a83eb06aa018417e913705ee096448e804b288e0d341a8837f09760f941f680bf132e44447058e3480c3058416a847909460184254899f0a6e21da254c4a908f201840b082d5094626741ab869521d2206c836866f0c3a25e4370466f86f20582254c16105aa11e4251806106aa12a433744a386aa128a337cbc3133d12a6262816103db009c0f6423789ca13844cd41ed8dda4ba2030c16105aa01841f68af080c3018423c816105aa0d544f0406182c201840f6823706f31bb43098656846f01840f6816105aa11e411b8a7b0a660dde66585dd19c508de31e863b0dda482494282ff178907b623c92ef05aa05840f683ed004e1d8432d41ef93a617744e741ed88f2))) (q (ReplayFast.packedGroup 6 0x27ca496c5dd1259233e5ee8c571b2e233c50f492d80c243a440e879d15ca29645b68b132bfa24b2572c06115ca0c1c34a89a521e92b96874881d0f1626dc618810b25e51d9e03086b70ece27d64fa8908956b1adc0934a29860e082c986863927ae51743c4861d0a7a04943c99659188127d626285dd0bbe138427388d39b2e07b46c3476780c21adc48484990bba051c2dc806121d2207440d878b0f3a1e4c50b884b17f641c44168a250ece27d44964767a1e64e6c18392f322aa234c3b381b9215251aa512cbf9181e2db40b08b1a942f177c2ee80610d6e353462b8b4f2bfa32e24fad4df171d233e18388ce93cb13ec0f649dd82e20e8a4bcc5950ab1146e28d92fe929b009c3b0915c91372cb42eb8b408fb30b2412f4519a876046a26cd31d266d0d561aa85d327190d565d185d717c501861aa806109b2146493a82250fb22ed42e98bd517611f6603085191d561f6426c84e5113625341e98a16929b2f5428c489b80c214647559275044a0d5426c8bd517c6175c1e98ba28a331f6426c851906aa01844bc85d30bbe226c4a683112a02542467293571586368cb308d6e929b2ec44a68b96913725e43ec806109b2139444d8311044a5424b1a8a16913725e42e984d9113614ec52b47d993ba2f543ec85df0ba601844ee8eab09b20f4c4f247d980c227747559275044a0d5426c87d917c6175c1e98a2893bb13641aa80611136289455a85d3176227744fa4ab5976a27744fb4a25913628942e98ae500c2277403084d9113628942e985df13ca14dc5408bd293cb27945d089dda4f6009c11289dc944b13641aa85191136018451285d712ee28a60138ba31452279a512c02717c62894514c22524f627768648def022a3ce226cc51900c213642e985df14522ad493a8eab040a2e7c4ee8a13184d2e7e0308b9f156b28a40a384d90bbe174c28c835500c2226c4ee8709156a4d5c2e994b515852ad60a3870913ba042c6ac9227040a58d46424a29945213642ef85d30a3201846098eab156a309e1e98d22956b164c55a8eaa982728a426c85d31136177c6918da31b3a188428c806107a6174c4fa85df1a4601f46b791d1280e3622514c4d914522f540308eab0b26553c1e992750b26177c2e985331a724cec91182cf23cd2f560308b9f8b263aac28c8ab587624b3ca494a8187a65022514c4d9113601845148a8107a6174ca048ae49503136444d85d3145f14dc29d8ae89453174c2ef8ab0929b4dfc358824708c654e401393850699136628c835500c250944bc9275040a25345098dad1ae6136442a8c969427042c506c4e5244d253603089791d560d543ec894d1b3e175c1e98d26929b14641aa894d099614ec56a494d92f201847558355129a175c50683d31ac928360308eab07a6018493a820506aa2154643494d92f225343ecc0611d5649d4113860b26b6164c362851906aa1a3c01386b1048e4dfc30e83b1288e337c70b8a0d140a27dc517854709961f624bcc3551136146403089791b3e175c4bb8d2693c31b6486c4979929a01844bb85d706aa46ba4a6c355129925de30b83d32a4a110a44dc51906aa018434780270d621644123937f28aa461c23180bf2a720b2444d90590695226e35882470b22009ca4f8259193e15661d891ce8a331464030835512ee226c4bc85d30bbe2a0228cc6b700c20d544bb83b50ab2226c28c89790bbe284c27289e1142f177c2e980611ab62e84a808cd5292232124bcc06106aa14641da89770d6625e43218bb51b5a369496183112c1e2d0c6248c9704ca40924bcc06106aa226c4bb8bc10bae14ec4f08ab48a3301841aa89770a32174c2ef889b1452285c26284e512f2348a50bca290a32177c2e9889b00c20d544bb8a17150327846914a1780c20d544bb8a1713c2356a50bc10b0d2a43a49c09227103a19a410287d3142d28a6030835512ee0ed428c85df1136156435b8a13a4c6278627b897893a718647c84519913601841da855906aa25dc4f085d70a32131434b84e51a4e25e635980270c2e2f4486c813b07251a5e65589f68a330d540308977076a156444d89e10d2e175c28c82050c8625e435d9227103a042c3c5919526ad25e618d89788a33226c03083b50ab20d544bb89e10bae284c28c84e52c6a349a28cc6970d76207440d87fd20da28a46d68da526064d1c20c851913a528a635d881d0fa6042c87a8669142f125c1e1953c942758d44f349e19b3e389c512810b0d2a139487b8cbc93a73bac6c0497993ee28bc51489e70c4e13dc08e89a91f71226e030835512ee226c1128979173e174cac7497980c2226c10c820513a60d541da855912ee1acc01389790ba64ccc54086950c2e4f0c86c813b069e0dac4f0922720e2042c3108d9c93c327d429b8a1292f30d5403083b50ab213ac44d8225040a25dc701869712f255bc9134979942e14dc4fb489b93a658d403044eb991a363427589f68abf2f546cf43b58d661a3c01386c50b26182c93a8eab179a553c9ad8c9f29f60ed4738455982721acc030868f004e1564113821912f22abc03e94af09fe4b6c44d83e107ba511c2af89e90b5a105a4bcc0610ab20864113813906aa25dc347802713a613ec4bc91cf22060ec4a2849d386aa01844bb89e10ba6177c4e98d4293c3380c2eb8c268ab3156403e90fd04ba090c4f0455980c2) (q (ReplayFast.packedGroup 6 0x13142c88aad0a762aac99385590aa62052431c92d0a76218c532456980c205741bb85df0ad1218e43190f28ad334dc270856910c70814ad14767ab4605722b4d0f30a9b14ec53a437782ba27041bb44db8f121e4c862437782ba4ec41128569098a1adc2a68569098a05749d88377040a01840f686af098a1adc61094a509b64a2c5eb945d0a7a04944da8ad88ad305749d8822502ba4ec41bb8767040a01842b48c430d7620743c5879d10c522d65dc90f3187521de617853914cd218e4318d0114b22c445b395fd16ed15a61bb815d27621d9c102923700c20fb4347838306d2550489d886317722eb45c3856916ed218e8798c0717e22c640b08c3a8ecf05744318766904f14ec99647678ece1bb441384e1156d209e0ae87670dda4ec4102806106ae43cc98e476782ba0ddc1b48061070648dc30886570c765504489463d8f1242acafe8c7c86ef057437795230c7625321abc53b267d05761ab80610d6e05744848d4d0bba177c1bb8e1f1b8e365c62b895d12b618f413d87671a1218ae1ba8bf50c5620b23b3cc5706ca0bc429b8dfb0de244cc5ee945710fe287a31ec0610d6e057448485dd0bbe387c1ab8377174505761ab86b702ba13142a6c1ed25310dde2ee81ef89aa13846b6415d9636057430a835700c20bdc0f78c31144635b41bb82f506ea2fd478c861d119e361a0f7cb1b2d020d5c0ae8b1b05ee07bc30a827b0c9a018462182f50d76206c83685370a9a2fd4941861d0cb21bb46fc8951129e18aa2a6c15f19f907be03082f50a6e057c62641c597ea18741bc415d96360d5c2dc854d0c7a018435b85110ece2fec43b815d03de3c64416853d29be3cac0de81c5195d07be0f795ff18e11d9e0308c310a6e07b4626463d9636153431e81470b7221dc620806117f61d9a31ec061173d15362a6858380c2160a2a6cb1b00c20d5c35b854d0c7a14441c18bfb207d081e1838ad1147a21d454d820717ea4b7c941940f218a1164068854b23f518f658d854d00c218f443b8bfb028e16e441348779a16386c5a98cbb1097099443d482798821d9e29d8a87104e2a6a31eca2518b5153658d806106ae310c425836b10ee01845cf8307174243d4511810d16f10d5e2a6807306ae1d9c03086b7163624242ef84e10c7a365a3b3c3570a9a01cc45a8767043a2c6c6a985df1c3e1854469476780c21adc4848b1b06ae153403085df11aa315c10e906910361e4c46f462b8c561d9a46fc06118ae1a542dc8cb906160dec838833b0c3a08bc54c90bb29be342246ac8b506ae15340398615043a234e17a95bb0556433c94e825a919f1bb432c48b58a9a01cc1ab8027043a0ccc195811729b51d9e83488250f622fd422c92df281e06bcb00463d8d220874add967b06550d5e31e876714460d5c4f588b500c220dc62d48b580c2177461488378d361fc618388de8ecf18f450b86950c7a153403086b716361d9c48485df119d1d9e3b387f10d2a27cc5d7960915811fc63b382f50c2a193417b87f1171e2fd430e86590dda4d544cf47f1a1d220943d8881b0f2641b440e878b04f6126441b928327be22d23b3c0610d2a2db44db8c311ab22fe231ec0610d6e18f451183570ece13840934767ab7a01842ee8d611852163434d9235091a1fc231ec0610d6e27d40a3854d04f6126403086b7163618f43b390e9103a206c412878b20da1e4c3d888d31212177c46a8d0891a72c6c2a6876721d220943d8881b0f2641b440e878b028e09ec24c864d11a6235694188b597ea116496f940f035e034415a82e30f061e1446a88b7116a258246ad0d528d6445a469c54d163618f43b38ce3133a20de874881d0f16536454d476780c2308c61885df18ae01844f2463d80e6018435b82f105ee21fc484920f0bbe517a2a6c0610ece234c2a68a2313d6139458d8d530bbe387c5a98e1b18b632ec1328b270b0718f42c1454d91a6285c469876709322c6c2dc8061174605742c182fd071202d4122941682bb2e8c0308bfb106e31045908c1317aa15940ae95fd0f3a15320aecc7102ba23d44798bf525be3ed44164837981e26dc46b88d5186231545fc9687234220dc7da90709747018435b81270bbe353462b8b4f197241a486995fc91a7018435b81270bba177c4698c5b1c36366c5a98cbb1c3e1384132863d10962c9e43d8d0a91a7018435b81270bbe177459384e7098a13844694b2780c21adc3b381270bbe17742dc8b27190618f61c183890c7a4d0a593c0610d6e049c2ef85dd17462fec5938d0918ae537c65c4b279746309c5e94b21964e537c5904c27984e310603086b7024e177464994df06ed309e03086b7024e17745ea84fb207d304e68394df196d2f5698f94df26aa32ba5e9c0610d6e049c2ee8c3113cb14dc4f28c4c9747018435b81270bbe17742c18fdd1b2e14dc6fd476780c21d9c511835717aa2f4c4f5810b174648ac62d4ba397462f5635c84e11aa635842478b3697a70d5c5d18d530bbe387c29b89e51bfd2e8e03085dd2169285e58d8ae52c811d9e03086b713ea1d9c03086b71746285c4844ba380c20e0a50bcb1b142e21dea8f8876942f2c6c1b58ba125ce285a5d0c06105fa2e7c87990e9040a206c9cf8258973f30c45a0c53b14dd2c6e03086b70bba24223b3c0610d6e1d9c484492d8a76292a3b3c7670bba24b4572c4ed09c2) (ReplayFast.packedGroup 6 0x1bc48d14227844e0f5a12dc15d00c2126c2ec825b134a1ae4915870594de14ec17c46b98936176412d8569824e0f945de425b893617643c0815d024e018428283e500fa226c3ea86b90e0a1fc429d8d9519c6366c18386210ad24b5431c82d71066081412d87972cb11f562ec8061104e2b045378ad1153611dc3ea853d0b0206f496f8afa904f176429d82f919c61a6c9b081a125be366a3f8cac109962b4224dc78102ba049c030942309361fc431e83e509c518f629d8c372c1227da24dd42307ca226c469863d104e14ec61b8da51ae633a4183858d1b5a0dd446a849f09363ae246ad20b093a245a469d4230d7620744698ac714ea2c1457b8ad5060e1634a3448d38a7630dc4998da5126a365c6749323116b18ac6d6489b8de2076404b44e389c635cc2728a0490c72bfc2e78af68f03057409388630ece4b3c3c0487780c2315c2e78c5c90c71d9c2e9852b945e14aa413cac709962b5240ac1d903011fc603087f08feb0d94178887e8fe32b1c53a87f113011e062ec8f928ecf2bb487347059862132c61e463d9b2e132c6e3463b9b2a14ec57a462f830203c40bf4629860e2ffa20ecfbf02a63d2217cc061186e176461842ab9b62266a153d19526162fe20f1c74d207d0576077861502ba0be4472865b01420aacb3682a682bb057407782f508c6196a0aec0ef024e55a40778b99004e05740f1862f0941078e07782f502ba196cabb86d303c656ec10e82071e11078e07793eb02ba55dc369811d00c203bc17a865b0c3a2e640f08615083a08140f18f8d20e1107670c825883c722d450d89ad1f1d05760f180ef024e01f4a6293eb17320bd430a80612aee1b4c32d861d083a081431d966b098a18a40ae90708c77009c317d499017d107670c825a83c74fac077812700e60f9427f8b9905ea1854013865b07ba41dc0f1841d054e0a8c21e8215090604dc94f955315b108a61b382288c53209c45a44bd897a30422d3c3691225160e98287048a8336cc2a08dbc89434ccc2e781c684eb0f843b0415d80c23eea077c0ef14121284077812704ea05742c185cf1b3613746ff45839b461374702415d824e03bc13a84a1098a4fac03083572642159c2c1815c894303bc09384a104ea18bc2e7958d1bfd160e2e78a7a89434fac03084a084eb58d41e98275177d12861ab95fb264109d60288a10838f56fc0e3422b9de63b9c19640ef804e184c07783790e6618ec3b040ef824e03bc030932106ae128434d82751436160c980822a8b074b8caca427586ae4c84a4c85b90c9a0fe40a3807d0706565413a836d061640847a4903d019e476c385871522961f448b584730ae61cfa250c0ef264201841ab856706ea049cafd949907ca1fd455f83832b2a09d429d902104ca362a1abc35710ed123e05a81de8663015401740ef8b0603ba103c313066103be09392cf01dd071629e8e4e81df01849f581c501de2d9c5dc8a4d170e14e45d6837903da18742628bf481df01849f581c5040e21945338acb15822b1451b8a93060e0dd42c6820b26464f5c3818e5b126e18e4a2e82d9093618a407795cc840f01849f581c50a72081c34d8307091e4c2c8798789098a1e4c0ae81ed2642362c59e8d9127ae163451491170dfa12846b5448f8a72123c2d384c502ba07b41058b3c8b4f1a6c9b081a125be366c9918b46891f2c941058ce2840f4fac58c8c31180e30d461d820b28b62fc20e2c12727d6018429d85370c7a081c5228a5f149207145294207824e018424790f3060e1a6c29d85b926c21aec246881d1036209440883e520da1e4c3d885a7040d123e29d8a6f14e629e45198695091d18f61f284c5099613740f68ace86ab131420b415d83da3e4a093c1270c7a05741aa463d8bbe049c2eb815d15fe177c2eb8a7c824f0574093876714122adc093815d0c7a1d9e03095bb043a0bd483182588c7b175c2ee812702ba184c31e89c30f0241e231ec15d1411049e0ae863d06aa049c5cc8ab70c7b05742ef85d71782049c0ae863d2a9e0bd42ca94608a572a0c6c4412791361d9c093815d17120d5640a88d4824f1d9c030889b02ba049c52c8355161e2d945ba884b0dda14ac5c241278ece057409388d502ba205655885d3235d049e3b3889b0dda234c0938b2d18fa3494425852b1995049e3b388d30d36018435b812724a64d8435d881d091a2d223b3c89b02ba177c2eb8767098a13840f68d9e8ecf1d9c2eb889b02ba018452c8355162a2dfc5b786ed109614ac5c847678bae177c0ae8bc102ba1d9c2eb85dd10c6364c3cc881490c748ac431810d0f322bca3b3c5d700c21d9a46fcb970a6e2e7246acd230ba6349a44dc89b156d234e03087e4913705742eb89c70bae0574ac7815d0c7a175c2ef80610ece380c3cc881510c71a6c91590f30d76043440e8825147e2a2454e879d0f623e1240ac15d1b3a339444d884b19291d9e619853b14e118f62eb85dd1ed915666f2853f1b95081e1038afa87272bec543837b20e10dde34a86e082bb05744e0815d110a0ddc2ac8b2d172e018460d8767040a4c2c692863d1a550dde0ae888506ee15642ef8bb500c230dc0ae8ac72b46081410c82270a7236342c890f3098a135427685351ae627dc6c086af1dd60e4c8e7813728e115662ac815d044a1d9a2b4c375281e47f48b7455982ba15a435b806110c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3e147938695a30d8c337c3110d6219ba565c3110d2249741dd90a6958b0cb44d6817694e7097cb2983a0938759541d047e787521f9c1d049378baa176c4e1472b94e6102c1fe8f4a8a8f1bc460f446795a2151a0aec4670e56057426286c30991057643088e702ba21842888a0506c624dc56283110d62091c3374ac5925a3f042ed8dc9144204a462c4ab9957235d40948c3895732ae4094880e957314ec53b415d90c214445028dab145a2c240848fa92c6205745ae8cc504ee558a4accc250b9a308a430c36312ae216433e832b065a088c5d4811a8e574c94286889c88cf119c1e788e708ce1cac1e78861110a2ae429d89589573176c6cc486196c6190c78688611a9d28561328b4493bb277429d8b7293bb2854564480f8a762b5a395c3cf0c3f324458443cf86c621fc37890dd0a0e594412a83ce88cf4c9444e86eb262a255c3218ac50c862b2c26289dd101e187c826904708ce2aa42a28ab88c3f187c395480f95aa203c2a28b0a9597255c56545479b7e38342a38dde95a34f646ea8dde9597190c29c8ac5a58a1bac0a3836310b219f485d832d02e205cc0b383a91fde3d447e18299019606ac7bd8c6f03a527763758363158a2774819832c958b158455fc0bd0711203e53a8ad515fe2a2c563830b08ee203a558c09108892ab6195832d00aa421a54dcd9d0b9a3652502cb63140922ce0b788b29527357c71583631a9a175449b8e229507015cb2d8a7d8056046a53dcb070a76369a539cf4d080a4112499c9330665299629d8af50b9a2bf2526c53b0a662b7a520ced3224128fe6c08535158d25c64b8853b26a50a861508a92939f4cbc4e74a3bab26511a2cdd1930b365102519d4d72d12330a517c2050515025e195832f0db21b4c08b844b1fbe025a514c37b2559289629d8a3a8e5b13ec376969121410b5629c8d6a83df07bc16a43738e5a296a095c37302560cf2511c1bd25c5209e3b0865c8453089403e882704c208a450bc0b301720c0a47ec6ed11f91c4e389868105cd2846292914693cf212c4f34a0d8d8e3d824fbc1a121a906fe0df811a935326a4ab789f6940b190c82543dd87ba51224fac2c5049927ae0d092428393072497892a119f92796162926e93c31b1c64e49c781aa32fa0e8c0d303a126de4bc908c936b1b147e249ad868659f21a2c69f068917a622785e8934f132ca8a499f86225702498c2d7126126760ac9626836b06bc75f4009836a0022384c70918e5260689695309173009c45c41d1835e0742397c1590e5d25ee120825c83932a6c4bd81c915cd070e53181c3181925f6027844a89cf512c59884e71679253655f84dd09a22aea49bc591044a4f348a1893380ae3a82496d51d02820c5486048f3848a0ba412b48d58c36028494948d3848a0ba412c48b599e6510c1ba8bf723422fc2445c3cd07aa5052425c4e109da27da382c7051a6a132c69547f186221ac412383510d2204ec9f093e88e0b13542708d768d7b1af4704463b957614d46b445698446015c199449d893a14ec2998a6a893b30b429a8a66872731149a842c3a3b6113c73b42a3a892212a12dce2f1729089e120825904ba080c161807b0605057630d82a2824f096c093878100c212742ec822702ba1c12113c88b0726089c3f8849d0bb215a21c9c7f1093a176431d87f1093a17641c98d9b0c4241c41bd8c92872714ec57d86210725222e3f8849d0ba617646c987f102ba218e29d835486bf0c2c1af484baa1600a4a08449d84b6057424e822710960d5429d93ba9097049c24e8027104f0894413832f065604544f048278d0e0c4c18a8f5f2799127624e87f184b6049c3c0c2252c691cf668485cf1a191ae66e385cf1b9918aeac08a1e85470d8c348821d05e245ccb3d82a2893b12740ae87670de218ac3b384c509c61e042bf8ac70aa63322315c15d0ece1274378825b0c560be46d28ac70a6a41a46c0881d0e7a1e745a18c972bfa36b2315c06102ba1d9c24e86f104b614ec2998a75160a2b84834873d103a29043ce8a8b2bfa2c2a24ec06102ba508c093849d0fe21aec40e879d0d72057413d862b0a760be46d28935126622d2315c15d00c229d45828883110218ac58547f189c61e046cb85cf07ca367a3c0c4e5195512760ae8aa10a7633a2113c25b024e089c030825b0f02049c282807d02ba0f941e78027093a176483b83d5271645cc3f882f91b2a338c59f888b19251fc629d8a6f15ea28f45688a9b150e132c425449d82ba1e04093850500c2508c12d807d004e0f3c83b83d5271645cc35c879f103e1e5c3f882f91b2e36946b98ce9192e1634834830b229e0db424e833c8fe314ec53a8f2d15a91ae60ae80610d7214ec17c8da519d22d0c9188c968d7329d45828a41154248c454543cf83b249ca113c591004e089c9e69509079e512231ec223022e586212dc25b0d7218f42e98a570fab14ec5d846b9824e4b3c12d863d0bb218b231ec25b02ba126ea0d8a5a86ab218c2e9954884b71e04093806104b6126c2e985d90c7a364c61983d32c6a55a48398205223a0d54879463d8a7629c4579869b07a658d4a048205134e28344be449b8f02057409380612846126c5638d9f0b9e320c1e99569281241cc31e911d06a9126e0ae80610f02508c093853b10c60f4cb1a9409040a26a4506898084b7096c967812687af) (ReplayFast.packedGroup 6 0x5c6a5d803106c63a34582817106650eee1dd83631292442c11286870ad216ca1ddc3bb00620d8c10e82f110ba3a341d482690da2561455f88d523910eee018872b0096213c88e80ef06c60eec19686fb28910eee077895307761abc6a743bb80621cac025884f042e0c9c1b186910efe0eeca85477f80621cac02582551d1a09a488a807e8e57213c85d803106c60ccc0249449223a03bc37dc3eb0efd12d66288fbe80630d8c25a8683065600c437d84b58e56540439580ef0d660c4425a89c315da0d441b1887f0d22091c4cf89b511752bb61b1887f15d9270e077872b0d6612d437889c3072e46624e1c72b096a03bc4e184fb2a31270e35983112a060d8c556824f06a11cae1b184b525ca270c10e89c3096a0d8c427872b16ee0cb418a83130de203bc1b193e907d629ca5bbc4b50e56213c4e183630de203bc10b848114e51cae427872b01de12d41b1832d13860c549f48341044a2d261f58d4e8e57270c8e584b5044a015407783411fba046c01583db0e5624224e1c4b501de270c1788b48938725241b183330de212044e14b4985d60d8c1998ebd217612d42a3894901de02fc1f6877fa2ce15a422244b58a9e12d20c8c6cb2a82112a018c0310efe1df41278190896b03bc25a89538d5621622e0ce9d168d12d62e084b501de1acc18896151aae540c1b1869129fe085c74389531176267c34981390456093c5a4808b15612d263598e871b1e4b6c1e0852d24c24f1c84583a892a703bc359831106c653fc34896151d0e183436d916724c122163068f030e95170625a950301de0d8c3f8824700461a4c4cf44b5910a12d48b3836304c2089410b8223084a498453944b596ee03bc1b183eb096a0ccc196831527d11206348826100aa0c9c10b84810b82097a442c36312a62214199832d05320c542b4844507724fa2442c953096a22124a9c01b01160244427844512a61092442d16705e23af45bc82250446109422244b581de1abc1b18691110a24245a4832b2166085c11184b515892d26077888512120fac1b18569289218f45a449c386c6270a5bcc26105d62db2168c25f05a20e225bbc84f0c363c0a25ac6910a2a12d41de950a96e71454750802128ca44e42614b6da1760974189824c8ad315a49c54b538eb652dc09e4b498a2a2b16562840d0802101c7ab4b478d8a16642404b438b3212d259fc6090cc1120682e8481005d2cc68b3903b21252c9e2a98584960b265c5824b2182f6433a562cac507fa10147ad4b1ba6f2195a579c7c116412b9e3e091eb21252b461238ad0953728b42ed8a20937b1f0422243998532463a0b2c48f04d103be1cc836302ca0ccc34890bb0d0e03bc362867d2a06252418989bd085e2a6c0b2869121761a1c07786c50cfa1a24565c60d1ce12a6e1b1816506660e6434890bb0d0e012407786c50cfa146418a86890fea0634219d0bf15b105961cc80ef06c6012c12a8225042e087488e8165132e2a4c7db41658732059407743e9812210bc151416582e2089454d81651a9d0f3e1ed83b3088d05961b1821d042e0944025816512920a8c2cc860d085e0fa21ccc0ef06c61a441e7839904c203bc112843306c6541c6a74153a026054c7de4a9387b60ecc430c60d24ae167c58a860488670e64130821d042e03bc3e085990c1a0fa6759872904e10e661cc80ef06c60bc41f4820721760ccc34394771d4200843e093790c0d0fa617e822507d2353c07787c10b3247a475943e990c20e661cc82610732540c85d83130d0e03bc17882eb28ee097412687c10b8e181a1ccc0ef06c61a441cc83cf8dde45b21ccc2170c7a03bc1b1839904be0f3c1f48af312920754151802b15263704219864520c60b4c45944338c82091477b8433017d2a4e58d965287d30d8c10b83cf044a24746a743cf8dd648444ab8a728733089431e8363049e0f3c5938399072e2a4c1938ae712920a8c17d83e91a9d0e6659383cf049e06041938acb073249cc573c22515ce353a565cb2701de1b140bf8363074649cc1a482170c7a18bc5654b27879e03bc4da850a964347ac30343cf879e2adc4ab941d0e552c6e3209256963357dc3004b15859e09c2459c6010c0602443a5415d86c61bac1d440ef86c6057407788b329762c167468332958b416c2058f589253015c28c40ef81de05741b188b3132e41d2459c15d05fa097c32d85c723d503be0ae836301de2c140b8c6ef06c6095445983a121de51bc32d40ef82ba24a40ae8ac50dde0d8c19391731d6a52ecb2681711dde03bc9924ac58dde0d8c196867d21d62b140ec850b15252b161b18ac507452c16199816f20e9270e85d831313852a4e8778b04818b031489f4a659ff63dbc140900682bb05745328b1515260d8c3758859278a19f42a391e106552a6e1b1889d10b205cc33e832c94cb057458a8a9315361bc40ae8b1506c61b0c42c895724223b2c33d867d06560cb41118217023629cc0798a65239658da532c5790a52299258ac15d15360f3c588c12714f529365268da6953705746ae4a659622299454d4b119bda3692549c12715252c16a5c817c95ff0c540a24afd8056008408d4af59d420cca579c36310fe142c939415d824e0572003c0cd05620b843c1870f22f6001a0aec38b02b92bb61888aac87d30bac1f480be82cb355c18886b102ca0d42573c6b10699)) (q (ReplayFast.packedGroup 6 0xcdc29d8cf3288614d497b4021885a0084006962f01de15f44669445070646240c88691227641fc3224021801a10b4a228481044a3a844998021276a0fc2240c0ef085a3b9c2889209231215f43488849150642f4222442d81de1204199832d042e088c18a802f085a0d040a091852b260eea216c481065a0c541998217044600bc0778511027a461421683ba890303bc24086e9119a1452424c6c51939120600683830902089475089331af24ed4af688478c86049c41ed5b7101f2d8c82144819506003428883832272120409395b72b4e2fb2240c6c50c1a112c2218ebd0902459a3bfc5df0bba287a3b9c6e92ca114568c1858481df00340f080ef016656840ae89450119109e4248531108d02361c0808b011a46143a688db1079096e8b98313043a23cc46682790da20aa2115c00d0de65842077c0ef0a2a08ac196867d001a1b04093877e845700341c1812703c21dcc0ae80491da2037c750811b0456089412880f704b62d549c992971efe305a12dc127230e096c4e486c10d56519c9e8842684b74e4c12d963a8ee70034093877316aa1dfe9c98383207e4e8c7f64773801a0e0c09381e10d2244e47a1874d264a1dcc76589c90c861dfc111811b219650ec35584d31fe6415c50d897f0c425a323bfc32b1d4200843bf439987322b6228ac76f0a2a3b2c55b8f930bb61d9a3f3c9830a722862213c383084e12f4a44442785a24102077c42701de21723bfc3f328ca50aa3b7c50d0a2a1aac8754427884e088c1a3832d023603dc0798432868f51249d683468df70fc481d9167017a0802371d4870b32343c31a901e897b12f42e88bfa8c7b18249db85fe8ad34a5c7bf89b08ab31d342aa44278d8a1a44199832b0d1219f43438313084e182473887c121d63a840248b7304c251dca4345558aba27f482a442786663a84024800d06560c4c3438427016a09c48e1853fa3a6097221cc3032991109e21c80bd084d10e605f926704c1109e181826088370fd4a368af287bf14ec56f4389a69236621a3c687085e5122006c00d068e226c0184347868e48441c493248733564c433802e871301841a343638c4638021a3c00d0c7a0d8c4a482a32b262b6217dc41b0ba6176470a42d18a7e119a0b2c271163100369f5836302ca151c018800d228621746ab8333065a2524111867d07ba512442c80a50dc60f7c1e69593088a106421382d106d6049c5b18a4d05f6200441a91d5280a1b82168c5470de21dbc1d0400d801a15a4193836302ca151c378899f155a008c168837f017e0d1c2309140868f0d8c006899f004605942a386f10ad20c9c55682d106fe02fc07b85550062484411282170dc6087413b83990446081434884f715a2432c030855916a214641a38389088a1f9c53d82d70efe1bac505958a87132d8c32186f108ba16141cb902c85a30e84127834a801b00c4006841106c605943788569001a09541d08389231a2afc10e822500621fdc111811b01e600ac1cc869105a21b8c865943b0d6a482421c84448dc726d40b242d186c605943788569001a09541d08389231a151c4a48abf18ea087410b8b1f00621fdc1b58223023603dc079802b07321a441f28413136a049c168852d249a14f45f6861f0df626cc5a58d03280a1b8c418879d101e369cafe8c98901f133440742d1a38e1112006c16506c61bc400682d1074100360b2894906c600348a082eb0de2472c1d184611cc100362b4822302ca0894427803109ee1fdc35a811b0d2221fc4da90cb0c862d8c006943a90ff26d4093484f82ca00c44a482eb06c6151ca66456980621a4485d86830cfa1a1c28c807504c20d8c7648165129600c434890bb0d0e19f4341851900ea0bac2a380bf07c62db21ddd26b0a76319a17dd41926d217aa0b2d3eb00620d8c17d832d0cfa21641dd821d1aae213c11194490d0e085c43f8165163e2afc1ef8ddd085e143c26f936504b6049cb1d416585f6355c43f892d00620d8c196867d10b20c541dd821d109e088ca248689044a085c0b2856907be09344cd8269031a42bc578499b84aa3d0426f8f7f137115a617d887f06c615a4196487f86c60bec19683bb043a355c427822307ba00c20b2c2eb02c90bee9f582fa8b67143c2ae85b28efb242c6c745598d8a2d8c7b8434f8b3e22cc853864885f70eec17d8363133e03cc07b834f24222b4411294670ab110be2178eb2869f1a441dd822505f61acc1938363155a0d44123899f049e0d3c128877d01de22ea2acc0610ab21dfa3f3c41504bd16ce2d990488df73b7412d45598ab21bae580853b1b4115662e68dfc85f70bec1b187e70dd62b647b581708a8313ac51642fb877615044a486fb27d203cc07b82fb05d600c456c94cd2a4a3b04297454192920bec17589e3006114fe43f853f0b9a36c42ac453f8a8237ac29f8dd090ff21fc2e6899a90ff1504702477fa3ae36aa395d3910d751bee1dd822314f916ce6db8e0f2cca14fc6eb43bb86c60ccc1dd803100ea3a821ddc3bb04c115a633e88590a1d0eee85d867d10b20974a8182eb16da42ec18982f104e21a1c2e391c302e3049c99240ef9ed62b62018c03101dd05768f0807f00920cca018c6830d9200c41b190bb065a0954746953a81df00c4077836302e20eeca818d572c2a09541288e8d02ba1a4c03f94ff01661fc46a743bb8776) (q (ReplayFast.packedGroup 6 0xc9436686910fce3b2c35590b3109f1b64a5447e782e249d43f3483d83f250bc407c43115b11dfe831877e8fcf1bcc6a7477f8db2221445982d316311bce00680210da6233437983832532142c3b9c4a1207d1d7636c844a8de7003401086d3119a1b64192838306ce1b3425081710d5e1a4491490b3168610e408b85c104821af634b935d04ad1a5e75e844a88734e4c81f43e787ea0fcc05e80b7005a10e21a7c74b069e023c45943bda2ce1bec1de83e7285d07e605e80b716320c0c0fc82568d07190c0068127070620f2324d02720020a047be463d86664f3c12c43e987d20ccc21c82d304ad17ee7a48feb1f7e39cc7bb421d89c617645de41e387064a5c0f18383207e56dc5fd821d0bb2504c60a43638dd22332046d043011a14dc62792c506c61af22facda7142a3262046c08d25864b2a2b4c2252bd914262cf842fa75a10ba275c50f0a8110b6a1780bd02c90fa605a80b70c910d3e321874b0bf617d405c834e86fb167c31e433385920c0a10ec21d19450cae35086e12cde20ca10ecc0906f62fcc636408d9b5a4ae46d440218042023410e832b06fa0ccc283877287bb1424360437d80420cac21680210656023410e83dd22e61a0cb08837d05461a4489d861b06261a1c42e83e924ae13aca1781c908ca05cc0b7858089d70084046821d22e61a0cb08832b06fa0a8c92b88d50c81083e01b806b0e1a1d7410791f503d6407483190288963182431a906e811b00841ee808d065645d421644a1866e14ec20e442d824e0fda046c32b07d2246c04682a3042e21821fbc9dd2b26147c15142a187ee0a82213d3bb1b551076679944306de0dd45f8415d80fa251c0ae825c87bb0084195833395b2564c43382a28657088c8f9432780fa4dd428493db24e612ecb3541c984c227d412e408d8d8a0ccc19581170d1219f4343808c828318347598b150bfd023634883e915950086010808d0fee10b40468141001a0e0c34881c9024e56dc77d913a839302340a08691297d05060e4822502820bee5f682f3974a176434b4207945a22fc51341418392088c1128217001a0e0c17982fb0282081c0938ab91f7d081e112814100420c9c103911d07b90c9e1128141011a00842098691064e21220a0cc7f02810c9e193857d040d0bee19b95b7024e14d429d88b51236510c1a392f7065a1214b1c42f383920894111800d0706023401084f705e60f9462f8207223a0bec1eec41104e90bee0938643101d0b1617d8b56840f107481f41c9801a0e0c0108333040e2bd403a81c90e9a0eec130825d28ee0b1412685c71ed6049c1ccca2b139628b44c9917714610726006802115ea01d41558333009e24cc1c1808d0392547443f95a6855758bc83f826084eb183422541c995ea01d41038333001a13dc89c83e51e8658bc83f94c8811b07241118217011a0cb418a8398811b0724046802127b6088c08d8c1d01ee03ba0e1cf930ece173429540efa8ce2b62046c02101de07241128223043a00340f0838309d6070c3a6817107ba0aac29e808d00f6095412882750ad212847f88a1884eb143c32d863711e2109a046c00d03920874112802101de0e0c27581c30e9a0aac29e822307ba05c40468541044609d4a15832c855712c4155454189be40fa046c00d0042072410e822302e213ac1c180ef03c2143c13a832d011a150213ac27502350aae15587e684eb09d4a4a864484eb008c13a43dd955a0e042a041c389d6072410e800d070608940f0882d064e0954128884f07ba070c258c4a126490f760068383004203bc0f081c9043a0894275882d042e088c1938255109e009c03d911d0a1e105432d83dd065a046c57e92db01e618dc86586f3282a12c492684448de7117c2224327ab4e2ab419389fe89d703bc0e4821d042e05c4a43949504e1071e99981c70b9a13aa315c62b144e1734516462b8bb218aa2a0c34702e1070e7bf929703863fca1eec32705790bce556838118fe0f740a040ef801a03ba12dc5410b9a4ccc51340ef8de61a44077932484571d343bf41c980420ccc195820712662bd4341867d009e01d40e492d704c2097417482f3049a08ac35f825b0da23d9c90282a8916b14ec679477f870607843bf41c980ea1a1c9e6800d070619f40f0826104ba0b1412683e52a3a22d47a186c10e9a137c801904f1fe616a40e448b580ea098412e82c5001a19f428786bf21d61b4495a8302905b0cdcadb853b11691dfe0e48fea855720b44ec8a1b1e5626fa0c8c2ab1bca14c46ff415d858a0c0a077c849024d008600680ef004205748678b0500de46dc0c8858115ea085c10e82250efe2a4c1ed95932866161a3bfc6c30efe24220c8c02102ba00340378af5044a02dc8db90cf032203bc47983410dd223341fa48f38a221a4489d89090efe2d241ed477f8efe21fe22595b70c1a049a427cc7f02791dfe81e83fd207114563bf8a9a804300341c180210036008c05981dd02360232010c02101de1454196867d234e1454199832d04465124341802101de1a4489d800d044a0e0c4278f410e9a2d24264903e909f0c5409e45158a2a0894499953c8a2b2bf401080ef2cb61b0c4848ac5004310b401044818dd25842216c85d043a24cc8b986832c223a84027923880430034077842d0af200841968689062a06342948b530706120425a83ba8903) (ReplayFast.packedGroup 6 0x1b6483c800d0456078c1f2940905f508ae006802104560d9c02d86d903c60ca49ae81272b6e0e0c1f2825d04c209143e2908106063a64a0495a70c9108ae01086d906ce4d7401086d900b6078c12d907906ce1b34006869107ca08ac19182fb0a0a05f42e2825f1fae172217dc4a1057b050c1c184b505f5096e2cc86d906ce1b340068691064a0ca4115807500fa01ec08d86050c7a03dc2df82588457166412e87c50b8e18020f1c00d0706078c42381e300b6008436c9079001a0d9c1f4855904b6447403e834703c20e0c1f38ef5057a18ac11543e783c2236c81f81c71f4640e42498ac884b7156401081e307d2003402d83830d9a1a441f383230942096c35a8541225212ec9e4425b83c60fa41f38223042e156402d802106ce1b64006825b225205f4b11944f026e1d2c0b2425b801a008436c907903c612842ac838303c240fc2198f4304b608aa219d47309821a1421944c1a8e600840f183e907ce0c8c3668691027a120c34584c12b71156602d802103c60fa400683670d9a1564287807d07ce0c8c20dc41b02ee513c840864488371ad434885a10d0a106c56c45a1aa5a1a2a2acc0210db241e40f183e906ce4d7427f436386c60cba27fc00d00b613fc1a3838305e612d4b418ad885e70bcc10343e780420d9c36c800d07cd0fa6006805b07061a5c25083e90ab201f42a0455983c60fa435a869700420ca419283670d9a1b6400686910de60784b18951d09be02347a185590d0a3b9ca3343e980420d9c36c935d001a00841b386d903c61a5c19483e9003e045c04686850cf244e43a643e98d2e0084194832503c61b641b3800d0ee604541a785a107d11dceb18811b011a03c407b86790e9b3dac9e3469780420ca419281e3001a016c36c83670d9a1a4434b850f0d6a01f4379c115022e0d3c01685a103f21a2ca178431212d0d3e1a7808c8d2f13fcb18935d039118f630286010f8a09621a3c82d0e99089e2d0834e83c705c40f1805b00421b64006838306ce1a441138347042e088c19185c10d2e01f431e469780b6089c20b463d89be1dca1a3ce9d065e0d1c20b42278b32008436c8e9d03c6016c1b386cd0d22089c10b822306461704287807d0b8a097c3e286010b7e121456c45c58b321b3436c91e928f2180484081771fae3b6a113c0210db23a740f1805b001a0d9c1978315044e0d1e03a8346844f1bcc1f2814502ee143a0f1c17100420ca4192805b0db241e41b386cd001a1a4474e8599044e171420b807d00f63b440f0860500ea167426f81e28c0b51e418145c580420d9c194800d00b60c942cc82270db23a7436686910b8a01d403e859d0a1d17162cc8e9d0d22098412e83e528ee143c3008605022a045c2e2850b9fb600ba1f4c1f9285e18f434b43e7865e1a1c189808d82ca51e41f4405b8042016c1f382251a9e1b4c841800d0042016c1f38225011a353c1a086d30a0e460c40c83f487cf0084369850b07ce40cc19743e7811a142c1f38ecb00421b4cb2d8afd0a0e420a3f3c5330a762b323bfd63103910fa61f48c7b04ad0f9e046850b00b6003401083670db24d741f34763885e00ba1f3c34107cd1a5e30087c50d2e095a31ec5f9047a0fa2285c05b001a0e0c285884724ea18f211ed28d2bee08f4101463d80b600841b38363065e1424b2d450b80b6213c010436380420d9c36c800d0d0e0c4c0b280b528f218f463d825880b7016c093808d06c6142c11282230efe1d8c1ed477f80423c44285808d0042016c3ae45f58bea2b247ce81a51ee51d7636986d9217a1f04225855319521612324d1870731142e04683630042016c09386d92452142c3ae86492cb61d8eac989dc8ebb0ecc1ed801d0a2919261978689062a56444ee450b8a163c44010450b80420d9c285911d0eb9142e046805b0a160cbc18a8515a17a5a143e0450b80421b641b3876280b7008402d86910646085c36c8e9d04462d1c1b387c10779016e7c5800d004202341b185990db23a741b386cd0da61a443bf832f0d1219f418983151ce20d1c21584312376016c038851503ae142a28acee90b09016e48484a10fce016c1228649009a098483f8515027a4612324c3832071016e25085990aca0e0c02d843d009a095ca3c907f027a17ee46d85fa80b712842cc8e9d0bce16e41c1805b203244743248271059e54123f3c5991d3a0f0c02d806f0fce1f148e986008fcf541419982588eff3e2c01085990db20d9c217965b26ba1d8e34b82608c9319243b190268e5358bc5ec43bd8b321ca48f38604811b0084369808d044a0ef44668767126e2ada1dec3bd02e1106e77a9466877b0084046821706ce106c1de44d39d0e0f6c33c842e877b1b641de441b842e0d9c2cc880f02810ef637d83bd0b3e106a046c02109a61dfc006808c8eff049c36988cd2649134e01083670db2134c19786910cfa1a2434386cd101e39c2379d44f2102098202dc42b00b6027c285c0bf28f20982269c00d0de6134c046c4a10706190c04644d38fce1bcc01086d91e0600341b384d3022a045c3a5850b223a1d74217802f26b6596a285c0210de6003436c83670fce134c08b81150efe3c0c3a5825728f205140b28697210205fc016965b1d96142a269c1e12a3a14342698afd2c623dac2ac8f43009201fc9ae80b52cb6164c0b24559870615623f3c6f30042)))) (q (q (ReplayFast.packedGroup 6 0x14e1b386e30e5900b6010805b00a643ac33e802d065e1b4c466801f26521b64046825523d61962046c02100b6014c875867d005a0cbc36988cd003e4ca436c8133053250748b38448805b00843698053119a007c994805b16aa1b641948173039200b458d405382e200841b3805b0db21b8c8b386fb005a0df200fc05b001a00841b386d30db203bc07b810f003e4a141ea83cd210a0bfc0528a850122117ca2491c5065e10c49f4825500a61fdc56c4053a10a1b4c36c845f238a17e421880910c3a0f341ea838309422b642b28a41098a13dc0a186b5096a50545f6810120e217ec4e689bf1446276200fc10f01ee03bc02d802106ce1b4c36c801f278a02340bb815c803f016c07b81c7021e00841b386d9003e447402683ce803f016c07b81c7012e231c006802106ce03bc08786d30db2014cb17944522c2111c1d983db003e088c12681e18ec2095a029c8c70aca242425e838322424aec28884b30aae154c3b0818f0cba17ec02980a507b63f941db842e812f0034077805b01ee071c48484bd012d071e112923f0d0e0cba0aec32f06260722087c0ef00b600841b386d3021d04ce32c8bb30c89043e94293e505fe447414c80a5003e072207bc02101ee0ca408780ef2c6210440e4410f804258c419480ef00b61b4c36c933d2986072207bc0212c620ca402d80ef06ce072488e93e481df016c006802107061b4c36c88cd01de043c39984b11482049c27b95b7028603dc0ae8133096a2fb20aec0f700b603bc087800d00421b643998a4120de057414c93e482bb0cbc18984130a7d03de02d80ef021e003401086d90e6641bc1b386d30d9a1a4419283291d7a4f94099805704ba046c07b85be821f008436988cd00b6043c0b883670c6a521c07e86dd23d20c4c197410f80421b4c466805b06ce58c40b880fd8c6a521ca3b86dc81df008436988cd00b600341b386d90dc603bc07e810f02ba05de112822307b60ecc5b0415d8dc60cbc18a851516c1043e194805715fa37c207ec00d00420d9c02d86d3119a1b8c07780fd06ce1b8c087875d1e21043e1b386e3065e0c5428a8f1081fb0d9c36986d906524cf4a6182611d7a4f92077c1272b6e025e1c1876f08710236026933d00fd016e006802107060d9c18d805b07f2025c046814700fa057407787f70a0a05dc0c0817d1dea03f4093864316c656dc7aa8fb31fc200d4074806b0e1a44bc087819922c23e0207ec02100b60234077850500fa05dc0be8ef50302057404b83670da61b641b18217044632a40f0813701fa111c85f857f0856158a0bbc02100b6023407781c30fee01f40ae800d028e025c1fc838306ce1b6418d83250652015c08a80a502ee049c3218b632b6e3d548028f81041e0a04141902928f640c20bbc34f044e07e4a178605047a095c83191c281df008402d808d00fa0574006809706ce1b64193817102ee0ca410b822303c2071c0be8ef5026e03f407741c7801a00841b3805b011a08a4193815d00fa05dc19183290d9a13fc20d4177801a00841b3815d00b6023403e832702e2025c36c836300ae04541a782271079057602d808d00fa00341fc802107060d9c36988cd02ee159428281c302ba0ca4111817d014a3bd41c094cd017a091412f91e906660f942bf85632c8e049cadb81c70bea124429d8fb31f5e193c58441c79f623d4c82b9051006a59e20e1c505167105de01086d3119a05c401086d906ce05dc40783bc82ef016c006808d004201f404b836702ba251c12e80b520fe036c12083e503860cbc57f817683871b6408a865f088d023602d800d070602343fb81c3108e070c00680210da6016c04b808d02661fdc1b386d91f16071c194821704460c8c250825b03c20af4369857f1256063c86141e1a9f6089c21641c780b6070c00680210da6025c046813306ce0d8cb18822b0556161a0e1c00d00421b4c02d8097011a04cc3fb83670386071c194822507ca0bea0e3c7f7024e56dc1c1825d04c209143e2830320fe461c1f283990286569a0e1c08d001a0084369805b012e04cc3fb86d90d223a747c581c30652085c1118323168e0bea099c07b082a04ca0e1c59900421b6474e808d00b6025c006838307ce166436c8e9d06ce1b34369800d0d220c9402b96310236170407b8f6b028210ac39482710c0216fc9cb408d80421b4c0468ecb038502360b881e3001a0e0c7c58347011a40fc0e39324811b023402d8f8b03c6025c20a84ff0a1d0236006802103c6016c1a3809707060ca4b188f6b03c208ac04684df0aa9023602d809703c6008419496310456015c7b5811b01ee03c41b386d9001a10440468679278d08ae20a81c883c3016c04b8057023603c4006834703c20e0c20895a683c705c401081e3001a0e0c36c86910456085c11183230b8213aa115c00d0042025c0f1822b0b321b6474e805b07060f9e19786890cfa3d9c445422b8b321b6474e83830d9a1a4419280572c62167427541e3801a128204bc05b00421b4c36c9079012e1fdc0e1c8cd0385025e115868300421b641b3935d0042016c36c80970652078c1f38505225232a422543e7801a008436c9079012e0ca417d802100b6078c04b86d30db2112c654940a84b713dc15e409784560d8c01086d906ce4d7401083250456078c02d8367012e1dfa115c0210db20d9c9ae802100b6) (q (ReplayFast.packedGroup 6 0xb2e1d685e8857b02f465942ab9942132c64b42a38f3a397a149c07919350a0637884fb261d09de6e68cbd29d22f8a137c0c91c0d09360908180848b0bf47c1423da87616d2113c5850956161a112c1d904d1088e84a953e842f04143c641f988ca45020f0c1851795071e8fc8820838710c4911942f08ca3b820dfc9e71096139469341678dda551a09ac1b90fd9045e97e8d98822b2bbc56484c715ad00b62188292803f3aac093400d805a0454357800d003e0c44123834d2b4200b4188800d0d5e091c1a68c610fe20c5208ac02d022a233435489c90da6007c1888247265643bc078816727290456016800d0d22007c18886b1048e0d346308435022a49eca4f83152b42085c242859a822b10d4006802d003e1ac41888247069a4cac630836b047a583c34892b1272a19bca9490610d0a16242cc801d0db21b4c2968529053e46c420c853d014a07743308d03022e045468841178dca188430f411596b638ac5158b0705be3da2016c115003e0c8c016801f062204d408a800d044607e2016c02d026a007c18881150d560d44121800d06823b241e78ad8822b00b47658691003e0c443568135022e49ec1ee8115262a1b04364817321664aac2194117803e045c01683d5037d04d60168135003d06fe286952a826b1ab49e990ee822f007c1f4802d8d22007cb078311026a184c01681170386071c10b822303c20c8c00f8311065a088c3598613001a1a440df8aad06a21b248a890d70635078630986cd0499071e00f86b30d22432476483150d9a090c13b82a28387007c188800d044a48fca4b81c70b2a0b2c0e14117803e00b409a960f06460c94137402d826a007cb07823d005a2824992402d826a007cb07823d0d221b14113802d042e088c194913b065e045c08a8027041d045e7b585b2805b089c09a800d003e0c4411e8691005a045408b81e113b900b6113823d0059089e09a801f2c1e0d1a09ac01f062208f43488135048a089c10b822506262772113c227003e091435981350d223b2418a86d90d9a090c13b828105470a8c0df4281848a089c00f86b3062a090c11e8311001a2774478838522a203c44db4277864e007a122c23d026a089c13b822504460ca44ee83f70dd60e241228d0284ef089c09a8643003e0c44b07823d001a3b2436c8281086a564c1558115022e0bec01782772b42228c4b488ff1232259c919896285570e2468186eb048a0a8e02b897c848b091421b4281803e089c11e81352c1e0c440068781086a564c1408115022e0a8c28f802e854708fc2cb82bd0406095c89383cc850313242888a04848b046c5cd8dcf2aa614f420c86eb0a764d345834227803e08f48648225070107e657e81c38556046a09ac60d001a007cb078311047a1a4409a81f9005a045408b822712160ef421782a327d20a0412281c32649091630686c509a61af20fcc1350c1a1b1400f83112c1e08f434882250ad2164cac383d1048a19ecb1c89dc826b007cb0790c9042e10d40fc843102821a1433c93450269093645d824d0db2363c017820f07820edc22143818dd610e429d8381161110e66cc84378b9a36aa21ac23d13b910ce36892612956142a216c7d7094d106e230966a87d31ab41f3c6e90d7d0f5600f8311001a1ab498a83dd0da62ab4a4e43cf8da63e241c2968322a10f36768834a86a3007c188831506a20ca455643bd847e090c0b24399899a36621c0cb010b9a2be21bec4f70b010b2e09c82cb064d091602b868b0a3250ec107823f21f60914101848905225a721b1d275024d0d3e027811a865f131400684df253249ec03e9077255659ac1e684bb0c5e429a193c00d070a3f3a192c223042e0c94193811a864b0cbc1278324868f182487788e5210a093417f8636865f088c10b86c50622003434886b30efa0d441a6859f027656849f443278d220c44362877d0b3e0034155432591ca43ba191c00d1f9e526c349431b849e1962137c3111d92432434890852c621acc362826f012217e46c78929009e4f92137c6d30c12111c75e9284849b02440598a84841f1d2c3b141e1841e1d2c126867b2aa610dc21a802f047e080c137838506963b440f0420f841e23aa18ac311069a003486491b104890c4eac985a313d10bee11f8259057b51ec8d8915704050aae00e813b0dbe4542140c24328f2096212dc4312b21070e03e81c3283d093666f823f2742080a122c3511da2095a0fcc3110d223dac218832f042e05043428679217e424477a81f9291d08f6030801e845714ec6724229947e14ec2998ae0821f043c29d85351675083e3429344826b10c410b814124f60c4434890a5090a04d4a47909103f3260474241e398ae174c62941c9ad46040483241778e7a17642e98d0482bb049c099c60920dd043e51b85331471040613181832c8d03f653b853b187103de29e80ef8c3a3cfa04bc057009e09d2046c6550c3d016e7448ca480a7138c6e9402d9ed62772010ca430a762d1200fc021005a007c02d8053118e23e2029c02100b60d9c36986d9250a421417f8a8508be014c40791c480a70084016805b003e01f4006832702e20d9c07e821712f500b602d8053005a008436986d923d6195a016c02106ce016c00f802d0da61b6427d872d118e161c96c81d70aae18dc41340538042016c00f802d06ce014c36c87c116c1) (ReplayFast.packedGroup 6 0x3e542e680cd073237220e4cfa90de248446e08f9f094a1ccc7d381f91ba6194c7d641bb80c248445b58f3d0376093c7ca80370aca0fe49b28fa7089a437a0ddc05d1f461bc478e8a01048615941fc82691f3e02fc2bc8fa7089a1f147d58f9b0376021c8e041c7a42206760309324831b3304a3b40cdaada264a02ac67b0629001e1ec86f1000e10d42c340078556091c11c83d924220e2c0ed8397000e433c4cb8e8d00fe00740c685110992071a003c23906fe0f640ed80bf072e0aac35881c9048e16e4908838b04ae015413d8435019a4cac4618f4109923d3c815800720250336378952902c6546c2648fd91f5203340fd8185033901561fb822d003a01540c68511099247e406642ab87b2484415586f10a22161a155d2111a9e0bdc11c837f07b20e5c0ed92110556353a11cd2a707b210d45009211086601fc00e813f0696090c12980bf1b8208e2219c3d9086a484421982fd1a9d10ce3788f1d1402370421984398696095c09f8029003a08b2219c243017e08e60fc914d1a9d0336809837f07160cd41cb902b056208e48bd8783019a433c4cb8820819b404c81582b11e9e095c06682e104f6479c940948487b348442899399023a3ea41dec06116d501c611096350c320bc41de8c8906aa095c10a8070877b4be411f824304f21a3c362859313324abc5e143558d660d5219bc45d0b09040e18c810280e301c421942038d1e185c35986f10b262f3419b83bd0a120f6464f831703fe080c9b28257105658ac1134437a59e25da21ad2110a2110ce4bc802e885f18449ad9275179a40d4a7d8eaa87ef01447ef43d98a1200bc64f83d92bd90fae9bf846326ca0f7612385910d621a3c9bf9455289a118ca7e8c9f07623aac2d795391b810f562c9922287a31ab435f86d11eca48a436485910d1a091ca2683b1193d0f3e025816d28190f0657d83c117c10f361e883d9288d0f060868d9a8753182431b8656845708ac5128b3c8727182417e86f114020f3a1b9c2fd0dde2cfa1aac3192945027e36886d9075101be037809f01c50d461168258866f183405b842b150907fe3628317047e07dc0ff879a85f31b1c12382f92a52519c356868d062b1a1434492b085f3091c995834b21ae2a62166cbe90b9a2f92155c613017e496c542429b848e4caa12ec055045908ae29b964e842b0c5cb1041038906040a09dc24707d64fdca23813b04290876166929d069904ee09d932a83970bc41b2861b0a8e1bc427b8f1d075215fc1bf8557252a3c4c22341c980520c5c11f939482ef47fc8ed415da3d2097204ad1b521c9016e006805b02ba025434d85dd0b4a2ad410e85d9024e072c0bb8599039208ac14d85d90a6a0f946da83151b010a6e2ec89d684571664911933b0c3a098c115906503c21e7c18094d91b5908ae663837520e20f9415541c998ee345c29a837b19f2488c99d861d04c64b4a0bbc21d0396016c0ae80950b9e176409385a502ee32f41e681c90f3e0c04a6c8d9e80b7025410e8127045618d42cc94870962196c911826305ae016c67a422b843a17742d28ab5024e072c0ae80950b9e08ac14d82f9066e0d446f585511c090d462e785350ace376a19bcca70a6232c217cc1ed098a141491595fb13f50a6e2e7852b01420eda115c5cf045502562e785d9012a0f020e5c15d012a0c1c34d85dd0b4a2ad42ec821d024e0cdc0e5835516162a2c550859903c22b841f28d2915a907860e483512445072e2e785d90bce078414d81cb0c6a521c1f2865b04c60b5c9af8e89151e128c90141cb96062b745448a9d03962ba214dc5cf03da12c42628b031512232456141e18b9e10c46878b03153a2b0cafd89a709ba1314569969115d102562ee85a5156a176404a887717fe0f9461f831505f1025610e85d90b9e17742d28ab5012a049c14d8431072612c40f0429b8b9e049c68781e18a7630ca04ac12714c6298453c8a7514e218d42cc84b107ca488c5368a6914d6134404a415d843a17642ee85cf0b4a2ad41e0829b024e07841b981270bba169455a81e10b9e05741ea83dd0c6a521c1f2865b04c6268c16b8e8924062e0a1eec53517910f569ea8b8c82bb173c09381ed02ba12c4262861d17ce2fd45c841e18b9e176421883d528422e4c0f08beb26ce0d463d1861d06a10f562188d0f0fa90f060938b7116de18d42cc84b124464d8a14dc1271492296c5238a4514ae0f941b684b114be293c78c8a5283c32e4c5c081c903c25a8a07bd2d501ee4a0a050c8c70dda183421883c1088e028414d83cf8c6e197210ec00d04390f362ec85cf0abd08762ec85dd024e08742d282f7156a34c41b2827b0c1a1b141c585650de2226c36d811d135239a41788e6301aa0b9ca7b8472843b08742ec832da7d61d9a13bd30b161d08762ee85a5156a226c13b8941024e17642d283b712562fac10e832c84ef17742d28ab51136173c2ec827727d608a213bc127076e24ac21889a9043a09dc7708aa526cd0f0630d843113c219c491190a30c6d0ede21884a8873b1ecc91e4385861218a21c0c60905fa1cca1b5d06d0f260d121a8c83925a90d1e30488ee83c701840f1432f8c12205a196cb5f2646319211bc23728610c9e5d790d518610af630582bc84970c6412543258de20e72191c6c51ce10c6e0598478862b1a6431f4313a21254ca17dc60f1c39))) (q (ReplayFast.packedGroup 6 0x357431095230ecd00b699a80a306ae00b41bd9594805b05c456c86c701de1d9c377891306c600b409340ef81460d5c99a86a115b2087c871916f0dc214f40778d5c843f028c1ab88310f16003426c821da6160786102836282e34cd4051835715b24c840b89325024e164c0f0959482e34c8410e86d3001a05c41b4421d81460d5c00684d9266a2b643638ea30ece087429586230c720814b1a85d5156d087630b933501460d5c4e09229045608140cec2df269d006605183570d4e2b6423a866708f611f485f852d1aba10642f587ff10060c043cb87b10f46028c1ab830715b2145c1b293212b2a0db498596a321aa49f419f8391041a082400c94f2827725e464f89b681472b64363826d01463a8c0ce40a3833a08747c987672422087c99a8ad910ce4844990952b001a136435695952b26028c10285cd22fa14ac16b829b048e2474b4183cf05f1028e99a92111f1a5654990800d09b22b6409d94d71cbe060c13196471aba188413280a3045504ee3d1879d10721eaca1a838f0a560b5ca7e40a3a66a2b6443386ad0d7e1b44908932104da0aa439280a305ae480434e869f0a560aac9ed93770275087e99a8ad910ce1d9c3448305063228ec12d95951f1a56446ae8419085218842c6912b2c3a14ac1328247153208ac323821f11a508763b395a5043a1a1c1e691ce843b2b64363826d0c2e4cd41e8852b0c461a749ad800d09b245c499086ad2b2a3e349689201040a0b5c16f92750456087439242b7801a1362136c6d300c209b2155c2ab0a6e14ec56742ab85aa2aea136d3152649099e35486af0a21095e4e082212ad254f41288073283905c6110954f0cf249d435f817084a31a3c30c82250db5089ea238352844b19fcaa74215934a016c5b5420fab6e016c5fd42039d3a1902100c64305a6418c58c41ffa58e2e9a0edd4cf16e905961668bde82730c2c5be4103804e4d9204fc4610ac1023e327846c80ef145c2ae4071a5464e9cac3800d0d8a01c41da800680e301c4ac3879907d62b9a038c60b0b26561c217961f042a0fac0b2406f87c24d92012c00d0d8a009403b8027000e0d0403782fd228a4d942ab83ed00e20df46a74071804a1b14037839502b901be00686c500ee009c003837300de0f74038820280df0dcc00680770d8a009c0038341004a0dfc03783650a8e02fc1f681cb1a9d01be00686c500ee009c003802506fe01bc05f83ed0de200941bf8077004e0034362800706e601bc05f83411ae2353a037c00d00ee1b140138007023a1acc378854703b61b5c2c282270aa607fc0c7810300de083a03bc02506fe1fd40ec80770122027c17e808f0c1a0802047c0bb0122023c76c409f81760244047809f2b36080203bc1d90fea00941bf86f10272089404f82010b0e161427d84650ac639fc03b83b71ca2479c1304225804a4d9409c81d90fea0dfc378860d0282080209cc1d90de2161c2c284fb08ba57a2012c6f11e3a04e40128fcb03b2089436c82eb004e4d940a08337040105062328584804b00343628007004a008c048813f291e050209cca011236094409c834b0486116c05f41398de2246c1288139074210ac9b241398de204e425f857e8273280409c891b04a2095c1cd8267048613dca0b4267885602fa12bc6f11236094450086c5074609a436c86d705d602fc22e8324827304e40ec84fb2baa05fa128c6b306821bc478e8a010726094434486750d0e0c5c191860b1b820baca3b86072ae219046a742518de23c741c986b314020d3412187c5017e39f4123834107c2353a0fec1fd198508fe350833b287a438a11cc2651fa2330a116caa90a76346a103c7b10f221e8c519412d81ce04b208ac94d022907de5468ad7161a599c55141e78d1607dc07f94fa8393018402d41c783e6003411641c38c1a070a0ddce7d057a479a0c6c20b1d4d05763788768823303349ff9258819b113c406408d8072019c7e980cb1fd101d61fa83f3016e578201bd2dd0232511c9704007800e10dc03092110a22132408e8b6b1f51001e08e8075000e071c046803706fe01ec05f80cd072e01ec05f841308c21602066c44d0aca48441fc806107162dac7cb8f9f1f4e0ac406a80cd04f60b843c387d12b8903367cf8fa701aa3e5c1bf838b066a44747ae8259040e479c0f38f9b074a099c3b64075806e02340e386f1000e48441c58f1d00ea0ef41a59529031a072203ac0750de23c741a5813f00520d4201bc007038e02340ae81bb26ca0e541cb82f106fe4844030844d07f22dac7328f971e7a3e9c7c78055006e26bc1f180cc806f3994a948349027e31fc7c395331f2a02140d48f9b006e0adcaed41bb811a097a0aed21107160d2ca9481bb02ba0ef40e4c3351f2e3e8c7c3826d1f3506ee3788f1d087102360e38007023a090c11f856524220fe41c5808d00f6094c05f844d0392081c5b593eb0375081e7cf8fa701aa1954ae287cf0d020b9c172827b163e3e6a0e4c08d04a6094437892111e3a3704030911d0e662dac7ae87c51f3e3e9c498865516b903365b58a2713f2272c51089ab140e11dc184866b1985023612180cd048e4844030808c837726942ec89a8811b3fdc04682fd072e4614103408d96d63e9c0468381243e196a046cb6b011a3e7a066c1bb00c21bc478e8247048648445b58fa90e12072417e824f1ba6) (q (ReplayFast.packedGroup 6 0x3040988f4702a603140028fe70e821e142ba87e30eae13cc91680611c7101b6137806d000613140988f47012a056c0a981591fce0d0c3ad8f968263000c059804d0762511c88a409580da000c7a380951f7a0d0c88a4121801a048204ac0c51fce096c00290a90e224772002c0c51fce06ac24c825b202203040988809066a00141c1838b0129031624c800304b602dc05a8f131ede54bc3858737018a3ef40ead53701c73bcc7e640c580060d0c07d813d03ae0754b12406d816e02d4059900b00da3dbc0628fe701ba398480482b301c606dc13640e39e8e00cc041825b0182481a062d00b037a038c7a380df04d20314137c4af202503160718f4701be40241c682b3035a01b47b7825b202215d4062815104db12fc7de40c581060314486890505262102071c1ad00da3dbc041849904b64044060805d006612bc809857502b60254af1870b0e221cdc3df875906e2567c8f88fcd01b33bd47de406da022035c06d80d91e8e40247f3838d035a12bc0369012812b15d40ad92472bc5000e00780b3016e02d41368fe71cc240241378f4701c6404c12d9011000654bc481871504f60a0c13f87d11ff6401c5fe8f23202e17f404a82ab889e403a001c00304de3d1c0719013028e054c0ac8ed71f2d09b61378f470066038c809800304b640442ba95e30e1a1c5438c87d104b640440609241013211ac7cb844f04d9087e10f8f9684df038c809800304b6404406080d701ba3dbc7f3857504de4034155819f032a3e5c7e6821f2c36403c28b844f073a4962155c0d71ede4044137900d01c6404c06e8fe70aea037c804825b01824a2438f87d1105109be06f90090006096c80880b71d863b141d8841128ca0fbc25c8edb0caa09ba13ad61b1f9909be32d8ab2847714e423540e381c6003e0078f6e8307036c12f40e3816e000c93c84af04b6404406080e32012038406f8f470306023c80b823b2a4a403ca88864d20f5023e229808e8477024c0018ec31d8a3b6c11d844483073f9c3e587c90e1e1c641558182847709d41df40e3800649e4806901101263b1476180b7095e096c16b86550476104c7a380e3012a15e42ad8e3308a6403c80b95250a463b6a11dd17f2c662acc2e1865a8007404405b80b5202a1144001856f1fce037478980e11e8e3dbc804809584b64044060823b21c900be12d8095100d003e06d80d704bd000e808901508a2000c017900f04de3dbc06b8f4705361f2c387843d001d09be80a901108a209bc38f87d1053509be80a8003005e403c1dc80b304de3d1c06f80dd20123f9c15a82af202e401c2fe90bd1d1649047fd8f971b9e07cc19842b78e1e4392155cfe70066018c12d82ab2a5d00be808845104b60a6c3e587c90e1e486438c802f2012036c07080df1ede3f9c7a39241006654bc7cb82ababc6051cb2b82a99cea404a017c25b20223b0c76282b3056a0abc8059017200e0aa47b78e8b1ff607cc155900d00b243947a380dd005e060c7f342aba4b2145c290818f1f9900be05b80b30762104401783f1215a16f4a1d42a9a00e404406b8f472b923fec14a9672801f57cc8064003a0224054228800f1ede035c06c829b1e8e01747f3901108a2096c06087c70006302c0a3815b2cae3f3480984b72a510a6e12d9011018211aa001c05d0f961f1c38781b50006019a007d011202a114412d80c10106003c7de805f037241f2007d011202a114412d800f1fce03747d08f4684df00cc808845104b6437a007c08320224054228825b016a0a6c24c82a90f6606d402e8001001e3d1c06f90090556403c137842104f60a0c13f85e71ff63c8c80342ab80ba3d1c03d87c08553096c80880c124790a6e80a81af01064044228825b018241f40de825b00ba3d1c03d891f124212dc2c0425ba022096c203901284db087c807425b87f2404405b80b31d863b1420583fd1e8e403406f80d701ba01341d88f0f24f240247b78fe707e212dc25690150caa15bc0d78fbd00be09b415a90170b7a510412d426da022114404180c10e01096e1599115201508ae0cf8ead2995087e0ca8fcd01e6492a0ddc9031d1609ec13f8ffb153e401a0c1d2411f2d05c67f38f472cae055489c8f9681df10c4306837b01de187479f86030a7a098c87191a92a7d040621881ba8147099431083592c3a1e8c331883922dd00b6184836f0d3a189c2c791ef2c3a20c43ce881129ae11d4b054019814600b47c9805b264a006430e81710ece0404351822a8203028c0168f9300b64c940b887670c262b6436391650032187499a835703064c841ba810101ee357436e82d7071e1eac3ce95fd2b29060e19681718032187499a8ad90c461884295888f1ab9006656c86c7014600b47c9805b264a00649908357266a05c46ae91a504565654350837b1a8d00660168f9302e235742c6933501460d5c96a8831106604043ce822b043e0d9c03984d92b2a0aac18393e728fe060c00c421fa66a028c1ab92d5020208ac350802d1f2605c46ae83752566098c00684d90c72480410282d70e4905c6051933515b20d5c0779594820320c43c5802d1f26028c1ab930d056d03be350837b0dc220c43ce953f0202462a016c0a306ae4cd43508ad90d8e05c40169325234a08acaca837b01de1b84418879d2a7e462cafe82630306591c6ae40ef82e22b6499a861d07aa) (ReplayFast.packedGroup 6 0x247de8017201a00bc7f380372026054c0a68f471f2e104474640378002051c00b900d00123ef40468f47029600147cb4009805e3f9c01b81631f2e3dbc0a395291f9a066409f80e5002e4034004840f0822011480940099dc61f0480a8009201d00de00b900d028e000401b813d227200747cb84b72026056474a8f46806f00dc0178fe7028e009c030803f250e3b7c1a08557096e118c1f09013202e4b64203864f1ac500fe0138017201a00fc7cb8355005e3f9c0a3965d076201e41139013009a01160ac8f46807f005c8068147001a379a01bc017201a097c00081470822505a00dc0c926e2026200bc3fd1ede0f0c00b801b15623d1c01f802f1fce0254af990df0e1a1c6429c92888037005c7a390091ede0adc38d87c30f96201c745923b04f609fc7fd9017200e07cc54f82cf04e6403c2f395d6802f3dbc01f80370036012c0248ffb1f2e16a4022806d20123a2c927871b002e0f22036c03f005e3f9c04a806d0f72104c1e58493202501162d4803f005e3f9c0a38001282e0254036875f0f72011404d83ca80db03240178fe7028e1f2c23585652a9900de0a3800100fe3dbc01f80c9006e09547fd85a900da405c327808f0f961ee43f783cb0bca1394209901280db00bc7f38027028e000403f8037012a3dbc12a8ffb00da16a4006803f1d863b14a58809d0ebe1ee402295cf07960eac00b900f0422084c532810b082647dc7cb8edd10450276064871b0f9608ec944409588a6114480b94b1202901b6013800100da113422986330ec24d94199901680db00bc7f385a9007e03240a3809500da159479a409b802e042c1094095805e3f9c00681470002077c2b2846b25361f2c7cb87b902120f2a01bc00d1ede00fc1e180c9005e3f9c0a380012012096432a80371f9a025423687c90e32026c13d827f03be077480386f1038e4a6c8ae89a91f2d0256229844f08a2405c8079015275617dc22540378caa03240178fe7028e000401b8c4708e611b4807856508a240542479294806f1f2438c9289033204747cb402f800200bc7a380371f7a05440a490130e4e3e5a01bc02f1e8e051c00080371f2e055c8099213003a3b1a046c415009a4fdc12a9416806f00bc7a3814701e20034a93402f837a051c031815502b6595c1548f96800b003408e4003801a047a000c0b3000619f40178fe700023dbc06b8f47000a051c0aa81711f2e0c440278036800b00047b780d71e8e017406d9009000a40540178fe7035e40442b7808d08a2000c12d80c123ba1c2c38887150eb21f448dd81d310163f3416d8c0a807b01740d7845116f61c3c8ee4001800a40540178fe7202215bc228825b0182020c23587c90f8e1f3438c8759012a074404c8001007a00cc0da8ffb1e8e095480482d90139025604a8f97005e3f9c046819504e902568088005202a00bc7f3856f08a2096c060803b033e3cec04c408d800a000c34485291de6000a03cc0fb242d01b679d9288801f12dc80940058006096c80880c1000a00bc7f38183015a403403c8f47012a023401c870b0e1a1c4439187190eb201b47e6800f251245e40e78f6f0aca036c7fa90090a2e0e340c4900b01da0512007c0af001d01b6056900d04b600bc03c80951e8e023438587b30006404407f9107249601b2057c0ad201a096c0178079012a3d1c046870b0f663f9c0019011032a04c47e6900f01fe441c28b925880f300bc7f3800301ae3dbc06280ad201a404406b8f6f000600140178fe703064a2438b872300f226b477993f91f7a3e647e64079a022035c7b780ad201a4a2438e875901be40240018005005e3f9c0c186870cfa096c0608ec31d8a402c13480af071a01e454a81cd20b249c47de812914c502b60569279202502be8048fe7201609a48e640ad815a3d1c06b8f6f000600bc7f380af018b065407140af815a3d1c05783b1018902be80880af005e3f9c00180050306395c3aa8719015a3d1c06b8f6f018202620c1c1ad0356402c0a2c9ad1f79031606b8f6f000619f434480b31d863b1401e803b1ff63e5c07a94c6815f00bc7f3800500061a1c33e8ec31d8a051c0a890591f7902b60178fe72022018c04a80ad1f7a06ac93c90130aea031438887150eb21f443b280af201e04c40c18f6e8263067c10f40afa022113c14d40ad80c600bc002800301f604fc0569279030102b6001800501f6051418895a8812b00bc00280030d0e19f47618ec5028e4164b2b402f816a02dc7898f6f01ba3d1c0598e612012000c017827b050609fc7fd900703ea09c2036c517015d0016808849900da403404a80ad1e8e3f4c38587370f6612bc25f90131f7a0014a9b900b1f9a4a947cb961b0a2e1494057d259201d02b604a806d201a126400190110182035c06e8f6f1fce12bc25f90131f7a15d40d5822b1f2e02b438d878503a902b68089289032a3b9c7e64095812a03747f384af097e404c0a88fbc812b3d1c25784bf02a501b624c901100da02bc056844f201e49e425f90131f7a02541a5826d1e8e054c098426da016096c06f80dd082209a4a444131800619f4344825b2022030405b80b501663b0c7a381311fce3c4c7308f6f201200cc32a8c8b23c603b413d827f1f9a0c4c80341319e8e03143858737101254dc072924b1f9903167a3825b23b9025680884bf1f7a49e4809849904b6))))) (q (q (q (ReplayFast.packedGroup 6 0x39c0dc86ff055a2f12024d2411fcd00f67a383f90f8212640018f97006a00247e6843d2022003c7b780c91f7a06640578098805f1b9c4664029809a159480883db0b4a00a4017846915661f2c0af87ef04aa0d8c2f2402f804e0004808864f0caa405c7679008805301341ed8617202200a4559864f0caa405c80482551be249d432140298dda195c0f687a5028100160008005076200a4026841107b650743e089c10c2e2a12014c0050762159480880031f2e00247a38035019e00a41f7844d08165164003402b9cee019a014d0111e8e033c0018f97006a1594004800107f2019c38a80270fa2001c2268453017e1f6480b4007804e000423895c50c9e4024af79016800b001480685652022001c2bc857d202a114407f8f47082605d428888cd00e9001e80680031f2e1254003401d93ca097a003d0111fce00140018f97201a15940048007202a11440d781191e8e104c3e08e911c5a3dba003c005201a1594808800908c2001c7de801d1e8e005c80795570a0614144fc80611c7d0076209816d1d25005e7e991ff0199001e23090111fce034c0018f97201a010c000805f035628d40cf81931ede3f3447080bf055a2844807800707fe38b47a340078112113c83e400580063e5c80680432022404c24983fb000a3ef407380071fce16040d584612262064c00e8fcc800f000c7cb900d2022404c1fd84930aca005c00387c1005d001ea0480051f7a403480980031f2e124c004800113da211424f86c3202a27e42bd81271d560ea445689f2800b000c7cb900d2026124c0048ec5000a008c84f8169108a001a011d00d2022404c1fd80031f2e124c2b280179e8e105c00b401d8ac6145c29290b1201d00162c08fe7201a404480983fb00063e5c249800503020074a048aa6803b000c7cb81931f9a53c4017400580063e5c004952912ea064c7e64003800200f402b900d00063ef407890111da23d1c03c811f1ede1144227808b009e4464ad59015201e422408d84bf0772086c9394003a02200147a3800301e63f3402b900d00123b0c762811f1fa6114c38590170e6e3b7424c9536800b000c002807d003200f402b800502de160423080f301ea00ac00e802300523b0ca3283ef168e482485e802e80731004809400380ae403401e90130006100c0244003824a3b9c7e680030072012604d8f4680733f9c02b900d007a404c00c85650012018c01c817f0e221d64acf834f1edd000e00c80011d8a03b480a857b2022000c7a3807901ca3dba001c04902de000a076cee71f9a00f480980090ae242a438880ed1e8e05bc00240ed80ae40340048fd32021039688c96112b55026e0248120807300e4af14079801200f480984092a5e1c543e887110eb21c3438c80c300321594235845108a6113c80a9017201e492c04881bb1f9a4024acf80951fcd015e03c83b100ae00f480980190aca002400080e501e203cc7de8fcd0362026c7b7911920220304036812f0e821f440768f471d1a16041ed89c128c903b6808803d202600642b280cf0812035a060c00907f210447a380cf0181026e0788fbd01e63f340d8808500be008c1d8803d202600240008ec31d8a026c1fc84111e8e4044061952f0e161cdc2b89537202a12642308edd017e405c1568ea4813703c47de80f31f9a06c4072803d202600642b2800900da04bc3c290a90eae1c44acf8fe71d1a3d1c206952e807b3b0c762803d0262026c806805700f2109407a86172cee56642c8905c8137404409880ed1e8e047c228844f202a555c807403da0220064000911901da3d1c762803d201a19dc08f8451202a15dcaab96110a0a047201ec03d009e0ec4207807907b600a407880f31f7a3f346f8809a807b0064000911901da3d1c0048ec31d8a0a6414a813d053a402480390150afa3d148088fe7081600f209ec577053904c600c85050009047e00c81198aca03fe00495e71fa503b60b9800481c7306421240d7887a0aac235400fa0223d1c204800e80673d1c80880330012102c062d52f018620ba035cf47001201aa060c43d0586403a059c0d3001205da057ceff2a6d02b618384db21a902762ae851700123d1c7e9870b0f66496495f900e81370ec4004916707e60fc4a328e311662403c24c80bd089a4054a9b85210e724864211827912c901e600695a880db126424f83ef08c2405200bc0091fa61c543e887110fc213bc0668499002d012e2b5901508c2156a022d5371f7900be7168444802f1f048074007801a001c0a14009a02200240178fe7028e00047628017219e104c0069013023a3e5c0a68fbd001a011c867808b014a427c8478eef2ad208540e58006802f00240178fe7002e3e5c8c4861b028e00047618ec5074d00de15c95de802f3d1c00b900d07fe033c0178fe7028e052c0ac8fbd202612dc8c0952900563f3401b8ec12a4a576480a900f202e148492c93ff011d00de0a3802f1fce3d1c0a58fbd02b2404c25b8143002e40348c080370012022c00083e3049600fe943825e806f54a47e68ec302863b1402a83ff0f823a4c116900f08c2405429785211a7e151408c4017801200bc7f3814700023b0c76283b1002e3e5c0a581591f7a404c25b840f24f2050ca94805526f21f0493490151f9a14bc80b900f0a420184205864f1a7a43ac5594017828e462422083a68013) (ReplayFast.packedGroup 6 0x1401c403b800a404c20080052026008c805803b007f034c808403b801e403c04481ad05820eb40018f970926010c8b187b9078d008e0029013001e403c0018f970012404400e80d30aea3dbc0118f47006a005c20495e3201a1c543e880d6804700148099011202a00747b781bd0066034c2ba8001011639fc80b800f201e118401180bf23920ab416390072012271c32987cf05961fac80686310762104474b4033a026000c1fc83fb219e4034771817a800b001480a4023801e000492f91c912c90076001803b1f2d006e90c807724b1005601380010caa193c804909b202d00162578005095e027a007c0031f2e00547f3800f00763dba007c0151fce007480a81af202200547f3801d202a15bc228801b01a610fc011900d001e00240008ec31d8a074c1c5803f00661c2c3e38fd308d611bc7a383f90c9a011c88e90cf046601cc2808746807f404400a8fe7003a40542b7845101a6003cafa87c108d6104c0598f46803b00547f3800f00063e5caab84af003a0fe42098fcd1e8e523428b9104803b12bc508401b8046403400780090eae1d4c38780331fa63d1c20987c0802b00040048091001e404400d801508b6549400e8fbd004640347a38fd30e1e00f68088f47019e0174000803f201606dc12f8095240a46ac803401d82d6050c00e80be802b00547b7800f0002011c0ba8ec68037008c806800f001200cc3858fd31e8e05d400d4033801e1cdc25780452029006e00a8f6f001e104c8674015802a03248084015801e005425b8fbd095e405422d849900063e5c00d81991f9a4044228804e803700540018f97004640340218057001d00560018f9700363f340cc80148037003c00d8fbd2af640540dc80031f2e017c0418023201a010c00090110192114422d87c1178a0fe420982ad223601aa011c00f087a3dbc01e8048803703e48c0400f801e3dbc0198023202a006c7e6901300063e5c004843d202240341fd856b0926014427784f50932127c35b80051f7a045484781931fcd01462b5845107f6000c7cb80e900121f743ed87df225e1cdc3e58e4529ea11ac0c98fbd01aa3f9c75490088067008c80a80332021008e0018f9700363f34074800f1ede404c0008ec31d8a10f421f9011201a01440318f47019e1cbc0c98fe7074e05f425f80230139018e0078f6f00063e5c809843d201a124c021901107f610fc00d8fcd01d200240318ffb00f21cd4722407980063e5c0c98fe71ff6404c8068493000216dc77785a91b32324c0938185218e35ea031c00f1ede01440018f97202610f4806901107f610fc00d8fcd00023b0c7628299053a402432a806303263f9c94a83a70af6513c17b807d1565018e804800f1ede404432a805100063e5c809843d201a124c0008063158e3f9c6dd82f7289e4a52028c0031f2e003c7b7843d201a404400d8fcd01d2000405280031f2e404c249804307f6002402380511e8e3fec7e9870d0f6e44bc1e58113041626349f78b2c80c7000c7cb901300363f3407481a92262404200dc0990036003c7b790110066404c0018f97001210f4806849307f62a9c03e89748037003c7b79011202615ac22880031f2e10f480683fb00c611ac3e587850035018e80890130066000c7cb856b08a200240698fe700c63ef424f8535026900ce7a380cf0065003e0018f97001e3f9c01dc19f0029003e046803b202a3d1c809800f01263f32007c0c300063e5c0cc899d00f2003c806408d88b6404c0018f97202200540cc8fcd00c63ef40468099a02a024e292818e811b0324228849f009d018ea78909f2282423a01dcf47018600ce80980031f2e3d1c01a8009202210242b584510055006ea7a80d8802b00540018f9700760024019800f003603147a3401ba0220054019800f003601342089167156610ec212922904aa195480440338066005400480031f2e00ec808901300c63d1c02680930762104472e406388120312019d0110192000c7cb803b001200cc7358f468067005480880031f2e002400087a5011a3f9c0b68fbd035615cc7484015a022000c7cb803b0012403475d92891e8e1c6c398801507f6404c019849502210056808900d00123aec7a380031f2e024c00a90130826018c4de403380063e5c07380e91f7a46cc7e64015a5121c6c39880c90926391400a87bc8037404406480031f2e00ec00480332026006c80683fb09264a243de871b002a580a00dc0332026193480880031f2e00ec04c900f089e101c00d40998c9a40440018f970076003c04c901508a2006a04cc00f00024a5403c8f47082252648b3407980063e5c01d8009018900ce808803300c703240018f970076015e2579015008a1dc439c40338066193480880c900063e5c01d809308261f04807844f01321c7c3e8846f00ae1e9493c8fe70ade405202bc4131379012620787c0808b000c7cb8009093212dcabe8fbc807b103c24c80031f2e00240079557096e40547de81b928d61ce485487190e2254bc7a387a50091003e1fc800f2aae404c2039010801f0fe43e0849922ce0ecc04880031f2e00240009015001e3f3401e843b087a01348088f6f00fe00ec0cc80c901320f6c38d8c190f0a04dc022400f87f21f0424c916708b60ecc048843b087a40447b780c908a2013c7de800f01f20134071404f8106000c7cb80090002)) (q (ReplayFast.packedGroup 6 0x174c6c940798bb21baa03bc9c50a7625ba039c301043901b64b98b9900da17444c8406d97320d044c786a9132a1a7c0af837905ae187442c931b131200144c3406b8c420dd49e083070d4220c441c878b0ffa20443d890d50bd60ebc0758391091a068471e406786f64e92032c69b2765018e0d8953480bb1a9c095405783c24d3a02ac7e500a3012c027c06111cd0136b34822c80970fa400c40498dce095a005c60b1ece002a023c37b01450116022820b05be0a3402381a50641011e3c587ab0346490a022c20b0ef61cec18087af13d60c82021c20b0b1a0c2413291951e4a16ac3c7878900861cec40090ab24ee0a1c2f685f11cbe031c0cc82c108ae06cc8b4403f80c224f201ec5d30bae2aca01dc503003100e61a08018806f007400c403390a20c82014c53b1b05008ea3a85b0803b00a489092bb00461844376801d06824c248df84650016192a00ec0332762008c30886ed006e007447e9497014900de01980290dda4aec01186112762111c22e91c4806700a495d853d118e008c308868f0dda00e43668037088e4f94a0183b3077e592422e85ad00b22c9c0af909d238a0b5c01982ef053e51041b481272b6e0ca446d81f6806f18443768036807300a495d80230c221a3c3768167280600de14c866080670a5c12840298dda1844330802900460a3c00682fd0a3609540194029801a00a2015c69d240100a6014802b03b21bb496c817511fa00ce2a785a680534ec401186110dda00cc01489f080671bb4aa5402b9f0609147694029817202ec32540238d1e1bb44248f83001a0bd417e8368803b036ca45401b8dda006200bc109020e2d9a00ac68f13a5003e9fe80188017164478785ae801355fc0b2400796b24652002c3752401000e05a82c92af1000600480231e8e001c1fc80031f2e00d480880cf00ce1c543e8800f201e113c000901308d611b42b580148003001c1fc80031f2e008c7a38035000a3f9c007900f01120024000840f202240340678fd3002e009c1d692150e161c542d487b30fa23fecaeb9259188e023c2f385172012405c147839f08c631d480a900b0a8600da003c0231e8e001c80684050016405400d80031f2e008c7a3803500120074af58044803b006c0048003000e3e5c80690130926276c011817d026e003c807800b202a11541d68f47006a0f1c00e87b48017006c003900d00463d1c0018f97001212fc257817d0016404a00dc01b202100763d9841f0f4e145c8838fcc8037003c8078007201a008c7a3800907fe3f4c00b870b0e1a15943d9801b24b2300480a400780463d1c1d8800709320fbc808844d08c240540149013081215ac00e40298762001c24c83ef08c24054808937900463d1c0028fe7001e403c0048ec31d8a00a40b59529028601547e6852f0a42102c4ef402988c240540118f472022033c80b844d00063e5c01a800f201e02240048fbd037200a480482b522b100a623090151f7a06e40118f47019e405c05e805d000a3f9c007900f0112000c7cb800900521c2c38787372bca04b4805833523c900a60118f47019e000c7cb803500120192003d01100063e5c0118f47006a003c8078009089e033c2058067045a1c543e880291f7a3b8c25b8007202a15ac80940298012008c7a3840b00063e5c01a80cf00ce1c2c39b870f004e00147f3946b03724054230803c804740440119013080e00ac20883b1001e403c808844f005200ac20883b1000a3f9c026800f00664054a3284250c2e27047ef8446806700ac208802320260ec40028fe70002013403f81691f7a01b4006901100063e5c004856b29ea2e743a087e31a3e13cc08693308057008c8099011001e403c0018f970012403402183ad07f6124c1e390b10f6a1eec28b87b30fc2575c2f3812709ea13c42b284990095008e0028fe7001e104c0ba87a5219e111200ac015202900760018f97001200d4067802a800b00747b78023000a40442b7853d037a00cc02f805d1f7a3d1c867816d20261604203892080670014808856f01a6003c8078455035e02240018f97001200cc0d08e46806700747b78033201a022c00082ad030e405c15a82bb20120a448034033803a3dbc00290110ade003c8078009002e3d1c1e18e2c80470014808856f01a6003c807845500063e5c00483f90046403402183ad002e11ac7a387cb08261ee4a779012804700747b78005202215bc060400b8926100c4ed4005801e403c002844f202100160029013202a06f4005840d1e8e404400e80331edd002e01c90170046402c0d6800520264054007900f0112000c7cb800100163d1c01a80cb0076013a005c039202e008c8059015000200fc0058047007730ac15c400b800a404c80a81bd00063e5c02f800b1f7a00747b7803b201a124c0244047a02a00e480b84650046402c0d6800f201e0224000919f0d0200747b7808b008e029413d80bf05921bd48044039807200747b7404f80ba013a01cc005202640540de803900a23d1c019901080a3102480840398046402c16081ad000a404c007900f0112000c7cb80391e8e017401a80cb009f446caf14039807240340029015037a000c01dc4111dc62c8201cc0052026000c7cb84930076017c0058fbd00720126007900f075a000c7cb804300120f1c3da87bb0f661c8420f81110a2e064c8918fcc8073) (q (ReplayFast.packedGroup 6 0x345e780830bbe018409385d70bba37cc62586091bd6379498390f2810b02146fa800d141e2f3c6c2883700c2312a042ca0f010a36e40068bcf1b0a11dc041801907d2312c18386a7025243c4216408586824ef46f140838106283c27684e909ae37d46f183411b71020e26296171bea38a43618db9099e378a040c081039237d2040c0810032057c16b800d26362e646568bcf18963dd45a64081810237d42ec8df2810337cc040801927fa17346f540819be6176c69f406d82f23992024c6a12521010e0088042802b0d94112815c802301240308083120202040438015010a41943cf830100923a24036869b0f2a533c0538011015202242e785d9261a3922044c0870092005404290650f3e01cc4af4085811201240428087001a2294792820500b649d446b4083810602640428087002a012434a835d0c3a01b44189221103a1eac04490e9235a518c16b86510ada23744688609119d02660428087002a012434a835d00da1e5404485e7002202ac05494cf01723a22041c01900da012400a88c510624b543d5805b11ea0074a07865111f501b6006806d040a020a036c04900c21e743c58015010a01b2041c083013d01b604c96a324fa01b204cc8a726162312044c1270091020e1b1804880db003445240158092026c02d806d001a005445b88a5114e230424d8083010e02643d087a30e7620e451488791382568c5178890802b0034036809b0092016c00a8049010a021c0448879024e174c4ae88fb018e49d2044c049013a43a4050808911ea235c4ae879f0f460c2c1bd85df0f2e20e41a28ab507ca250a050c049010a020c04389c12b46081479288c5112a01cc3bd828a813b0214043895f1202031cad1406da7d601b200ac81d002a027404fc00d0f3a02240e48048813b0274006881d0f3a49f401b849a813b00dc47d401580da026c40e804900b61e7400a88d712be23d404cc085010e0d8200ac099014a005400c40998092016c40e879d010a026404e88d7113e0d7c47a409d8ffa021c5dd88790c2e4b3c01893070f161de404e809f1125027604180870515026640e809d001a1e7404c409d903a1e7404e800d112249f444a409fa616224204ec09f001a027204fc81d0f3a49f404f88ed103a1de40438083051608143ce927d0092016c47a864d0b26568c0e1409f8a6614d4432409d8092016c40e87790106021c45b8a2f0b261934ad188ab0a66070c458409b80c2012204cca5924fa23da044d27f116d012604c8089009202bc44c40898032022404f809b0a7645d4421409b8136022404f80850106021c0e0810701664b240d3874f060221cc04e931b003a235a04ec3e911b9026e00680890a7622aa044c08910ae012c04f4089801a214c04e885f0092213404180870112026c3a2930a81370b7c441820b006e21d2044c049109a00344298307013e02240418087050a0814105887524ea21f414487770ff617c42c4858f0b6221e436888cc8093012404d886d0a66219204dc5350a76248a04cc09d00d90126024888d00920262040c00d1181012604e80490176012429c804910b603243d18839232e21a423f809f0d561e743d5836f01361a3405290e1107602043738883286a21e42cc90bf1de61a2a040d329013d012604e804900db217c29d89068093012442d853b11d1012604d860f06de01240368019010a021c8a987a3107250d443c8599013e0d049fe808110d21a7c1ae861d0f8217fa040c085010e454c3d1883906de027c90e853b01ee210c86e88ca80db021404391530f4620e4a1a88790136183c04f80a500321ba41a094bd115e1a7c68e835c8093183c04f80a50182012403680a1003101b6a5e88bc80930124441853b1269012602480a110e1012604f921d009201b4050895080db0064307827b013e020405a806d0a0e2d5204dc09b0186031404d80c3013a032c06680d30a72033a069c085010e23ec8a98914819f021404380cf22a6243c50688a8819f229c5068018819b032c04d927d11f62e6400c40cb8136030c04480870f42200478a85f310f2033c066853b019623a2067d55112ba14e45068950819b22f401b88b6819714ec4938085010e186491480c7840a3c92061c0850112021c42d887d1106032430a87a110023c542f9887510f248a4aa882051e4a214a04dc089010e030c29c887d01360322061c0c3018d032604e8085010e216c8a9885e8187022404385ef10061e8c04280c922a6030c42d40c9813e029404e88e3121e49f424088a88187022404385ef100220d440187a30ea2027c05280850106454c9e08019118a120486e88a700ee070406140c790fa031629d892e8187041c0d340c18dce1ba44aa40bb8a72217a05cce810b763a6a059c083010e02ca05ac5030dd244f2059cf2727c6490a04ec019013a027a057c53b10990296892915e813b227428180310a0e0294455884310ca041c04e88e8814b227428180310a76214c44e85070a7620ec29d810b013a216a04fc8890a7624ea04ed0b724f9026e48885ee813314ec49f40959cd2398c3298e6c8127047410a80919cca399c36d401792da005c533810b1489023e07d905c811b17342e88ab281171f9c31d407f8116176403f88768117022c0f181291b89022e2e785d303c601fe09486b8807f0bcc0068009021600fc213893d00b6) (ReplayFast.packedGroup 6 0x772031c0190d9e161c257858480bb190c5b18f0a80ab19c433686750d1a1b541639479059201361a695b716c63c5a024c0490d1e1a34026802700de353a028ce3b029e3a7a026c01900921a3c3468d4f009a13dc24c8691023a0292026c68d009a1bac024868f058a1a746a7802705ae19c436a8aaf2aba0f848de920520f618cc3008e2527464804050404d80921a3c4318a1c80930bfc01394ac807b083c77c40238d3e0dec409400b8046002a01cc53b001d002e005957280230dd4183831f0f161eac1c8853b0021008e01186a907ce0062008c3750f2a1eac41890c510de01741c7928325aa0afc06885490169002e4b5800b009a0034008400b801601340068b748017013400580371566188c5148049106620e400687970f6200f4a3181971495002e1bd830b009a002c34e802329c6023401c822d001a021c58789730d4604a430e833d287a47ba01cc03900450136005802300aa5384026803729c6021c4b980c70b160dec183869d2cd234cc09487950e0e245c3c5879d2c9620e42a5930b10e6397c23e91ef04120aec313826a809b0154a70837b060e002c34e8ab30c4628a4024883110661e2c3ce87fd0f2e4c2c6618e5f067e0cec19e8041033603a40f5823103622aac28b806304d61d242c78f6301520ebcb25400b80160152008c05116c9002e008806b29c602342c5800d066a09ec34e8023010e25cc9f58b85261a0c1c3c787890dfa1fcc0c6848b0015004603594e3001a008c1ba808712e6004496a883110661e2c3cb930d00320d040268b7480230034011806b29c6173455986e706ea1a74008861d0b76196416b838f0f561eb43c58797261a076a035c69d006e2acc311806b05be0012035c037156600340478707107228a45ba80371566023c3838839145201ac634408f804600f4035808f12e602ec063c039045902ee1838335291221ba047c087004501ae1838023006e2acc00888590cf216c4102831d0f1241b451494e0807b008c0068b8500d62dd44a9822d2cd2237c8ba89728023008c0088ab30d961b647514011801a0324008808f00222d9401e8011170a2e9c3f482df0c362c3a047c60d14b10046047861b00222cdc01e8cdb019230a405d8ab329124dca05dc6d90d963a8c0114011807a1b4400880c701763012063c03d0022184c559860d19ae18842c6861b16460c1c350930d0f1e1e24400906d0dfa17ac9dc84750a3a106429e8527199d004636580230db200447518ab28023186c06388970c1a2cd42c6862101922c5c183801081931b4405d40c78da2082c16f819d22fa2fbc05dd3150045013e1058e408017008c59680190016306c105834128ba04a41164011a7820dd431c804f106220e410682090f161ec47ea8010809f4f04a1e9116807b1b649f58ab30046255c01e861729c6541c2e68d54807b013c01e808f8c2e538a01ec03d0b4a023c0638958811f186c047864d018e023405d40c792ae008a05dc30b1ab6011c599408f8046255c9f5861729c60234642404fa7d62aca01ed2110047239c093802329c6239c027805a8047013c01b8023156600f416f88e7001a1f941b18205011e20e41ad8e5b174e03dc4d0408f87161ec43c8930b03fe4e2201ec8e7001a008c3f28ab306c608141108b0f166e18e4328934e8047239c006803d04f6023c40d906d00321f94011860b0b2602ec91481c3155502ee102810121e62682011c4c50b26182c0118aab1256488c99d80bb241a07e469682192b45023e2c988e70c16008c00687e50d361aec9ad8019011e01cc4198aab0177561c4958485223e1c12047c4c5170a0f5c11b403d91ce00343f2869b0b26031c35d803d2a9e2c8c59985932a9e131430595870d1e1b1409d898b09ce2cbc357808f01762492063c00d0fca20743c580c7040a088413b40c7903641b440e879d11ce182c00687e5156648a406380c90ba62cca064d5ed103a1e2c0648a9129b2003a064c593103a1e741b2896b05f6098ca9f94e0818f2e9c5ba822300cd031667f885081874a0412e8f5c814718bc126402f80b6273a005c04b0015003e005800f009633aa007c061001700bc674800b19ca003c2ea8cca8017002c675802f19d2003c2ef8cca801700bc674800f1996002c2ed8ce28017028c00c86e90682002c86840a3801a27045928ce7014633b2007c0c319d6003c00c93fb0cf23932051c02f19d2301c5c3830718d6107405140c3803e003e0078ceb00b6338a007c0c3001e3392061c02f19d21734671402f80322e6400e8ce3164a00345c380c319d600bc672931b180e0d048ba8307261a1a9466e89d10f1204a43c9841d0679030e671802f0b9e3392017c02f19d600642588126818335fc3108d8081771a3c11e406b974e0dec5ba4011802201aa05cc0111ca902d60088e468163004405840b380224922057c011031502ae008919e8153004437c40a780222582052c06d1e09028668a8d192b6e31e459591771a21027e2a98280813b2b7429d8d7c81370704566409995c214ec6c040899af614ec56d40839d624e6a014c02915c50206528853b175500ee0448df50076227467d80831a7e02045e88de4807702246fa8083007634fa044c0831a7e02246f2801f87a6007a044c019024e17642e78df3096237aa042d2a3024d020e0418df5010a021e8ba80188107)))) (q (q (ReplayFast.packedGroup 6 0xcac39f861d01a2196401586ed129d00fe19a812700b60024006800700260b5c5ed801b068d00d61ba82b505620cac1838138802719341ba85e7066a016c34d9203000a503c30e87ad103e1e5c8348013057e4e6c5ed803f00164c5c5d7401388b20dd434d8631100a1e148bd87ef0bc213b426a8035037204bc009830f046a431201ac339067a0c3411a4007866a016c006800906ea049c34d803524060014a0787ab0f5a1ea43c5881f0f2e41b483480070c4a012403281b90081012652a853501ee2f1a020c3750d360c1c9a790d52736019419f836b03d2053402080e70091001e19a805b001a001a024d5cb017100d619a805b001a0dd434d804900a200d432882df06ee28f4589883921aa1ec40d0839080a30cd402d8c828093003419a805b000e0cd4093827b00b6003400483750bce1a6c01a865106ee20c441988390f3a1e5c3d8966307222a1c4fb8b7c807f0f943d4906d066a016c304906f01ee0642004c0190b720dd4093869b0d6e003401f8005281e18743d687970b764e6c0998008807f0b5c00685d3066a016c1528af709360c1c1ba869b007e16ec05681a10e7d00fe2eb800b06ea174c34d91ef20e2480441888331072131416b878b0f2e1ec41c881bd03820034152849b143e4354032807d042d00f618383750d361cfc11f939b0ada1c1c9b740358f121e2c83687ab25d61b82003cbfb024e126c65c8385000e2d3c307803c800f315c24d8d0917f61a540039201006a020a003cbfb1a12126c65c8c57070a001c4ad8695024e179c16c82dd005600d41bb92d1106209f41514035845e049c5fd8d09093632e462b80071c2216640b0861d285200d46e3878909aa1dac153402b86561cfc11f84590c6206bc3f580aa800f1a5409385e700560b5c16e804900a21bdc003939a807b315c4ad8d09024e00fc029802b80560e3c2dd803c80a71a5416b8049055e0144195873f047e116406881af014d014611785bb04b2081496840499cbe50dc3cf82050f2e4e7412c403f8d2a179c7088599007e012472f81fd10f61e7c3d1879d0f2e20e43d5939b00ca1b8487c834507220ac40a680e708b202ca024c5e704c6180430e92d12b860caa01fc695240245f4744920308b207ac3ba403d8f5a1e5c9cd40358936371c62b838506d5009e2ea85df0dd50006024803500fa1a4408e8035009201f401380010d1a1b3c36a865d007a016424c8053012a20fc26284df1c4201ec3478461017e014401f405980da00f2024c00b2ace00f601e80491e0900f601e80350d1a3c140b695dc807b00f47824051804e19c433694c0807b00f401a86d5082649e4aab8442807b014401380350ce219b4024803d0b960924123806a807b00f436a94a880a3009c00086cf0daa197433686731e6e3bc474184c30afe3ccc79482b508b2017c0dc865301aa119c29387c107f202ba024c4130069009e0138018807b00d4347955e804f00d43478f01004e002c1fe955f1df9009e01a841300023b947808655004e00f401a866d0cea1b5c367868d0daa161c782857f01ba39fc84c83a11df20b4c1a68c63024e01f410188b8806b00d401ec0012b0500d6000825f1e02014471d8035000200f477280630486102c0f880011dda195402c827b0d221a3c3468009040a19c436a82c500922c641318295198a394ca1b871321c9016634786d50d22543c940844a80931a3402e403d83e200d400086710dae1b3c34686d520c6545cb298a730c02049c01e806e806b000477280350ca219542e38f2e806b00d415a85c71e1500d671d804907f20904123869100023bb43478f0104c201643f787f90f061c54171806921ca09ec01a80c280b30fe42dc85e300b61782024c68f001601242058f1b084a171c96080591e5e396475b82b5221d018e33886d500c2049c1008c7a80ab173403c40518002098201ec6710d1a1b54831860116c50006000803d0daa1f04b3b92c1088501361fe800a809310141fe8e428003009c00040038b06045a000c68d009a021c01e8063011a012406f82530002014437580550005014601e804d010e018c04680490d1e19c436786d500c2049c0a194791cf239ec028807e811b013434786cf0d1a2fb4179812705fe0ea2031c0870d1a013401e806300922fb4030806a80c7018c1f18e7a80933a7c36b86cf0daa38ec024815520c20242043c0e1011a049c00183e301c20134346808d024e000c22683f90dd60154000824f04a63abc71d808705fa0794780856529a1021e34786d70d9e1a3436a8691010d01562dd84631e15000e338866d26ca1d8405f913500060152046c6710daa51e43468691009a038434786d70d9e02fc0288f67010f00fc08e809080a302dc1d4404d807a01f40268019016e02f428294cd08363882026c0510ce21b5400c955d0a0a559402686330c0a049a026c0190a0a5594aae80510c6619c433686750d1a1b541818ed50666181489a8003009901beadb8f1680a34d9444d82fd007a0f8c34786732a4a118429382d11e0d01260288e78807b00f402483ed020501ae34786d70d9e1a3436a8691012500f6024803d05da0bfc1f695f0807b01241f2803d0092285c031830301be002c780840b1c75018e338866d00d500f6031803d05d20e1a01ec0630d1e1a3401e406b817a000a031c0490cea018c070824721f6) (q (ReplayFast.packedGroup 6 0x4a000c041003200740038001004d00a629d802a803f00e400f4015805214ec00a4007800e14ec01940018b224b3c30b89c1239e48a44bc935b00021f04b3b8e6f06364952000c5530001009e013803b0032010430b802707a6112c0238436804f009c00540018d8e11fc09186af0002149a001c0030711008600180208093000c3754043800603f2020c00313b900fe0018886807b000c6ba403380062c22015c003176d00a60018dae8047000c64c401f80062a8a00dc003151900560018b0c8027000c52e401180062b5a007c0031591001e0018daa800b24e4001c005010a000a002c019000a000c093800f00e2001c00e801f0016177c2a640058006049c0078071000a0814003801b0091003e0018011003a01240308363040a003c00980148037008c879401596522c74450863900ae517400a93d708b20ad40dc801a8027003c003804900060d8c10280110d2a284c030801d0aca14ec5508a75110218e402b945d002a43cc9eb8459056a0b740dc849f0081003e00780028023001c001804900c200141028013180643cc2708011024d004e009800300c200141028049232a1e4441280290d76010c62185df07ca002a014c003024e001c011c4e10021004e093800300c200141028049003a31949858791104a001c98b8010800f001c001801d1b5a003e0098126800f000c024800d000e003c0938025000a08140198791104a43a426286f1003e468c014401f803e000a003c127000e01840018049000a0814879885517e1001e001801d000e004403085df186d001e262804900e60dd43d6883307224a0c0de853d0b010016b1a802a800701840e480031862324c0e48d9b158214d401f800480070064001800700c214ec02481c9245629ba003c04f009204140868061039229bc011800700fa141440a4003809e13840058003007a01f4262800d0146025c093403d809e132c0e4803d20d5000e270800b009e014403e84c503921adc001803d03010146270800b009e226c00384e10016132c0e4853b20d652bc537404f80920724b40853b174a1a54a754049801a0724316808500c2049c2c9800d12e20f549d3933b059e479c0154033a616465401940478aa613dc2c091411a25010e030872a808302c429a80b4807f03bc093403d80c200640eb81d900b6001c46c812700460f940f18637026500d630d803480772a0400c40018002079a01bc00102cd00d60008f90806307ec53f810b148d00be0218238805300a4005802f0bbe06fa017c02b040a00a4006800b0bbe126ca1190f3244e30dc08589ba80570d8c0114029806e008e02d8023000e2e7a011c00b0062008c014805b15ca00ac40e878b134a0c9c86a8b40805743a4ada4029805e016c0148019013e07ba014c031004600a4015869b00b648ac35d83c1103a43fc3c580c4805714f40178487024d00a602d8b9e804700c4011805b0016177c5ee40238062016c0058127065e175c5ed4015860e0dd438140138bbe00469d3800a80130b7c8be40058012277400c9175000a0eea004c06100260a8400c8023003a002401d849d0452015c16f85d3021e270404e4005806a00540148011000a0064332800b00562b6c55e801d13aa4b3c2728ae108322b749138f1f040a49d456f402b806a0104002803b0a764dac0308c2c80530724002c005002600e4015803d00320fa4014402b807e00140e080110016006401493fd007600349b58375005500fe00281c1005200fc008800b0032140c01d800d17964c4c5b481c525b100fe01d8005003200a4374936b262a00f6002853b1859001601e8029002200ec0058019002600345288a9714720014570801d262613f456d8a6b009e2b32002c0110076002c00c93fd15ba1a740098a970c460b7c0028a6b0d5a4fea01ec0110016006401493fd173200fc01e8ae115b6173456e403d801a004c00c801100162e649fe86e9007600f45c58bc9179607045758375262a2da201fc5030dd21864110915a807b004c00c86e900764c54150936b0939004600689710022277401e866509da52d4ac4403d802200345288ae30cca13b435d881d0fa600f400a8abd244e43d41028669092e0f14ad18ada807b2b7400885d715c5004601e801115ba00fc56d80370baa2b8201fc03d0022174456e40118022272201ec53b028e003408e8035020e004400c83411ad2135c7d44011803213e401e803f006a00542b28041038221ac55e804b14d6004401d404180260a8201fc013013633ba01ec013028e003400c84f9023a00d400a83f91f1e511401e8f3d24a2467201ec3f923be47b201ac00d010100ae5758bc88037034405340138026006c03089dc803748440094015820e042c55e4013802a004c4ee40158036008c00a80188037008c01d801b0c9a00340878971093a0c1c039879f1066562c023953f00ce098c30e94ed07be030200dc01313ba006c011c05b0111006e3cc80988027004c44e801909f2022a009c89d0032141c01d800900262af461689ef060e21cc3c487930046323a009c89d0032141c01d8009093a0eec9ef83070f121e4c011958a801300344b84007866a016c5018007066a016cb404007866a016c0068009024e179c003860900260b5c01a803f005608bc00d861d130a18e200dc60900361962015c30705ae19341ba869b007a) (ReplayFast.packedGroup 3 0x240038621003201043638005006a004c001801f06de00440078207100620e4a0c86e108321a7c775803c8023006402086c7000a00d400f8013002a00b4024836f000616341848009000e14ec2ed800b07ca004423b869f0e8620cc8b7401b804614ec00d400980322e64002c00d0032010400280070c2600dc9f58368800b004c00080030042082c00a804100320014588801d0a76006c0778043004a002400f401d800a2c4401080010006004c00a80410032003c01180ef00860094022801e800b00840008003002600542c68621003a14ec002802f0045007600080030b1a0084009803f005e006a009c00d0052))) (q (ReplayFast.packedGroup 2 0x2008c5070001003e025800080170d040004003a83a40e4001903c80130024a0e8fa4801301347d3400786f600c403b40058a221ba428882670d7d000e1ff800a80030024003800100060154020800f16220054002801900361b1c01a801f00260c2444794e50c3a098ca1f853d090d003e000801b002a) (q (ReplayFast.packedGroup 1 0x2c0008011002601d41fa8abf00063d22003c00d0002004408e800b002600244fd8007002d0016000800b0022004c002400180321b0c00040138a06) (ReplayFast.packedGroup 0 0x3c00c8005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36224 : (runProg 6 (evenMask 217) (s36224,get4 s36224 0) p36224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h78 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s36224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3806,Z7531,(R u1 Z3 1)⟩,⟨(R u65 Z856 65),Z4870,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1832 52),(R Z5429 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2767,Z5843,Z2767,Z2767⟩⟩,⟨⟨Z194,(R Z4109 u78 78),Z194,Z194⟩,⟨Z1082,(R (R Z4970 u78 78) u93 93),Z1082,Z1082⟩,⟨(R u121 Z2123 121),(R Z5525 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2959 121),(R Z6216 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4419 u93 93) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,(R Z5049 u78 78),Z1228,Z1228⟩,⟨Z2278,Z5636,Z2278,Z2278⟩,⟨Z3328,(R (R (R Z6550 u28 28) u92 92) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z598 u92 92),(R Z4748 u78 78),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5337 u93 93),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z5765 u106 106),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3546,Z7008,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R (R Z7643 u28 28) u92 92),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),Z4892,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1894 u38 38),Z5447,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2827,(R Z5862 u127 127),Z2827,Z2827⟩⟩,⟨⟨(R u102 Z289 102),Z4241,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1123,(R Z4988 u78 78),Z1123,Z1123⟩,⟨Z2202,(R Z5556 u93 93),Z2202,Z2202⟩,⟨(R u57 Z3031 57),(R (R Z6312 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4485,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5229 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z5666 u106 106),Z2310,Z2310⟩,⟨Z3382,Z6658,Z3382,Z3382⟩⟩,⟨⟨(R u46 Z665 46),Z4791,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1654 u92 92),Z5358,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u121 Z2551 121),(R Z5781 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,Z7124,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3997,(R (R Z7738 u28 28) u92 92),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R Z4934 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1969 102),Z5479,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2864,Z6008,Z2864,Z2864⟩⟩,⟨⟨Z334,(R Z4311 u127 127),Z334,Z334⟩,⟨(R u7 Z1149 7),(R (R Z5015 u78 78) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2234,(R Z5581 u93 93),Z2234,Z2234⟩,⟨(R (R Z3121 u92 92) u116 116),Z6408,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4588 u106 106) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1366 u28 28),(R Z5272 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2404,Z5687,Z2404,Z2404⟩,⟨Z3430,(R (R Z6754 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z770,(R Z4813 u93 93),Z770,Z770⟩,⟨(R u65 Z1704 65),Z5387,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2655 99),Z5800,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3663,(R (R Z7253 u28 28) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4072 u78 78),(R Z7845 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z4952 u78 78) u93 93),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5505 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6124,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4368 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),(R Z5033 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2256,(R Z5610 u106 106),Z2256,Z2256⟩,⟨(R (R Z3233 u61 61) u64 64),Z6484,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z4709,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1473 u61 61),(R Z5313 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5704 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3498,Z6897,Z3498,Z3498⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z4842,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R u99 Z1796 99),(R Z5407 u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z5821,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3729,Z7369,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R (R Z7578 u28 28) u92 92),(R u1 Z7 1)⟩,⟨Z873,(R Z4875 u127 127),Z873,Z873⟩,⟨Z1836,Z5434,Z1836,Z1836⟩,⟨(R u126 Z2800 126),(R Z5849 u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4115 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4974 u78 78) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2131 u106 106),(R Z5530 u93 93),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2963 121),Z6234,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,(R Z4432 u106 106),Z453,Z453⟩,⟨(R u57 Z1242 57),(R Z5054 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2288,Z5640,Z2288,Z2288⟩,⟨Z3341,(R (R Z6560 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z621,Z4771,Z621,Z621⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5343,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2507,(R Z5769 u106 106),Z2507,Z2507⟩,⟨Z3563,Z7059,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7659,(R u65 Z31 65)⟩,⟨Z908,Z4898,Z908,Z908⟩,⟨(R u102 Z1899 102),(R Z5453 u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2839,(R Z5868 u127 127),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z309 7),Z4263,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1127,(R Z4993 u78 78),Z1127,Z1127⟩,⟨(R Z2214 u35 35),(R Z5562 u93 93),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u121 Z3046 121),Z6340,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z503,(R Z4568 u106 106),Z503,Z503⟩,⟨Z1331,Z5244,Z1331,Z1331⟩,⟨(R Z2344 u110 110),(R Z5670 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3388,(R Z6674 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),Z4796,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1658 u92 92),(R Z5373 u106 106),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u52 Z2576 52),(R (R Z5785 u106 106) u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3614,(R (R Z7133 u28 28) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4024,(R (R Z7763 u28 28) u92 92),(R u65 Z63 65)⟩,⟨Z958,(R Z4939 u78 78),Z958,Z958⟩,⟨(R (R u102 Z1975 102) u110 110),Z5486,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2876 u127 127),Z6020,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4320,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R (R Z5019 u78 78) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2244,(R (R Z5586 u93 93) u127 127),Z2244,Z2244⟩,⟨(R u126 Z3195 126),Z6428,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z547,Z4640,Z547,Z547⟩,⟨Z1386,Z5278,Z1386,Z1386⟩,⟨Z2418,(R Z5692 u127 127),Z2418,Z2418⟩,⟨Z3445,(R (R Z6839 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨Z777,(R Z4822 u93 93),Z777,Z777⟩,⟨(R Z1735 u38 38),Z5392,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u99 Z2659 99),Z5805,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3690,Z7298,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4087 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1044,(R Z4957 u78 78),Z1044,Z1044⟩,⟨(R Z2051 u38 38),(R Z5509 u93 93),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u57 Z2947 57),(R Z6150 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4383 u93 93) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),(R Z5037 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2260,(R Z5614 u106 106),Z2260,Z2260⟩,⟨(R u126 Z3302 126),Z6500,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z577,(R Z4732 u127 127),Z577,Z577⟩,⟨(R (R Z1547 u78 78) u93 93),Z5319,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u46 Z2458 46),(R Z5753 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3505,Z6935,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),Z4847,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1803 99),Z5415,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2735,Z5829,Z2735,Z2735⟩,⟨Z3754,(R Z7418 u104 104),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R (R (R Z7592 u28 28) u92 92) u104 104),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),Z4883,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1848 99),Z5438,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u126 Z2809 126),Z5854,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4191,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z4979 u78 78),Z1105,Z1105⟩,⟨(R u46 Z2149 46),(R (R Z5544 u93 93) u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6256 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z462,Z4444,Z462,Z462⟩,⟨(R u121 Z1265 121),(R Z5198 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2292 u106 106),Z5648,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3355,(R Z6584 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4779,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5347,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R (R Z5773 u106 106) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z7073,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z7704,Z35⟩,⟨Z935,(R Z4903 u127 127),Z935,Z935⟩,⟨(R u102 Z1905 102),(R Z5467 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2848,Z5964,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z317 7),Z4283,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z4997 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2221,(R Z5567 u93 93),Z2221,Z2221⟩,⟨(R u121 Z3059 121),(R (R Z6364 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z518,(R Z4576 u106 106),Z518,Z518⟩,⟨Z1339,Z5251,Z1339,Z1339⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5677,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3415,(R Z6688 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),Z4800,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5377 u106 106),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2608 u116 116),Z5790,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3619,Z7141,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4057 u78 78),(R Z7787 u104 104),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R Z4944 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),(R Z5493 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z2885 52),Z6056,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4343,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z5023 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z5591,Z2248,Z2248⟩,⟨(R u126 Z3201 126),Z6440,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z553,Z4651,Z553,Z553⟩,⟨(R Z1391 u92 92),Z5301,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2427,Z5696,Z2427,Z2427⟩,⟨Z3458,(R (R Z6847 u28 28) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z782,(R Z4828 u106 106),Z782,Z782⟩,⟨(R u102 Z1744 102),Z5397,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2669 52),(R Z5810 u127 127),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3696,Z7334,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4095 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1070 u93 93),(R Z4961 u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2055,(R Z5515 u93 93),Z2055,Z2055⟩,⟨(R u121 Z2951 121),Z6176,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4396 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),(R (R Z5041 u78 78) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2266,Z5619,Z2266,Z2266⟩,⟨(R u126 Z3306 126),Z6518,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z585,(R Z4738 u78 78),Z585,Z585⟩,⟨Z1558,Z5324,Z1558,Z1558⟩,⟨(R u46 Z2467 46),(R Z5757 u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3521,(R (R Z6972 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),(R Z4861 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5421 u93 93) u106 106),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5835,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3776,(R Z7456 u104 104),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z7597,(R u1 Z18 1)⟩,⟨(R u84 Z894 84),Z4887,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,(R Z5442 u127 127),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z5858,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4215 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1114,(R Z4984 u78 78),Z1114,Z1114⟩,⟨Z2189,(R (R Z5549 u93 93) u106 106),Z2189,Z2189⟩,⟨(R u57 Z3021 57),Z6292,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4464,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1277 121),(R Z5212 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2297 46),(R Z5652 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3373,Z6600,Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4785 u93 93),Z657,Z657⟩,⟨Z1641,Z5354,Z1641,Z1641⟩,⟨(R u121 Z2544 121),(R Z5777 u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,Z7103,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R (R Z7733 u28 28) u92 92),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R Z4929 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1923,(R Z5471 u106 106),Z1923,Z1923⟩,⟨Z2855,Z5988,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z325 71),Z4292,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R (R Z5001 u78 78) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 Z2226 99),(R Z5574 u93 93),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u52 Z3079 52),(R Z6384 u104 104),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z529,(R Z4581 u106 106),Z529,Z529⟩,⟨(R Z1362 u28 28),(R Z5268 u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5682,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3424,Z6700,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),Z4808,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5381 u106 106) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2613,(R Z5795 u127 127),Z2613,Z2613⟩,⟨Z3635,Z7169,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4064 u78 78),Z7795,(R u65 Z71 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z4948 u78 78),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u7 Z1997 7),Z5497,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2926 u116 116),(R Z6082 u104 104),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4348,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,(R Z5029 u78 78),Z1184,Z1184⟩,⟨Z2252,Z5596,Z2252,Z2252⟩,⟨(R u126 Z3208 126),Z6460,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z561,(R Z4672 u127 127),Z561,Z561⟩,⟨(R (R Z1469 u30 30) u61 61),Z5307,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2438,Z5700,Z2438,Z2438⟩,⟨Z3472,Z6859,Z3472,Z3472⟩⟩,⟨⟨Z803,(R Z4837 u127 127),Z803,Z803⟩,⟨(R u102 Z1757 102),(R Z5402 u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 Z2677 52),Z5817,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3722,(R (R Z7358 u28 28) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z185,(R Z4103 u78 78),Z185,Z185⟩,⟨(R Z1075 u93 93),(R (R Z4965 u78 78) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2095 57),(R Z5519 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),(R (R Z6194 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4408 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,(R Z5045 u78 78),Z1224,Z1224⟩,⟨Z2274,Z5629,Z2274,Z2274⟩,⟨Z3321,(R (R Z6534 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z594,(R Z4743 u78 78),Z594,Z594⟩,⟨Z1563,(R Z5332 u93 93),Z1563,Z1563⟩,⟨Z2487,(R Z5761 u106 106),Z2487,Z2487⟩,⟨Z3528,(R (R Z6997 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z849 65),(R Z4866 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z5425 u93 93),Z1818,Z1818⟩,⟨Z2757,Z5839,Z2757,Z2757⟩,⟨Z3800,Z7483,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,Z7535,(R u1 Z4 1)⟩,⟨Z859,Z4871,Z859,Z859⟩,⟨Z1833,(R (R Z5430 u93 93) u127 127),Z1833,Z1833⟩,⟨Z2769,Z5844,Z2769,Z2769⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4111 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R (R Z4971 u78 78) u93 93),Z1088,Z1088⟩,⟨(R u121 Z2125 121),(R Z5526 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2960 121),Z6218,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z436,(R (R Z4420 u93 93) u127 127),Z436,Z436⟩,⟨Z1232,(R (R Z5050 u78 78) u127 127),Z1232,Z1232⟩,⟨Z2285,(R Z5637 u127 127),Z2285,Z2285⟩,⟨Z3333,(R (R (R Z6552 u28 28) u92 92) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z599,(R Z4749 u78 78),Z599,Z599⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5339 u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2503 u110 110),(R Z5766 u106 106),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3547,(R (R Z7043 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R (R Z7648 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),(R Z4893 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1895 u38 38),Z5448,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2830,Z5864,Z2830,Z2830⟩⟩,⟨⟨(R u102 Z292 102),Z4248,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1124,(R Z4989 u78 78),Z1124,Z1124⟩,⟨(R Z2210 u35 35),(R (R Z5558 u93 93) u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u57 Z3032 57),Z6316,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4559 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1319,Z5235,Z1319,Z1319⟩,⟨Z2332,(R Z5667 u106 106),Z2332,Z2332⟩,⟨Z3384,Z6660,Z3384,Z3384⟩⟩,⟨⟨(R u46 Z667 46),Z4792,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1655 u92 92),Z5360,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2556,(R (R Z5782 u106 106) u127 127),Z2556,Z2556⟩,⟨Z3596,(R (R Z7128 u28 28) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4011 u106 106),(R (R Z7740 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),(R Z4935 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5480 u127 127),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R Z2872 u127 127),(R Z6010 u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4313 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R (R Z5016 u78 78) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2238,(R (R Z5583 u93 93) u127 127),Z2238,Z2238⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z6410 u28 28) u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4599,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1379,(R Z5274 u106 106),Z1379,Z1379⟩,⟨Z2405,Z5688,Z2405,Z2405⟩,⟨Z3437,(R (R Z6783 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z771,(R Z4814 u93 93),Z771,Z771⟩,⟨Z1712,(R Z5389 u127 127),Z1712,Z1712⟩,⟨(R u99 Z2656 99),(R Z5801 u127 127),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3665,(R (R Z7256 u28 28) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z4076 u78 78),Z141,Z141⟩,⟨Z1023,(R Z4953 u78 78),Z1023,Z1023⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5506,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2939 57),Z6126,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4371 u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1205 u20 20),(R Z5034 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2257,(R Z5611 u106 106),Z2257,Z2257⟩,⟨(R (R Z3234 u61 61) u64 64),Z6492,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z573,Z4716,Z573,Z573⟩,⟨(R u126 Z1539 126),Z5314,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5705,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3500,(R (R Z6922 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z4843,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u99 Z1797 99),Z5409,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z5822 u127 127),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3732,Z7384,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R (R Z7588 u28 28) u92 92),(R u1 Z9 1)⟩,⟨Z882,Z4876,Z882,Z882⟩,⟨(R u52 Z1837 52),Z5435,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 Z2803 126),Z5850,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4116 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4976 u78 78) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z2141 46),(R (R Z5531 u93 93) u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2964 121),Z6236,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z456,Z4440,Z456,Z456⟩,⟨(R u57 Z1248 57),(R (R Z5055 u78 78) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2289 u106 106),(R Z5642 u127 127),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3351,(R (R Z6566 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z625,Z4772,Z625,Z625⟩,⟨Z1606,Z5344,Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z5770 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7064,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R (R Z7693 u28 28) u92 92),(R u65 Z32 65)⟩,⟨Z909,Z4899,Z909,Z909⟩,⟨(R u102 Z1900 102),(R Z5464 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2840,Z5869,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z310 7),(R Z4275 u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1128,(R Z4994 u78 78),Z1128,Z1128⟩,⟨Z2216,(R Z5563 u93 93),Z2216,Z2216⟩,⟨(R u121 Z3047 121),Z6348,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z512,(R Z4571 u106 106),Z512,Z512⟩,⟨(R Z1336 u92 92),Z5245,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2345 u110 110),(R (R Z5671 u106 106) u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3390,(R Z6676 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),Z4797,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z5374 u106 106),Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5786 u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3615,(R (R Z7134 u28 28) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R (R Z7765 u28 28) u92 92),(R u65 Z64 65)⟩,⟨Z961,(R Z4940 u78 78),Z961,Z961⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z5487 u127 127),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R Z2877 u127 127),Z6028,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4331 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5020 u78 78) u106 106) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,(R Z5588 u106 106),Z2245,Z2245⟩,⟨(R u126 Z3197 126),(R Z6432 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z548,Z4644,Z548,Z548⟩,⟨(R Z1388 u92 92),Z5283,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2420,Z5693,Z2420,Z2420⟩,⟨Z3446,(R (R Z6840 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z778,(R Z4824 u93 93),Z778,Z778⟩,⟨(R Z1738 u38 38),Z5394,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2661 u116 116),(R Z5806 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3691,Z7303,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4089 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1046,(R Z4958 u78 78),Z1046,Z1046⟩,⟨(R Z2052 u38 38),(R (R Z5511 u93 93) u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6152 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4384 u93 93) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1213 84),(R Z5038 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2261,(R Z5615 u106 106),Z2261,Z2261⟩,⟨(R u126 Z3303 126),Z6512,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z579,(R Z4735 u78 78),Z579,Z579⟩,⟨Z1553,Z5320,Z1553,Z1553⟩,⟨Z2459,(R Z5754 u106 106),Z2459,Z2459⟩,⟨Z3506,Z6937,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),(R Z4848 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1805 99),(R Z5416 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5831 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3756,(R (R Z7444 u28 28) u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R (R Z7593 u28 28) u92 92),(R u1 Z15 1)⟩,⟨(R Z888 u20 20),Z4884,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u99 Z1853 99),Z5439,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z5855,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z247,Z4195,Z247,Z247⟩,⟨Z1107,(R (R Z4981 u78 78) u106 106),Z1107,Z1107⟩,⟨Z2151,(R (R Z5545 u93 93) u106 106),Z2151,Z2151⟩,⟨Z3018,Z6260,Z3018,Z3018⟩⟩,⟨⟨Z464,Z4456,Z464,Z464⟩,⟨(R u121 Z1270 121),Z5202,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2293,(R Z5649 u127 127),Z2293,Z2293⟩,⟨Z3357,Z6588,Z3357,Z3357⟩⟩,⟨⟨Z653,Z4782,Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5349,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z5774 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,Z7078,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R Z7723 u104 104),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R Z4922 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1909,(R Z5468 u106 106),Z1909,Z1909⟩,⟨Z2850,Z5968,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z318 71),Z4284,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z4998 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2222,(R Z5570 u93 93),Z2222,Z2222⟩,⟨(R u121 Z3060 121),Z6368,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,(R Z4577 u106 106),Z519,Z519⟩,⟨(R Z1340 u92 92),Z5253,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5678,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3417,Z6690,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z719 7),(R Z4803 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5378 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),Z5791,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3620,Z7144,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4059 u78 78),(R Z7788 u104 104),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R Z4945 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1987 7),Z5494,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,(R (R Z6062 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),Z4344,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z5024 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,Z5592,Z2249,Z2249⟩,⟨(R u126 Z3203 126),Z6448,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z555,Z4660,Z555,Z555⟩,⟨(R Z1392 u92 92),(R Z5302 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2428,(R Z5697 u127 127),Z2428,Z2428⟩,⟨Z3469,Z6852,Z3469,Z3469⟩⟩,⟨⟨Z783,Z4832,Z783,Z783⟩,⟨(R u102 Z1750 102),Z5398,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2671 52),Z5814,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3708,Z7339,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z182,(R Z4096 u78 78),Z182,Z182⟩,⟨Z1072,(R Z4962 u78 78),Z1072,Z1072⟩,⟨(R Z2056 u38 38),(R Z5516 u93 93),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2952 121),Z6184,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4397 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R Z5042 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2267,(R Z5624 u127 127),Z2267,Z2267⟩,⟨(R Z3315 u127 127),Z6520,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z587,(R Z4739 u78 78),Z587,Z587⟩,⟨Z1559,(R Z5327 u93 93),Z1559,Z1559⟩,⟨(R u46 Z2469 46),(R Z5758 u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3522,Z6973,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z843 65),(R Z4862 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5422 u93 93),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2745 u61 61),(R Z5836 u127 127),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3780,Z7457,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,Z7601,(R u65 Z20 65)⟩,⟨Z895,(R Z4888 u127 127),Z895,Z895⟩,⟨Z1885,(R Z5444 u106 106),Z1885,Z1885⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z5859 u127 127),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4216 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1116,(R Z4985 u78 78),Z1116,Z1116⟩,⟨Z2190,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2190,Z2190⟩,⟨(R u57 Z3022 57),Z6300,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4468 u127 127),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1288,Z5216,Z1288,Z1288⟩,⟨(R u46 Z2299 46),(R Z5663 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3375,(R Z6610 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u46 Z659 46),Z4787,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1646,Z5355,Z1646,Z1646⟩,⟨(R u121 Z2547 121),(R (R Z5778 u106 106) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,(R (R Z7108 u28 28) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3975 u78 78),(R (R Z7735 u28 28) u92 92),(R u1 Z40 1)⟩,⟨Z943,(R Z4930 u78 78),Z943,Z943⟩,⟨(R u102 Z1956 102),(R (R Z5472 u106 106) u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2857,(R (R Z5990 u28 28) u92 92),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z326 71),Z4296,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R Z5012 u78 78) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2230 99),(R (R Z5576 u93 93) u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6392,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z535,(R Z4583 u106 106),Z535,Z535⟩,⟨(R Z1363 u28 28),(R Z5269 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5684,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3425,Z6708,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),Z4810,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5382,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u52 Z2620 52),Z5796,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3637,(R (R Z7192 u28 28) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4067 u78 78) u93 93),(R Z7808 u104 104),Z87⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4949 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5498 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z6084 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4356,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1191,(R Z5030 u78 78),Z1191,Z1191⟩,⟨Z2253,(R Z5597 u127 127),Z2253,Z2253⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6472,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z564,Z4681,Z564,Z564⟩,⟨(R (R Z1470 u30 30) u61 61),Z5308,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2449 u79 79),(R Z5701 u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3488,(R Z6874 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z804,(R Z4839 u106 106),Z804,Z804⟩,⟨(R Z1762 u106 106),Z5403,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2678 52),Z5818,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3725,Z7364,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4104 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1076,(R (R Z4966 u78 78) u93 93),Z1076,Z1076⟩,⟨(R u57 Z2097 57),(R (R Z5520 u93 93) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2956 121),(R (R Z6196 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4411 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),(R (R Z5046 u78 78) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2275,(R Z5631 u127 127),Z2275,Z2275⟩,⟨Z3322,(R (R Z6536 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z595 u92 92),(R Z4745 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1566,(R Z5333 u93 93),Z1566,Z1566⟩,⟨Z2490,(R Z5762 u106 106),Z2490,Z2490⟩,⟨Z3530,(R (R Z7000 u28 28) u92 92),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4867 u106 106) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,(R Z5426 u93 93),Z1829,Z1829⟩,⟨Z2758,Z5840,Z2758,Z2758⟩,⟨Z3801,(R (R Z7491 u28 28) u92 92),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,Z7538,(R u1 Z5 1)⟩,⟨Z864,Z4873,Z864,Z864⟩,⟨(R u52 Z1834 52),Z5431,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2770,(R Z5846 u127 127),Z2770,Z2770⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4112 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z4972 u78 78) u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2126 121),(R Z5527 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z6224,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4421,Z440,Z440⟩,⟨Z1235,(R Z5051 u78 78),Z1235,Z1235⟩,⟨Z2286,Z5638,Z2286,Z2286⟩,⟨Z3337,(R (R Z6554 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z609,(R (R Z4750 u78 78) u127 127),Z609,Z609⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5340,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z5767 u106 106) u127 127),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3550,Z7049,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R (R Z7651 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),Z4895,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,Z5449,Z1897,Z1897⟩,⟨Z2834,Z5866,Z2834,Z2834⟩⟩,⟨⟨(R Z294 u78 78),Z4255,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1125,(R (R Z4990 u78 78) u127 127),Z1125,Z1125⟩,⟨Z2212,(R Z5559 u93 93),Z2212,Z2212⟩,⟨(R u57 Z3033 57),Z6328,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R Z4560 u106 106),Z493,Z493⟩,⟨Z1320,(R Z5237 u106 106),Z1320,Z1320⟩,⟨Z2336,(R Z5668 u106 106),Z2336,Z2336⟩,⟨Z3385,Z6664,Z3385,Z3385⟩⟩,⟨⟨(R u46 Z670 46),Z4793,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1656,Z5361,Z1656,Z1656⟩,⟨Z2560,(R Z5783 u106 106),Z2560,Z2560⟩,⟨Z3609,(R (R Z7129 u28 28) u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4012 u106 106),(R (R (R Z7743 u28 28) u92 92) u104 104),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R Z4937 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5481,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R Z2873 u127 127),(R Z6012 u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4315 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R Z5017 u78 78) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R Z5584 u93 93),Z2242,Z2242⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6412 u28 28) u92 92),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4624,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1384,(R Z5275 u106 106),Z1384,Z1384⟩,⟨Z2407,Z5690,Z2407,Z2407⟩,⟨Z3441,(R Z6788 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z774,(R (R Z4816 u93 93) u106 106),Z774,Z774⟩,⟨Z1726,Z5390,Z1726,Z1726⟩,⟨Z2657,Z5802,Z2657,Z2657⟩,⟨Z3670,Z7296,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4083 u78 78) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1032,(R Z4954 u78 78),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z5507 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),(R (R Z6130 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,(R Z4372 u93 93),Z387,Z387⟩,⟨(R Z1207 u20 20),(R (R Z5035 u78 78) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2258,(R Z5612 u106 106),Z2258,Z2258⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6494 u28 28) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z574,(R Z4720 u127 127),Z574,Z574⟩,⟨(R u126 Z1541 126),Z5315,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,(R Z5706 u127 127),Z2454,Z2454⟩,⟨Z3501,Z6923,Z3501,Z3501⟩⟩,⟨⟨(R Z809 u79 79),Z4844,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u99 Z1799 99),Z5410,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z5827 u127 127),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z3752,Z7394,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R (R Z7589 u28 28) u92 92),(R u1 Z10 1)⟩,⟨Z884,Z4880,Z884,Z884⟩,⟨(R u52 Z1838 52),Z5436,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z5851 u127 127),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4119 u78 78) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4977 u78 78) u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z2143 46),(R (R Z5542 u93 93) u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6244,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z459,Z4441,Z459,Z459⟩,⟨(R u57 Z1250 57),(R (R Z5056 u78 78) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2290 u106 106),Z5644,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3352,(R (R Z6568 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4774 u106 106),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1614,Z5345,Z1614,Z1614⟩,⟨(R u57 Z2512 57),(R Z5771 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z7071,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R (R Z7696 u28 28) u92 92),(R u65 Z33 65)⟩,⟨Z915,Z4901,Z915,Z915⟩,⟨(R u102 Z1902 102),(R Z5465 u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2842,(R Z5871 u127 127),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z315 7),(R Z4276 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,(R Z4995 u78 78),Z1129,Z1129⟩,⟨(R u99 Z2217 99),(R (R Z5565 u93 93) u127 127),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u121 Z3048 121),Z6356,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,(R Z4572 u106 106),Z514,Z514⟩,⟨(R Z1337 u92 92),(R Z5248 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2346 u110 110),Z5673,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3412,(R Z6680 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z713 7),(R Z4798 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z5375 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,(R (R Z5787 u106 106) u127 127),Z2596,Z2596⟩,⟨Z3616,(R (R Z7136 u28 28) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4055 u78 78),(R (R Z7767 u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R Z969 u67 67),(R (R Z4942 u78 78) u106 106),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1977,Z5488,Z1977,Z1977⟩,⟨Z2878,Z6038,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),(R Z4332 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5021 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2246,Z5589,Z2246,Z2246⟩,⟨(R u126 Z3199 126),Z6434,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z550,(R Z4648 u127 127),Z550,Z550⟩,⟨(R Z1389 u92 92),(R Z5291 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2423,Z5694,Z2423,Z2423⟩,⟨Z3449,(R (R (R Z6843 u28 28) u92 92) u104 104),Z3449,Z3449⟩⟩,⟨⟨Z779,(R (R Z4825 u93 93) u127 127),Z779,Z779⟩,⟨(R u102 Z1739 102),Z5395,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2667 52),Z5808,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3692,(R (R Z7322 u28 28) u92 92),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4091 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1049,(R Z4959 u78 78),Z1049,Z1049⟩,⟨(R Z2053 u38 38),(R Z5512 u93 93),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2949 121),Z6166,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4391 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),(R Z5039 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2262,(R (R Z5616 u106 106) u127 127),Z2262,Z2262⟩,⟨(R u126 Z3304 126),(R Z6514 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z581,(R Z4736 u78 78),Z581,Z581⟩,⟨Z1554,Z5321,Z1554,Z1554⟩,⟨Z2461,(R Z5755 u106 106),Z2461,Z2461⟩,⟨Z3517,Z6942,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),(R Z4859 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1808 99),(R Z5418 u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5832,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3757,(R (R Z7449 u28 28) u92 92),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R (R Z7594 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),Z4885,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1859,Z5440,Z1859,Z1859⟩,⟨(R u126 Z2813 126),(R Z5856 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z259,(R Z4199 u93 93),Z259,Z259⟩,⟨Z1108,(R Z4982 u78 78),Z1108,Z1108⟩,⟨(R u46 Z2154 46),(R (R Z5546 u93 93) u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3019 57),Z6272,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z469,Z4459,Z469,Z469⟩,⟨(R u121 Z1271 121),Z5203,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2294 u106 106),Z5650,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3359,Z6592,Z3359,Z3359⟩⟩,⟨⟨Z654,(R Z4783 u127 127),Z654,Z654⟩,⟨Z1634,Z5350,Z1634,Z1634⟩,⟨(R u121 Z2541 121),(R Z5775 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R (R Z7085 u28 28) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,Z7727,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z4925 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,(R Z5469 u106 106),Z1911,Z1911⟩,⟨Z2852,Z5980,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z321 71),Z4289,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z4999 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 Z2223 99),(R (R Z5571 u93 93) u127 127),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z3069 u127 127),Z6380,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z522,(R Z4579 u106 106),Z522,Z522⟩,⟨Z1341,Z5254,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5679 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3420,Z6692,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z720 7),Z4804,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5379 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z5793,Z2611,Z2611⟩,⟨Z3632,Z7159,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4060 u78 78),Z7791,(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R Z4946 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),Z5495,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 Z2897 52),(R (R Z6064 u28 28) u92 92),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4345,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z5026 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2250,Z5593,Z2250,Z2250⟩,⟨(R u126 Z3204 126),Z6452,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z557,Z4663,Z557,Z557⟩,⟨Z1393,Z5304,Z1393,Z1393⟩,⟨Z2429,Z5698,Z2429,Z2429⟩,⟨Z3470,Z6855,Z3470,Z3470⟩⟩,⟨⟨Z801,Z4834,Z801,Z801⟩,⟨(R u102 Z1751 102),Z5400,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2672 52),(R Z5815 u127 127),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3716,Z7342,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4099 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1073 u93 93),(R Z4963 u78 78),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2083,(R Z5517 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z6188,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4399 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),(R Z5043 u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2268,Z5625,Z2268,Z2268⟩,⟨Z3318,Z6524,Z3318,Z3318⟩⟩,⟨⟨Z590,(R (R Z4741 u78 78) u106 106),Z590,Z590⟩,⟨Z1560,(R Z5328 u93 93),Z1560,Z1560⟩,⟨Z2472,(R Z5759 u106 106),Z2472,Z2472⟩,⟨Z3525,Z6981,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z845 65),(R Z4863 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5423 u93 93),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2746,(R Z5837 u127 127),Z2746,Z2746⟩,⟨Z3783,Z7458,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,Z7604,(R u65 Z21 65)⟩,⟨(R u84 Z901 84),Z4889,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1888,Z5445,Z1888,Z1888⟩,⟨Z2825,Z5860,Z2825,Z2825⟩⟩,⟨⟨(R Z271 u38 38),Z4224,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1119,(R Z4986 u78 78),Z1119,Z1119⟩,⟨Z2193,(R Z5551 u93 93),Z2193,Z2193⟩,⟨(R u57 Z3029 57),Z6304,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4476 u106 106),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5219,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2300 46),(R Z5664 u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3376,Z6628,Z3376,Z3376⟩⟩,⟨⟨(R u46 Z661 46),(R Z4789 u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1652,Z5356,Z1652,Z1652⟩,⟨(R u121 Z2548 121),(R Z5779 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z7109,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3976 u78 78),(R (R (R Z7736 u28 28) u92 92) u104 104),(R u1 Z41 1)⟩,⟨(R u84 Z944 84),(R Z4931 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 Z1957 102),Z5475,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2858,(R (R Z5992 u28 28) u92 92),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z332 71),Z4303,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R Z5013 u78 78) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 Z2232 99),(R Z5578 u93 93),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3118 u116 116),Z6400,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4584 u106 106),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1364 u28 28),(R Z5270 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,Z5685,Z2401,Z2401⟩,⟨Z3427,(R (R Z6738 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z758,Z4811,Z758,Z758⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5383,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2651 99),Z5797,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3641,(R (R Z7217 u28 28) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4068 u78 78) u93 93),Z7812,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z4950 u78 78),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u71 Z2018 71),Z5500,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2928 u104 104),Z6092,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z365 71),Z4359,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,(R Z5031 u78 78),Z1196,Z1196⟩,⟨Z2254,(R Z5608 u106 106),Z2254,Z2254⟩,⟨Z3231,(R Z6476 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R Z569 u28 28),Z4683,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5310,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5702,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3489,(R (R Z6891 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z4840,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u99 Z1793 99),Z5405,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u52 Z2680 52),Z5819,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3726,Z7366,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4107 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1077,(R (R Z4967 u78 78) u93 93),Z1077,Z1077⟩,⟨(R u57 Z2099 57),(R (R Z5522 u93 93) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2957 121),Z6200,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4412 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1226 84),(R Z5047 u78 78),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2276,Z5632,Z2276,Z2276⟩,⟨Z3323,(R (R Z6538 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R Z596 u92 92),(R Z4746 u78 78),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1574,(R Z5334 u93 93),Z1574,Z1574⟩,⟨Z2499,(R Z5763 u106 106),Z2499,Z2499⟩,⟨Z3531,Z7001,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),Z4868,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1830 52),(R Z5427 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2761,Z5841,Z2761,Z2761⟩,⟨Z3803,(R (R Z7502 u28 28) u92 92),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R (R Z7568 u28 28) u92 92),(R u1 Z6 1)⟩,⟨Z869,Z4874,Z869,Z869⟩,⟨(R u52 Z1835 52),(R Z5433 u106 106),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2771,Z5847,Z2771,Z2771⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4113 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4973 u78 78) u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z5529 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),Z6232,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z452,(R Z4431 u106 106),Z452,Z452⟩,⟨(R u57 Z1239 57),(R Z5052 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2287,Z5639,Z2287,Z2287⟩,⟨Z3339,(R (R Z6558 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z615,Z4769,Z615,Z615⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5342 u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z5768 u106 106),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3551,(R (R Z7058 u28 28) u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7652,(R u65 Z30 65)⟩,⟨(R u84 Z906 84),Z4896,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1898 102),Z5452,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2836,(R Z5867 u127 127),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z302 7),(R Z4259 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1126,(R (R Z4992 u78 78) u106 106),Z1126,Z1126⟩,⟨(R Z2213 u35 35),(R Z5561 u93 93),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u57 Z3034 57),(R Z6332 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z496,(R Z4567 u106 106),Z496,Z496⟩,⟨Z1322,Z5241,Z1322,Z1322⟩,⟨(R Z2342 u110 110),(R Z5669 u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3386,Z6672,Z3386,Z3386⟩⟩,⟨⟨(R Z673 u30 30),Z4794,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1657 u92 92),(R Z5362 u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u52 Z2564 52),(R Z5784 u106 106),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3613,(R (R (R Z7132 u28 28) u92 92) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R (R (R Z7762 u28 28) u92 92) u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R (R Z4938 u78 78) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5484,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R Z2875 u127 127),Z6016,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4316 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R (R Z5018 u78 78) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2243,(R (R Z5585 u93 93) u127 127),Z2243,Z2243⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6416,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z546,Z4636,Z546,Z546⟩,⟨Z1385,(R (R Z5276 u106 106) u127 127),Z1385,Z1385⟩,⟨Z2413,Z5691,Z2413,Z2413⟩,⟨Z3443,(R (R Z6808 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨Z775,(R Z4820 u93 93),Z775,Z775⟩,⟨(R Z1734 u38 38),Z5391,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u99 Z2658 99),Z5804,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3689,(R (R Z7297 u28 28) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4084 u78 78) u106 106),Z163,Z163⟩,⟨Z1038,(R (R Z4956 u78 78) u106 106),Z1038,Z1038⟩,⟨Z2047,(R Z5508 u127 127),Z2047,Z2047⟩,⟨(R u57 Z2945 57),(R (R Z6132 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4376 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1208 u20 20),(R Z5036 u78 78),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2259,(R Z5613 u106 106),Z2259,Z2259⟩,⟨(R u126 Z3301 126),(R (R Z6496 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z576,Z4724,Z576,Z576⟩,⟨(R u126 Z1544 126),(R Z5317 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 Z2455 46),(R Z5707 u127 127),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3503,Z6928,Z3503,Z3503⟩⟩,⟨⟨Z811,Z4846,Z811,Z811⟩,⟨(R u99 Z1802 99),(R Z5411 u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2719,Z5828,Z2719,Z2719⟩,⟨Z3753,(R (R Z7413 u28 28) u92 92),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3833,(R (R Z7591 u28 28) u92 92),(R u1 Z11 1)⟩,⟨(R Z885 u20 20),(R Z4882 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1846 99),Z5437,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u126 Z2807 126),(R Z5852 u127 127),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4120 u78 78) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R (R (R Z4978 u78 78) u93 93) u127 127),Z1103,Z1103⟩,⟨(R u46 Z2147 46),(R (R Z5543 u93 93) u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6248,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z461,Z4443,Z461,Z461⟩,⟨(R u57 Z1251 57),Z5196,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2291 u106 106),(R Z5646 u127 127),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3353,Z6580,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z4775,(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5346,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z5772 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R (R Z7072 u28 28) u92 92),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3881,Z7701,(R (R u65 Z34 65) u67 67)⟩,⟨Z917,(R Z4902 u127 127),Z917,Z917⟩,⟨(R u102 Z1903 102),(R Z5466 u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2843,(R Z5872 u127 127),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z316 7),Z4279,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z4996 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 Z2220 99),(R Z5566 u93 93),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u121 Z3058 121),(R (R Z6362 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z515,(R Z4575 u106 106),Z515,Z515⟩,⟨(R Z1338 u92 92),Z5249,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2347,Z5674,Z2347,Z2347⟩,⟨Z3413,(R Z6686 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),(R Z4799 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1677 1),(R Z5376 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2607 u116 116),(R (R Z5788 u106 106) u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3617,(R Z7140 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4056 u78 78),Z7772,(R u65 Z66 65)⟩,⟨(R u84 Z997 84),(R Z4943 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),Z5492,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2884 52),Z6042,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4340,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z5022 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,Z5590,Z2247,Z2247⟩,⟨(R u126 Z3200 126),Z6436,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z551,Z4649,Z551,Z551⟩,⟨(R Z1390 u92 92),Z5300,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2425,Z5695,Z2425,Z2425⟩,⟨Z3454,(R (R Z6844 u28 28) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z780,Z4826,Z780,Z780⟩,⟨Z1741,(R Z5396 u127 127),Z1741,Z1741⟩,⟨(R u52 Z2668 52),Z5809,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3694,(R (R Z7333 u28 28) u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4092 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1062,(R Z4960 u78 78),Z1062,Z1062⟩,⟨(R Z2054 u38 38),(R Z5513 u93 93),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2950 121),Z6172,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4392 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1217,(R Z5040 u78 78),Z1217,Z1217⟩,⟨Z2264,Z5617,Z2264,Z2264⟩,⟨(R u126 Z3305 126),(R Z6516 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z583,(R (R Z4737 u78 78) u93 93),Z583,Z583⟩,⟨Z1557,Z5322,Z1557,Z1557⟩,⟨Z2463,(R Z5756 u106 106),Z2463,Z2463⟩,⟨Z3519,(R (R Z6961 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z825 1),(R Z4860 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5419 u93 93),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5834 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3763,(R (R Z7452 u28 28) u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R (R Z7596 u28 28) u92 92),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),Z4886,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5441,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z5857,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z268,Z4205,Z268,Z268⟩,⟨Z1113,(R Z4983 u78 78),Z1113,Z1113⟩,⟨(R Z2160 u58 58),(R (R Z5548 u93 93) u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3020 57),Z6284,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z480,Z4460,Z480,Z480⟩,⟨(R u121 Z1276 121),Z5210,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z5651 u127 127),Z2295,Z2295⟩,⟨Z3372,Z6598,Z3372,Z3372⟩⟩,⟨⟨(R u46 Z656 46),Z4784,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1640,(R Z5353 u106 106),Z1640,Z1640⟩,⟨(R u121 Z2542 121),(R Z5776 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,(R (R Z7097 u28 28) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,Z7729,(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R (R Z4927 u78 78) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1914,(R Z5470 u106 106),Z1914,Z1914⟩,⟨Z2854,Z5984,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z322 71),Z4291,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5000 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 Z2224 99),(R Z5573 u93 93),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3071,(R Z6382 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z523,(R Z4580 u106 106),Z523,Z523⟩,⟨Z1358,(R Z5257 u127 127),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5681,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3422,Z6698,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),Z4807,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5380 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),Z5794,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3633,(R Z7163 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4063 u78 78),Z7793,(R u65 Z70 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4947 u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1993 7),Z5496,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2925 u104 104) u116 116),Z6068,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4347,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z5027 u78 78),Z1182,Z1182⟩,⟨Z2251,Z5594,Z2251,Z2251⟩,⟨(R u126 Z3206 126),(R (R Z6456 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z559,Z4664,Z559,Z559⟩,⟨Z1461,Z5305,Z1461,Z1461⟩,⟨Z2432,Z5699,Z2432,Z2432⟩,⟨Z3471,(R Z6858 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z802,Z4835,Z802,Z802⟩,⟨Z1754,Z5401,Z1754,Z1754⟩,⟨(R u52 Z2674 52),(R Z5816 u127 127),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3718,(R (R Z7353 u28 28) u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4100 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1074 u93 93),(R Z4964 u78 78),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2086 57),(R Z5518 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),Z6192,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4407 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,(R Z5044 u78 78),Z1223,Z1223⟩,⟨Z2273,Z5626,Z2273,Z2273⟩,⟨Z3320,Z6532,Z3320,Z3320⟩⟩,⟨⟨(R Z593 u92 92),(R Z4742 u78 78),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1562,(R (R Z5330 u93 93) u106 106),Z1562,Z1562⟩,⟨Z2486,(R (R Z5760 u106 106) u127 127),Z2486,Z2486⟩,⟨Z3527,(R (R Z6992 u28 28) u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z847 65),(R Z4865 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5424 u93 93),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2748,Z5838,Z2748,Z2748⟩,⟨Z3795,Z7460,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R (R Z7633 u28 28) u92 92),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),Z4891,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1893 u38 38),Z5446,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2826,(R Z5861 u127 127),Z2826,Z2826⟩⟩,⟨⟨(R u102 Z286 102),Z4231,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1121,(R Z4987 u78 78),Z1121,Z1121⟩,⟨Z2196,(R Z5553 u93 93),Z2196,Z2196⟩,⟨(R u57 Z3030 57),(R (R Z6310 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4477,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5227 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),(R Z5665 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3380,(R Z6656 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z663,Z4790,Z663,Z663⟩,⟨(R Z1653 u92 92),Z5357,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u121 Z2550 121),(R Z5780 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,(R (R Z7118 u28 28) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3988,(R (R Z7737 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),(R Z4932 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1960 102),Z5478,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2863,Z5996,Z2863,Z2863⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4308,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u7 Z1148 7),(R (R Z5014 u78 78) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 Z2233 99),(R (R Z5580 u93 93) u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6404,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z4587 u106 106) u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1365 u28 28),(R Z5271 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,(R Z5686 u127 127),Z2402,Z2402⟩,⟨Z3428,Z6744,Z3428,Z3428⟩⟩,⟨⟨Z764,(R Z4812 u127 127),Z764,Z764⟩,⟨(R u65 Z1703 65),Z5384,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z5799,Z2652,Z2652⟩,⟨Z3661,(R (R Z7248 u28 28) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4071 u78 78),Z7814,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z4951 u78 78) u127 127),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u71 Z2019 71),(R Z5502 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6100,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4360,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,(R Z5032 u78 78),Z1197,Z1197⟩,⟨Z2255,(R Z5609 u106 106),Z2255,Z2255⟩,⟨(R (R Z3232 u61 61) u64 64),Z6480,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4691 u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5311 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5703,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3491,Z6892,Z3491,Z3491⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4841,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u99 Z1794 99),Z5406,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u52 Z2683 52),Z5820,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3727,Z7367,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4108 u78 78),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1079,(R (R (R Z4969 u78 78) u93 93) u106 106),Z1079,Z1079⟩,⟨(R u121 Z2121 121),(R Z5524 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2958 121),Z6212,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4416 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),(R Z5048 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2277,Z5634,Z2277,Z2277⟩,⟨Z3326,(R (R Z6548 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z597 u92 92),(R Z4747 u78 78),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1584,(R Z5335 u93 93),Z1584,Z1584⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z5764 u106 106),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3545,Z7005,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),Z4869,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,(R Z5428 u93 93),Z1831,Z1831⟩,⟨Z2766,(R Z5842 u127 127),Z2766,Z2766⟩,⟨Z3805,(R (R Z7527 u28 28) u92 92),Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36224 ok36224)
