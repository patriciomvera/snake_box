import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s29224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080969471201902603) (lf 57349) (lf 57349)) (node (lf 15369281669) (lf 1026919677798334516) (lf 15369281669) (lf 15369281669)) (node (lf 114912455614661) (lf 9150666050922397696102) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577650871) (lf 1071965575314260038) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887652990688889487364) (lf 819738698957897752) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 8265042165009354391606) (lf 4228259887) (lf 4228259887)) (node (lf 1613973) (lf 6124985642184786214924) (lf 1613973) (lf 1613973)) (lf 3195163)) (node (node (lf 10256777044238889312262) (lf 6715425576528734748700) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015642841239) (lf 1080987063388209210) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321435) (lf 828747003898052630) (lf 15101321435) (lf 15101321435)) (lf 3162439)) (node (node (lf 846764701413228684) (lf 8486529180390187106332) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602264933595545760) (lf 9150593976835685220424) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121000009) (lf 7674737335355692335136) (lf 8121000009) (lf 8121000009)) (lf 900803493189845003))) (node (node (node (lf 1335443) (lf 117656200593419) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 9150485879449511854132) (lf 11879637157) (lf 11879637157)) (node (lf 14698504387) (lf 7305604282303086018568) (lf 14698504387) (lf 14698504387)) (node (lf 17249018097) (lf 8191291226307494019142) (lf 17249018097) (lf 17249018097))) (node (node (lf 3288473613) (lf 1080947480969297944) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 9150566945342316298294) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 6272586616372495335436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227943)) (node (node (lf 1261025489527685140) (lf 8412535038512355262492) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16711622839) (lf 8412616123096857378880) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 999900282413105174) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 53328528777241) (lf 8264961094718503436332) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 9150566962934502342742) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291535) (lf 7453367401470543560740) (lf 69826438291535) (lf 69826438291535)) (lf 85770362912779))) (node (node (node (lf 10000343173) (lf 126452293746699) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 8486511179185817124916) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 8781397851398063046664) (lf 7449731147) (lf 7449731147)) (lf 3449251)) (node (node (lf 12013707411) (lf 8855337958876459368472) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1116992771602710582) (lf 12282388627) (lf 12282388627)) (node (lf 2039961) (lf 7305676342096147333132) (lf 2039961) (lf 2039961)) (lf 3375413)) (node (node (lf 6789122479188201341064) (lf 7896071240443822080028) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559213) (lf 9150566950839874437184) (lf 12953559213) (lf 12953559213)) (node (lf 15369781412) (lf 8191120065332397817882) (lf 15369781412) (lf 15369781412)) (lf 3424613)) (node (node (lf 123708011454621) (lf 8412616112101741101100) (lf 123708011454621) (lf 123708011454621)) (node (lf 1876165) (lf 1117010363788755030) (lf 1876165) (lf 1876165)) (node (lf 140753663541424) (lf 8781587019075087368230) (lf 140753663541424) (lf 140753663541424)) (lf 1008905279020367883))) (node (node (node (lf 40133852274697) (lf 7895981166252251250712) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511147) (lf 1008906378532044854) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 7453340364479616499720) (lf 1728595) (lf 1728595)) (lf 3162383)) (node (node (lf 10537312403) (lf 8412724187497681911832) (lf 10537312403) (lf 10537312403)) (node (lf 846777897163571348) (lf 109959619084346) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 794715) (lf 828747003763834900) (lf 794715) (lf 794715)) (lf 3506491)) (node (node (lf 15944730714125) (lf 8043744272225569259548) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719070832541742) (lf 1116998269160849472) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 131407143297191) (lf 828755800662294560) (lf 131407143297191) (lf 131407143297191)) (lf 3506553)) (node (node (lf 1351717) (lf 1026915281496997932) (lf 1351717) (lf 1351717)) (node (lf 126457260597442) (lf 8486529217773582450784) (lf 126457260597442) (lf 126457260597442)) (node (lf 135255098540210) (lf 7674728336952530599984) (lf 135255098540210) (lf 135255098540210)) (lf 117653516009483)))) (node (node (node (node (lf 548869) (lf 963880277192015883) (lf 548869) (lf 548869)) (node (lf 56628540137507) (lf 7379562419573154644020) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455614601) (lf 5460866824533992112136) (lf 114912455614601) (lf 114912455614601)) (node (lf 17249018103) (lf 1071978769453793374) (lf 17249018103) (lf 17249018103))) (node (node (lf 11611119757) (lf 8264961083723387158552) (lf 11611119757) (lf 11611119757)) (node (lf 7449468971) (lf 9150485880549023481910) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 7010429357724455305228) (lf 52232641372183) (lf 52232641372183)) (lf 3391773)) (node (node (lf 12282175639) (lf 7896017197248293535772) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 1080989262411497530) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338129) (lf 7010501420816051503126) (lf 6510338129) (lf 6510338129)) (lf 3293511)) (node (node (lf 1319063) (lf 8855473069064303984668) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 9150611991234194735176) (lf 1597507) (lf 1597507)) (node (lf 16040681643) (lf 7231871364596804927524) (lf 16040681643) (lf 16040681643)) (lf 83571339624459))) (node (node (node (lf 1089541) (lf 1117012562409111563) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 8412679166894570913844) (lf 11879637129) (lf 11879637129)) (node (lf 14027366541) (lf 828750301493461000) (lf 14027366541) (lf 14027366541)) (lf 17248952513)) (node (node (lf 5435957257) (lf 7896071238244798824472) (lf 5435957257) (lf 5435957257)) (node (lf 131954281685164) (lf 8855446061760190873654) (lf 131954281685164) (lf 131954281685164)) (node (lf 1761433) (lf 7453178237092054122508) (lf 1761433) (lf 1761433)) (lf 3162411)) (node (node (lf 84122774184073) (lf 819740902544556060) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 900825487046672448) (lf 12416622745) (lf 12416622745)) (node (lf 15369789635) (lf 8781541974282720559126) (lf 15369789635) (lf 15369789635)) (lf 3391835)) (node (node (lf 53330676293649) (lf 981879282807029804) (lf 53330676293649) (lf 53330676293649)) (node (lf 11953940559313576148996) (lf 8855446079352376918102) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194343) (lf 8191291207615796346916) (lf 16175194343) (lf 16175194343)) (lf 864785690750451723))) (node (node (node (lf 11074117765) (lf 7379400274593406222360) (lf 11074117765) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 8486529193584326639668) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 7010555456314998652936) (lf 1712209) (lf 1712209)) (lf 3178761)) (node (node (lf 12013756563) (lf 8265105198911463276568) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856916) (lf 1008911876090232890) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711753881) (lf 909828289194442764) (lf 16711753881) (lf 16711753881)) (lf 3506485)) (node (node (lf 10404368996933625331722) (lf 8486367050803601473564) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12684992669) (lf 8855446067257749012544) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 855785094605422618) (lf 1892455) (lf 1892455)) (lf 3309935)) (node (node (lf 2886000675) (lf 8265105209906579554348) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 9150593986731289870426) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 936849888971980842) (lf 974947) (lf 974947)) (lf 1116991671687872523))) (node (node (node (lf 9740205143286557491204) (lf 8855211858086892765208) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460059277) (lf 1116992771199549494) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586627) (lf 7674728314962298044424) (lf 6107586627) (lf 6107586627)) (lf 3293455)) (node (node (lf 10537345173) (lf 1008889887871205400) (lf 10537345173) (lf 10537345173)) (node (lf 1499191) (lf 1035945568885194810) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 7674566191972782178324) (lf 1826911) (lf 1826911)) (lf 3309887)) (node (node (lf 88521223397525) (lf 9150548916650155622428) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 8486466154184659615816) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071983720075411622) (lf 828759099197227040) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3416479)) (node (node (lf 55528894341157) (lf 9150666019036560490540) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 8855473106447699329120) (lf 1646665) (lf 1646665)) (node (lf 8121147447) (lf 882809992917844030) (lf 8121147447) (lf 8121147447)) (lf 125351036928011)))) (node (node (node (node (lf 548875) (lf 1035937872303685643) (lf 548875) (lf 548875)) (node (lf 10847144912192639614982) (lf 8486367063997741006900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490495625) (lf 6051207670890045292552) (lf 13490495625) (lf 13490495625)) (node (lf 2105533) (lf 7674737351848366751806) (lf 2105533) (lf 2105533))) (node (node (lf 385041) (lf 9150404799263056248856) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 8412679167994082541622) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248573974) (lf 7674512144379207122956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3244321)) (node (node (lf 118209782145171) (lf 8855247889082935050268) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 1117019159478976570) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457250336) (lf 7453250300183650320406) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195211)) (node (node (lf 1564827) (lf 1080949680932519964) (lf 1564827) (lf 1564827)) (node (lf 13356277955) (lf 1035937873914544200) (lf 13356277955) (lf 13356277955)) (node (lf 15973564586) (lf 7453250307880231714852) (lf 15973564586) (lf 15973564586)) (lf 864776894657298443))) (node (node (node (lf 4630585349) (lf 1035951066443415563) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 963869284760207412) (lf 12416491657) (lf 12416491657)) (node (lf 13557596300) (lf 6125057697579801018376) (lf 13557596300) (lf 13557596300)) (lf 3195139)) (node (node (lf 1204243) (lf 8486367048604578218008) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 8855464076158700388406) (lf 3557187619) (lf 3557187619)) (node (lf 16711868617) (lf 828750301761896460) (lf 16711868617) (lf 16711868617)) (lf 3309867)) (node (node (lf 10268893321) (lf 981870486714007580) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 8486466149786613104704) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 7453205266386399789082) (lf 15504007331) (lf 15504007331)) (lf 3244383)) (node (node (lf 10625756967207516176400) (lf 1116987273641410604) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13490495683) (lf 8855464093750886432854) (lf 13490495683) (lf 13490495683)) (node (lf 7584210993) (lf 882806693175001126) (lf 7584210993) (lf 7584210993)) (lf 1035922479140667403))) (node (node (node (lf 13221798021) (lf 8412417942723020161048) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 8855473082258443518004) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540187664) (lf 855785093397463048) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3293449)) (node (node (lf 29138736029715) (lf 9150548914451132366872) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973740181) (lf 1116998268757737530) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376087579) (lf 8191210129628363997196) (lf 6376087579) (lf 6376087579)) (lf 3424567)) (node (node (lf 14698127515) (lf 7896107269240841109532) (lf 14698127515) (lf 14698127515)) (node (lf 35738356244527) (lf 8855464081656258527296) (lf 35738356244527) (lf 35738356244527)) (node (lf 6912794663) (lf 8191291202118238208026) (lf 6912794663) (lf 6912794663)) (lf 3391859)) (node (node (lf 12013838499) (lf 8265123224305089069100) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 9150612001129799385178) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 679987) (lf 8191210146121038413866) (lf 679987) (lf 679987)) (lf 963870381587218443))) (node (node (node (lf 13490135177) (lf 810731499703140376) (lf 13490135177) (lf 13490135177)) (node (lf 103915460010125) (lf 8265006136212335362102) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 8191246156226359771144) (lf 1728659) (lf 1728659)) (lf 3162391)) (node (node (lf 10537312389) (lf 1026904286380720152) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 1008926169741606970) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701911) (lf 882806691967041556) (lf 69825498701911) (lf 69825498701911)) (lf 3440961)) (node (node (lf 103914386186389) (lf 8855419025868775440412) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 8265123239698251857992) (lf 175926222913568) (lf 175926222913568)) (node (lf 7584145509) (lf 855785095008075808) (lf 7584145509) (lf 7584145509)) (lf 3441023)) (node (node (lf 12148056227) (lf 8043600170231632674868) (lf 12148056227) (lf 12148056227)) (node (lf 5436416071) (lf 1080987064327864416) (lf 5436416071) (lf 5436416071)) (node (lf 7986798679) (lf 999903583229689918) (lf 7986798679) (lf 7986798679)) (lf 136347495383051)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923970718318603) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 8265042163909842763828) (lf 15503515811) (lf 15503515811)) (node (lf 1486230763019452426) (lf 7305586267904576503816) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1720444884563640382) (lf 7674737355146901635140) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 647215) (lf 963853888912834584) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 963870384271835190) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038103) (lf 828744804203675660) (lf 14967038103) (lf 14967038103)) (lf 3195173)) (node (node (lf 18143619768341) (lf 7084369465202851627036) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526455) (lf 136347898544186) (lf 12953526455) (lf 12953526455)) (node (lf 15101206689) (lf 855785094336987158) (lf 15101206689) (lf 15101206689)) (lf 3211601)) (node (node (lf 1827007) (lf 8264952087519248678956) (lf 1827007) (lf 1827007)) (node (lf 13624729795) (lf 8265123247394833252438) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574823) (lf 936849888569327652) (lf 69826572574823) (lf 69826572574823)) (lf 1035913683047514123))) (node (node (node (lf 2483200005) (lf 123153758814219) (lf 2483200005) (lf 2483200005)) (node (lf 96768164659336) (lf 8855419039062914973748) (lf 96768164659336) (lf 96768164659336)) (node (lf 6376005711) (lf 7674584199774221926408) (lf 6376005711) (lf 6376005711)) (lf 3260675)) (node (node (lf 1812127763) (lf 8043681219631762702360) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 9150620988537844842550) (lf 12282405043) (lf 12282405043)) (node (lf 2040033) (lf 7305658327697637818380) (lf 2040033) (lf 2040033)) (lf 3178801)) (node (node (lf 10268876937) (lf 1080949679992553500) (lf 10268876937) (lf 10268876937)) (node (lf 1414164371814629402) (lf 8265123235300205346880) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6778806309) (lf 828755800259641370) (lf 6778806309) (lf 6778806309)) (lf 3408225)) (node (node (lf 12953329817) (lf 9150449846254446313516) (lf 12953329817) (lf 12953329817)) (node (lf 15369576645) (lf 9150621006130030886998) (lf 15369576645) (lf 15369576645)) (node (lf 141303419363505) (lf 999900283486847014) (lf 141303419363505) (lf 141303419363505)) (lf 98959939239947))) (node (node (node (lf 319495) (lf 702645113209454616) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 1080962875072053300) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16174948553) (lf 999900281473581064) (lf 16174948553) (lf 16174948553)) (lf 3244301)) (node (node (lf 10182728842672787832836) (lf 8486484142194890063896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916265447589) (lf 1026930672914726970) (lf 103916265447589) (lf 103916265447589)) (node (lf 120410684874907) (lf 8191264172823892541452) (lf 120410684874907) (lf 120410684874907)) (lf 3359035)) (node (node (lf 1286173) (lf 8486403079600620503068) (lf 1286173) (lf 1286173)) (node (lf 69823350956079) (lf 9150620994035402981440) (lf 69823350956079) (lf 69823350956079)) (node (lf 131407143526567) (lf 7453223284083444187168) (lf 131407143526567) (lf 131407143526567)) (lf 3375481)) (node (node (lf 15235080355) (lf 8486511174787770613804) (lf 15235080355) (lf 15235080355)) (node (lf 127007083520195) (lf 1035947769519194202) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023603) (lf 936849889374634032) (lf 2023603) (lf 2023603)) (lf 1026920777309929483))) (node (node (node (lf 352267) (lf 8412526029114077249560) (lf 352267) (lf 352267)) (node (lf 846771849111306380) (lf 9150449851752004452406) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 5534689831825006821388) (lf 14698569923) (lf 14698569923)) (lf 3293463)) (node (node (lf 1237015) (lf 9150666008041444212760) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1117012562409111610) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451407) (lf 7305766418486741418004) (lf 69825364451407) (lf 69825364451407)) (lf 3178821)) (node (node (lf 103914654638221) (lf 8486511165991677591580) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197695665) (lf 981894678385999944) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584145481) (lf 999900283084193824) (lf 7584145481) (lf 7584145481)) (lf 774702701744422923)) (node (node (lf 11611185285) (lf 8855256909476329340980) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 1035953267077333092) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130775) (lf 999906881764573252) (lf 16712130775) (lf 16712130775)) (lf 1008911876090232843))))) (node (node (node (node (node (lf 90117) (lf 1116998268757737483) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 1035926877187293236) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 1080990362862747750) (lf 13490512069) (lf 13490512069)) (node (lf 1117028512710705334) (lf 936859785516154954) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 95118293049477) (lf 7084369463003828371480) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 8412616117599299239990) (lf 7449485359) (lf 7449485359)) (node (lf 14094467220) (lf 6272559594774731063308) (lf 14094467220) (lf 14094467220)) (lf 3244315)) (node (node (lf 10256777044238822162438) (lf 810733698726395932) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322663) (lf 1117015860944044090) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967070935) (lf 828750302432985110) (lf 14967070935) (lf 14967070935)) (lf 3211591)) (node (node (lf 846763051944411276) (lf 8855464061865049227292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595480224) (lf 1008916276150272072) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121098313) (lf 8191246169420499304480) (lf 8121098313) (lf 8121098313)) (lf 1008889885857349643))) (node (node (node (lf 1597587) (lf 1008926169741606923) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 900818889976905780) (lf 12416508069) (lf 12416508069)) (node (lf 14027415749) (lf 7453178234893030866952) (lf 14027415749) (lf 14027415749)) (node (lf 17249018081) (lf 8781587036667273412678) (lf 17249018081) (lf 17249018081))) (node (node (lf 5435957261) (lf 1116976278525132824) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 981884782781349942) (lf 16174686381) (lf 16174686381)) (node (lf 1843415) (lf 6493947545257412608012) (lf 1843415) (lf 1843415)) (lf 3260711)) (node (node (lf 1261021641035644936) (lf 8486322014807327686684) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136901614297241) (lf 8486403099391829803072) (lf 136901614297241) (lf 136901614297241)) (node (lf 6778806307) (lf 7674701301061115166742) (lf 6778806307) (lf 6778806307)) (lf 3408215)) (node (node (lf 53330676293661) (lf 8412535047308448284716) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 981902374967394390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438291503) (lf 7674728330355460833316) (lf 69826438291503) (lf 69826438291503)) (lf 810742494416699403))) (node (node (node (lf 11074084997) (lf 131949851967499) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 8855446060660679245876) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 7231889363602151653384) (lf 6375989319) (lf 6375989319)) (lf 3514795)) (node (node (lf 14161191059) (lf 9150485864056349065240) (lf 14161191059) (lf 14161191059)) (node (lf 819754100241744018) (lf 900825483422728250) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16711950537) (lf 8191120057635816423436) (lf 16711950537) (lf 16711950537)) (lf 3391797)) (node (node (lf 1269787) (lf 8043645193033766928412) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 981890280339488832) (lf 12953559197) (lf 12953559197)) (node (lf 125909249589412) (lf 7453277323980437848090) (lf 125909249589412) (lf 125909249589412)) (lf 3457381)) (node (node (lf 1008911880453062808) (lf 9150485875051465343020) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1613957) (lf 8412724223781565628506) (lf 1613957) (lf 1613957)) (node (lf 132507124760752) (lf 8781650069469870669862) (lf 132507124760752) (lf 132507124760752)) (lf 1026919677798285323))) (node (node (node (lf 9739988966106397196292) (lf 8043555118842196099096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 1026920777309962294) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 7674701293364533772296) (lf 6107619411) (lf 6107619411)) (lf 3211535)) (node (node (lf 12147925139) (lf 8486511163792654336024) (lf 12147925139) (lf 12147925139)) (node (lf 828761849185206420) (lf 981902372551442490) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 745501) (lf 7010456383720266088468) (lf 745501) (lf 745501)) (lf 3522875)) (node (node (lf 18143888187405) (lf 8265105201110486532124) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 8043744296414825070664) (lf 12953575607) (lf 12953575607)) (node (lf 135805189808295) (lf 7010528447911373914144) (lf 135805189808295) (lf 135805189808295)) (lf 3539321)) (node (node (lf 29140078338083) (lf 8855473077860397006892) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035945575462789314) (lf 8855464099248444571744) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8523817079) (lf 7674755358550294872112) (lf 8523817079) (lf 8523817079)) (lf 123151745236999)))) (node (node (node (node (lf 286727) (lf 1008916274136809479) (lf 286727) (lf 286727)) (node (lf 56628540203047) (lf 8043645206227906461748) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512009) (lf 828743704423596040) (lf 13490512009) (lf 13490512009)) (node (lf 16712130745) (lf 7305793463174249873470) (lf 16712130745) (lf 16712130745))) (node (node (lf 94568470126724) (lf 8412535036313332006936) (lf 94568470126724) (lf 94568470126724)) (node (lf 4228243495) (lf 900819989488533558) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856248672326) (lf 7231790286609372577804) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3440925)) (node (node (lf 118209782161559) (lf 8043591149838238384156) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 1117018059967332410) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338081) (lf 7453223278585886048278) (lf 6510338081) (lf 6510338081)) (lf 3342663)) (node (node (lf 1564833) (lf 9150620974244193681436) (lf 1564833) (lf 1564833)) (node (lf 4765294659) (lf 1026930674659786824) (lf 4765294659) (lf 4765294659)) (node (lf 15235375275) (lf 7305658340891777351716) (lf 15235375275) (lf 15235375275)) (lf 774704900767711243))) (node (node (node (lf 872488965) (lf 119855223881739) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 8486466143189543338036) (lf 12416508041) (lf 12416508041)) (node (lf 13960298692) (lf 7231844327605877866504) (lf 13960298692) (lf 13960298692)) (lf 17248821441)) (node (node (lf 3288604689) (lf 8043645190834743672856) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 9150593966940080570422) (lf 1466419) (lf 1466419)) (node (lf 15101255881) (lf 8191048000041778364428) (lf 15101255881) (lf 15101255881)) (lf 3195179)) (node (node (lf 101715094462613) (lf 864776894657544220) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 8043744292016778559552) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 6272613645666841002010) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 10625612834976674545680) (lf 1008900880973905964) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 11953940559313576148996) (lf 9150593984532266614870) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16108085478) (lf 828755801064947750) (lf 16108085478) (lf 16108085478)) (lf 963864884028997643))) (node (node (node (lf 13221601413) (lf 7895909108658213191704) (lf 13221601413) (lf 13221601413)) (node (lf 11611234467) (lf 8855464075059188760628) (lf 11611234467) (lf 11611234467)) (node (lf 53331750412361) (lf 7231916385199915925512) (lf 53331750412361) (lf 53331750412361)) (lf 3211529)) (node (node (lf 14161240211) (lf 8412679151501408124952) (lf 14161240211) (lf 14161240211)) (node (lf 169328347742228) (lf 1026926274868150330) (lf 169328347742228) (lf 169328347742228)) (node (lf 1117015867253129368) (lf 936849886958714892) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3522869)) (node (node (lf 10404369013426366930954) (lf 8855301932278463594524) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 864795044384964764) (lf 9150593972437638709312) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7449927779) (lf 909828290133966874) (lf 7449927779) (lf 7449927779)) (lf 3342703)) (node (node (lf 87650737709102135901454371) (lf 8486466138791496826924) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 47833655337027) (lf 1008926171754922074) (lf 47833655337027) (lf 47833655337027)) (node (lf 974899) (lf 999900283755282474) (lf 974899) (lf 974899)) (lf 98964502642699))) (node (node (node (lf 9740205143287027277830) (lf 9150359763266782461976) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915728511141) (lf 7379562420672666271798) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761491) (lf 8191237149027105013768) (lf 1761491) (lf 1761491)) (lf 3326223)) (node (node (lf 10268876933) (lf 8486529178191163850776) (lf 10268876933) (lf 10268876933)) (node (lf 34638307581975) (lf 1080981565829988410) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 7010501419716539875348) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 88521223397517) (lf 8265123215508996046876) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 8855401035659521736776) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108012517094375590) (lf 7453277327278972731424) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359103)) (node (node (lf 55528894275589) (lf 1080958477025542188) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453701) (lf 9150621011627589025888) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800679) (lf 891817192172601406) (lf 8523800679) (lf 8523800679)) (lf 126450682773511)))) (node (node (node (node (lf 286739) (lf 1080973869248479239) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 8855301945472603127860) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027399305) (lf 6272568599774962565128) (lf 14027399305) (lf 14027399305)) (node (lf 2097340) (lf 8191246185913173721150) (lf 2097340) (lf 2097340))) (node (node (lf 647185) (lf 819738703521300504) (lf 647185) (lf 647185)) (node (lf 35737416622125) (lf 8486466144289054965814) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134471) (lf 8191020978444014092300) (lf 14430134471) (lf 14430134471)) (lf 3277089)) (node (node (lf 14429905047) (lf 9150395794262824747036) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 126452293746746) (lf 12416639157) (lf 12416639157)) (node (lf 15101321425) (lf 7674611229068567592982) (lf 15101321425) (lf 15101321425)) (lf 3244363)) (node (node (lf 1826971) (lf 1116978477951549468) (lf 1826971) (lf 1826971)) (node (lf 13624713411) (lf 9150666034429723279432) (lf 13624713411) (lf 13624713411)) (node (lf 15168258218) (lf 7010555471708161441828) (lf 15168258218) (lf 15168258218)) (lf 963856087935844363))) (node (node (node (lf 1409392645) (lf 1080987063388209163) (lf 1409392645) (lf 1409392645)) (node (lf 12416589961) (lf 8265123228703135580212) (lf 12416589961) (lf 12416589961)) (node (lf 13960249484) (lf 6272631650169745866760) (lf 13960249484) (lf 13960249484)) (lf 3219847)) (node (node (lf 1543675923) (lf 8855301930079440338968) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 9150611981338590085174) (lf 3557187603) (lf 3557187603)) (node (lf 14430052505) (lf 7010483400919983849484) (lf 14430052505) (lf 14430052505)) (lf 3375405)) (node (node (lf 12416393367) (lf 1008892084880883740) (lf 12416393367) (lf 12416393367)) (node (lf 9150449853405433594008) (lf 8855401031261475225664) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1859779) (lf 7453223280784909303834) (lf 1859779) (lf 1859779)) (lf 3277151)) (node (node (lf 10805813401) (lf 7379562415175108132908) (lf 10805813401) (lf 10805813401)) (node (lf 1614019) (lf 9150611998930776129622) (lf 1614019) (lf 1614019)) (node (lf 62129856716849) (lf 891813892429758502) (lf 62129856716849) (lf 62129856716849)) (lf 1116987273641295883))) (node (node (node (lf 7231862348606289805445) (lf 8486204919017992585240) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 9150620987438333214772) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078771728) (lf 882806691161735176) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3326217)) (node (node (lf 29139004465171) (lf 963853891597418520) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996995749) (lf 105561572507706) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232909905947) (lf 8781505939988143390732) (lf 52232909905947) (lf 52232909905947)) (lf 3473719)) (node (node (lf 120407060603027) (lf 8043681221830785957916) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 9150611986836148224064) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808365607) (lf 8781587012478017601562) (lf 61029808365607) (lf 61029808365607)) (lf 3424627)) (node (node (lf 15235063971) (lf 8412697176895033917484) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1026940570264436826) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1666396739890462770) (lf 7453367404769078444074) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 981884780365135883))) (node (node (node (lf 109961364447364) (lf 7084360455804573614104) (lf 109961364447364) (lf 109961364447364)) (node (lf 846773498580123812) (lf 8412580088802280210486) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698602707) (lf 8781541966586139164680) (lf 14698602707) (lf 14698602707)) (lf 3211543)) (node (node (lf 12147990677) (lf 8855473066865280729112) (lf 12147990677) (lf 12147990677)) (node (lf 11437512784544503578646) (lf 1026940568519524410) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701903) (lf 891813891221798932) (lf 69825498701903) (lf 69825498701903)) (lf 3473729)) (node (node (lf 103914386186381) (lf 9150566931048665137180) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691323553) (lf 8412697192288196706376) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121016421) (lf 882806692772347936) (lf 8121016421) (lf 8121016421)) (lf 3506559)) (node (node (lf 15369281699) (lf 8264961099116549947444) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 1117015861346893920) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798647) (lf 1071961177267748926) (lf 7986798647) (lf 7986798647)) (lf 8456192011)))) (node (node (node (node (lf 1204357) (lf 1035945568885194763) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 8412616116499787612212) (lf 15503646887) (lf 15503646887)) (node (lf 14698504387) (lf 7453160220494521352200) (lf 14698504387) (lf 14698504387)) (node (lf 1720444884563509310) (lf 8191291225207982391364) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 9961593105863934033926) (lf 1008889885857628184) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 11215908654132681342992) (lf 8265123229802647207990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577650887) (lf 7453160222693544607756) (lf 16577650887) (lf 16577650887)) (lf 3227941)) (node (node (lf 13745439023113) (lf 7379517370382741323804) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 7896107289032050409536) (lf 106115288719513) (lf 106115288719513)) (node (lf 17248821409) (lf 882806692101259286) (lf 17248821409) (lf 17248821409)) (lf 3244369)) (node (node (lf 999903581619568790) (lf 8412526040109193527340) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14161600707) (lf 8412697199984778100822) (lf 14161600707) (lf 14161600707)) (node (lf 62129856897071) (lf 999900283352629284) (lf 62129856897071) (lf 62129856897071)) (lf 1080949679992307723))) (node (node (node (lf 4630683653) (lf 1035953265466703883) (lf 4630683653) (lf 4630683653)) (node (lf 101166211170440) (lf 9150566944242804670516) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449747535) (lf 8191093033839028895752) (lf 7449747535) (lf 7449747535)) (lf 3293443)) (node (node (lf 5570224147) (lf 8265042148516679974936) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 1035927978309894198) (lf 12148170915) (lf 12148170915)) (node (lf 1843353) (lf 8781397853597086302220) (lf 1843353) (lf 1843353)) (lf 3211569)) (node (node (lf 10805780617) (lf 1116978477548388380) (lf 10805780617) (lf 10805780617)) (node (lf 1414164371814563866) (lf 8412697187890150195264) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6778560549) (lf 7010528444612839030810) (lf 6778560549) (lf 6778560549)) (lf 3490145)) (node (node (lf 15101075617) (lf 7896107278036934131756) (lf 15101075617) (lf 15101075617)) (node (lf 13490495621) (lf 1035945570495938646) (lf 13490495621) (lf 13490495621)) (node (lf 132507191877809) (lf 1071957877524906022) (lf 132507191877809) (lf 132507191877809)) (lf 864790088797028363))) (node (node (node (lf 581639) (lf 6715389545532692463640) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 900819985864540214) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16175079633) (lf 1071957875511640072) (lf 16175079633) (lf 16175079633)) (lf 3260685)) (node (node (lf 86321931657363) (lf 8855419023669752184856) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 1035937872303685690) (lf 103916265447573) (lf 103916265447573)) (node (lf 122060489244874) (lf 8781587004781436207116) (lf 122060489244874) (lf 122060489244874)) (lf 3391803)) (node (node (lf 18143888236565) (lf 8855337961075482624028) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 1035933475868033088) (lf 34638576148527) (lf 34638576148527)) (node (lf 127008828350631) (lf 828753601639006240) (lf 127008828350631) (lf 127008828350631)) (lf 3408249)) (node (node (lf 12013887651) (lf 9150593961442522431532) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 9150666044325327929434) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859795) (lf 7453340386469849055280) (lf 1859795) (lf 1859795)) (lf 1035927976698888203))) (node (node (node (lf 614411) (lf 8486313005409049673752) (lf 614411) (lf 614411)) (node (lf 846773498580074636) (lf 864791192469504054) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 5682263784414951669772) (lf 14698569875) (lf 14698569875)) (lf 3408153)) (node (node (lf 47832447000599) (lf 1080947481909264408) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 119855223881786) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364418639) (lf 7453340371076686266388) (lf 69825364418639) (lf 69825364418639)) (lf 3195205)) (node (node (lf 103914386137229) (lf 8855446047466539712540) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197630113) (lf 8412724213885960978504) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121016393) (lf 7453340377673756033056) (lf 8121016393) (lf 8121016393)) (lf 83566776221707)) (node (node (lf 15369347237) (lf 900818886352912436) (lf 15369347237) (lf 15369347237)) (node (lf 4899512329) (lf 9150666049822886068324) (lf 4899512329) (lf 4899512329)) (node (lf 16712130743) (lf 1071964475802632260) (lf 16712130743) (lf 16712130743)) (lf 1026926274868150279))))) (node (node (node (node (node (lf 155653) (lf 105561572507659) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1080962874132086836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 1117019159881777254) (lf 110514274869385) (lf 110514274869385)) (node (lf 2039929) (lf 999913478834339920) (lf 2039929) (lf 2039929))) (node (node (lf 10537246853) (lf 7379517368183718068248) (lf 10537246853) (lf 10537246853)) (node (lf 3154468903) (lf 8486403093894271664182) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 6493920523659648335884) (lf 1761367) (lf 1761367)) (lf 3277083)) (node (node (lf 10268893331) (lf 7084360458003596869660) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 123153758814266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269373654) (lf 7674566193072293806102) (lf 123160269373654) (lf 123160269373654)) (lf 3227975)) (node (node (lf 846764701413179532) (lf 9150611967044938924060) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933327044768) (lf 8486529204579442917448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1621357445350457416) (lf 8781587015776552484896) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 1080947480969019403))) (node (node (node (lf 1597603) (lf 1035947767908483083) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 8043744285419708792884) (lf 11208532105) (lf 11208532105)) (node (lf 14027415693) (lf 7674539163777948139528) (lf 14027415693) (lf 14027415693)) (node (lf 17249018049) (lf 8781650087062056714310) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731785) (lf 83571339903000) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 8412724203990356328502) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761481) (lf 828747003226963980) (lf 1761481) (lf 1761481)) (lf 3309863)) (node (node (lf 1261025489527685128) (lf 8855256896282189807644) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953526453) (lf 8855337980866691924032) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 8191210135125922136086) (lf 15504023779) (lf 15504023779)) (lf 3424599)) (node (node (lf 35736342700049) (lf 8855256905078282829868) (lf 35736342700049) (lf 35736342700049)) (node (lf 1613893) (lf 8412724221582542372950) (lf 1613893) (lf 1613893)) (node (lf 13503521126143398363182) (lf 7674755351953225105444) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 819749693805658123))) (node (node (node (lf 13221568645) (lf 136347898544139) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 9150593965840568942644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 7453250292487068925960) (lf 7449731143) (lf 7449731143)) (lf 3547567)) (node (node (lf 12013723795) (lf 900803496814116888) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 963875879145439290) (lf 1482805) (lf 1482805)) (node (lf 15101141145) (lf 828759097855049740) (lf 15101141145) (lf 15101141145)) (lf 3424565)) (node (node (lf 50031738724379) (lf 8265006121918684200988) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 8412724209487914467392) (lf 12685058221) (lf 12685058221)) (node (lf 125909249589412) (lf 7674638252865355120666) (lf 125909249589412) (lf 125909249589412)) (lf 3309929)) (node (node (lf 2617548835) (lf 900814491930394668) (lf 2617548835) (lf 2617548835)) (node (lf 15369543813) (lf 8486511200076538052698) (lf 15369543813) (lf 15369543813)) (node (lf 1153054011731607728) (lf 7674638261661448142890) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1035926877187244043))) (node (node (node (lf 79791760533807327459983364) (lf 8412490000317058220056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 1035927976698921014) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839151171) (lf 8191210127429340741640) (lf 5839151171) (lf 5839151171)) (lf 3244303)) (node (node (lf 86321931657349) (lf 8855446045267516456984) (lf 86321931657349) (lf 86321931657349)) (node (lf 846776247694688404) (lf 1008923970718318650) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 794653) (lf 828750302298767380) (lf 794653) (lf 794653)) (lf 3211583)) (node (node (lf 2214830101) (lf 8486466129995403804700) (lf 2214830101) (lf 2214830101)) (node (lf 12886466742) (lf 8265105225299742343240) (lf 12886466742) (lf 12886466742)) (node (lf 1108016365720846534) (lf 7453250305681208459296) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3187075)) (node (node (lf 55528894275619) (lf 9150620983040286703660) (lf 55528894275619) (lf 55528894275619)) (node (lf 126458200129735) (lf 9150612004428334268512) (lf 126458200129735) (lf 126458200129735)) (node (lf 8121147495) (lf 8191264192615101841456) (lf 8121147495) (lf 8121147495)) (lf 123151745237003)))) (node (node (node (node (lf 155659) (lf 1026930672914726923) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 8265006135112823734324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027399365) (lf 7305577260705321746440) (lf 14027399365) (lf 14027399365)) (node (lf 17249018041) (lf 7674728344649111994430) (lf 17249018041) (lf 17249018041))) (node (node (lf 139275) (lf 8486322012608304431128) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 8043744286519220420662) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672278) (lf 7305577262904345001996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178785)) (node (node (lf 12282159251) (lf 8264952078723155656732) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 125352782102586) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 828753600967917590) (lf 53332689952801) (lf 53332689952801)) (lf 3457353)) (node (node (lf 1826977) (lf 1035913684658733084) (lf 1826977) (lf 1826977)) (node (lf 5033730115) (lf 8855473093253559795784) (lf 5033730115) (lf 5033730115)) (node (lf 15973761226) (lf 6494019616045590200356) (lf 15973761226) (lf 15973761226)) (lf 810733698323546123))) (node (node (node (lf 1409359877) (lf 1026943867054456839) (lf 1409359877) (lf 1409359877)) (node (lf 12416589989) (lf 8855401024664405458996) (lf 12416589989) (lf 12416589989)) (node (lf 114362766885004) (lf 7305631303900850290696) (lf 114362766885004) (lf 114362766885004)) (lf 1157561459784024256)) (node (node (lf 5436088337) (lf 8265006119719660945432) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 1008906380545622070) (lf 3691421747) (lf 3691421747)) (node (lf 16711950551) (lf 8781343810401557757964) (lf 16711950551) (lf 16711950551)) (lf 3244331)) (node (node (lf 10268893333) (lf 900805692213379100) (lf 10268893333) (lf 10268893333)) (node (lf 12953526425) (lf 8265105220901695832128) (lf 12953526425) (lf 12953526425)) (node (lf 1892579) (lf 828750302701420570) (lf 1892579) (lf 1892579)) (lf 3293533)) (node (node (lf 10625756950164750401552) (lf 1026915279751823404) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1459221259681832964) (lf 1008923972731666518) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1974385) (lf 828759099599880230) (lf 1974385) (lf 1974385)) (lf 981879282806915083))) (node (node (node (lf 11074183301) (lf 8043483061248158040088) (lf 11074183301) (lf 11074183301)) (node (lf 11544125602) (lf 9150611980239078457396) (lf 11544125602) (lf 11544125602)) (node (lf 62128917192777) (lf 7453277314084833198088) (lf 62128917192777) (lf 62128917192777)) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 8486466127796380549144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 1035933474257109050) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794139) (lf 7453340366678639755276) (lf 1794139) (lf 1794139)) (lf 3359031)) (node (node (lf 10404369013426299748362) (lf 9150449837458353291292) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1564735) (lf 1008911878103760960) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 936849887898239002) (lf 7449927751) (lf 7449927751)) (lf 3482023)) (node (node (lf 11208532131) (lf 8855401020266358947884) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 8486529214475047567450) (lf 47834058006599) (lf 47834058006599)) (node (lf 811091) (lf 7305766430581369323562) (lf 811091) (lf 811091)) (lf 100059450884107))) (node (node (node (lf 10268778629) (lf 774702707247513624) (lf 10268778629) (lf 10268778629)) (node (lf 97318390243469) (lf 7896071254737473241142) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 7453376393276635529224) (lf 1794259) (lf 1794259)) (lf 3195157)) (node (node (lf 12147957909) (lf 8855464059666025971736) (lf 12147957909) (lf 12147957909)) (node (lf 65425170161687) (lf 1117010363385823290) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332690034767) (lf 828753600833699860) (lf 53332690034767) (lf 53332690034767)) (lf 3375425)) (node (node (lf 103914654638235) (lf 8412697168098940895260) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028256) (lf 9150548940839411433544) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720617126) (lf 7674638256163890004000) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3383707)) (node (node (lf 10773348923200854310916) (lf 1116987274044571692) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4899528773) (lf 1035951068054077536) (lf 4899528773) (lf 4899528773)) (node (lf 8523800663) (lf 909831590682116158) (lf 8523800663) (lf 8523800663)) (lf 126450682773515)))) (node (node (node (node (lf 548883) (lf 1080973869248479243) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 7896107282434980642868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936859236700815496) (lf 6493929528659879837704) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438225983) (lf 8191264200311683235902) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 385035) (lf 864774695634288664) (lf 385035) (lf 385035)) (node (lf 62126769446959) (lf 8855401025763917086774) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134423) (lf 8781316788803793485836) (lf 14430134423) (lf 14430134423)) (lf 3326241)) (node (node (lf 963870386017198226) (lf 810733703289798684) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107974297) (lf 1117024657037197370) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248821471) (lf 7453277321781414592534) (lf 17248821471) (lf 17248821471)) (lf 3260747)) (node (node (lf 1564823) (lf 7379508371979579588652) (lf 1564823) (lf 1564823)) (node (lf 14161584323) (lf 1080973870188331080) (lf 14161584323) (lf 14161584323)) (node (lf 130857051963562) (lf 7674638258362913259556) (lf 130857051963562) (lf 130857051963562)) (lf 981870486713761803))) (node (node (node (lf 2483134469) (lf 1117015860944044039) (lf 2483134469) (lf 2483134469)) (node (lf 828759099600830600) (lf 8412697181293080428596) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465227) (lf 6493992579054663139336) (lf 5436465227) (lf 5436465227)) (lf 3227907)) (node (node (lf 1812111379) (lf 9150449835259330035736) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1026920779055136822) (lf 3959873587) (lf 3959873587)) (node (lf 16711868569) (lf 8781370831999322030092) (lf 16711868569) (lf 16711868569)) (lf 3391789)) (node (node (lf 88520954912905) (lf 1026906483658801180) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 9150548936441364922432) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859747) (lf 828753601236353050) (lf 1859747) (lf 1859747)) (lf 3318163)) (node (node (lf 12953329821) (lf 8043645201829859950636) (lf 12953329821) (lf 12953329821)) (node (lf 15369543875) (lf 1026938371241181270) (lf 15369543875) (lf 15369543875)) (node (lf 7583965233) (lf 909828290939273254) (lf 7583965233) (lf 7583965233)) (lf 94566456066059))) (node (node (node (lf 73735) (lf 8855139800492854706200) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1035926878798266420) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298454544) (lf 891813890416492552) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3178765)) (node (node (lf 29139004497941) (lf 8265123213309972791320) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995733) (lf 963880277192015930) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909840411) (lf 7453376395475658784780) (lf 52232909840411) (lf 52232909840411)) (lf 3506487)) (node (node (lf 14698111123) (lf 8265042150715703230492) (lf 14698111123) (lf 14698111123)) (node (lf 35738356211759) (lf 1026926276613275712) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029808136231) (lf 8781650062872800903194) (lf 61029808136231) (lf 61029808136231)) (lf 3539315)) (node (node (lf 11476983971) (lf 8855419034664868462636) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 8855473103149164445786) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023651) (lf 8191264189316566958122) (lf 2023651) (lf 2023651)) (lf 1008906378532012039))) (node (node (node (lf 106507) (lf 7379508360984463310872) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 8486367065097252634678) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 7674755336560062316552) (lf 14430134467) (lf 14430134467)) (lf 3227927)) (node (node (lf 12147925125) (lf 9150620972045170425880) (lf 12147925125) (lf 12147925125)) (node (lf 11437512780695877238806) (lf 1035947767908483130) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909938767) (lf 936849887495585812) (lf 52232909938767) (lf 52232909938767)) (lf 3522881)) (node (node (lf 88521223348365) (lf 981870489130188828) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 8855419050058031251528) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040457) (lf 891813892027105312) (lf 6913040457) (lf 6913040457)) (lf 3539327)) (node (node (lf 125905692565667) (lf 8412535051706494795828) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528713) (lf 8855473108646722584676) (lf 4899528713) (lf 4899528713)) (node (lf 7986667575) (lf 891820490707484740) (lf 7986667575) (lf 7986667575)) (lf 963875879145439243)))) (node (node (node (node (lf 1335429) (lf 1080981565829988363) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 8486403092794760036404) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663171) (lf 7674521149379438624776) (lf 1663171) (lf 1663171)) (node (lf 1720444884026638398) (lf 7674755370644922777670) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1140957193) (lf 1026904284635545624) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 8412697182392592056374) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430036119) (lf 8781325796003048243212) (lf 14430036119) (lf 14430036119)) (lf 3162407)) (node (node (lf 18143619768329) (lf 8043600157037493141532) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184567) (lf 8043681241621995257920) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345375905) (lf 891813891356016662) (lf 141302345375905) (lf 141302345375905)) (lf 3260753)) (node (node (lf 1318945) (lf 7379517379178834346028) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8486484176279750525014) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574799) (lf 7453340379872779288612) (lf 69826572574799) (lf 69826572574799)) (lf 1116978477548142599))) (node (node (node (lf 4630814725) (lf 1117018059967332363) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275464) (lf 981883683269722164) (lf 101166882275464) (lf 101166882275464)) (node (lf 5302214727) (lf 828753600028393480) (lf 5302214727) (lf 5302214727)) (lf 3318163)) (node (node (lf 10134659219) (lf 8412616101106624823320) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 9150666024534118629430) (lf 12148170899) (lf 12148170899)) (node (lf 2040009) (lf 828755799320117260) (lf 2040009) (lf 2040009)) (lf 3244337)) (node (node (lf 12416458905) (lf 85770363158556) (lf 12416458905) (lf 12416458905)) (node (lf 1414162721943142426) (lf 8486484164185122619456) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603336999258325028) (lf 7453250302382673575962) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3514795)) (node (node (lf 106113677893785) (lf 8043681230626878980140) (lf 106113677893785) (lf 106113677893785)) (node (lf 15369576645) (lf 9150666042126304673878) (lf 15369576645) (lf 15369576645)) (node (lf 141303419117745) (lf 7305766428382346068006) (lf 141303419117745) (lf 141303419117745)) (lf 963869282075574283))) (node (node (node (lf 1122313) (lf 7084324427007554584600) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 963870381587251254) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353737) (lf 7231979435594699227144) (lf 132506252353737) (lf 132506252353737)) (lf 3293453)) (node (node (lf 10268876947) (lf 9150566928849641881624) (lf 10268876947) (lf 10268876947)) (node (lf 103915996881045) (lf 1080973869248479290) (lf 103915996881045) (lf 103915996881045)) (node (lf 122060489244826) (lf 828744804740546580) (lf 122060489244826) (lf 122060489244826)) (lf 3440955)) (node (node (lf 18143888236557) (lf 9150485866255372320796) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 9150666030031676768320) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726941383) (lf 7305658338692754096160) (lf 135805726941383) (lf 135805726941383)) (lf 3424633)) (node (node (lf 15235113123) (lf 8486529189186280128556) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 1080983765792981082) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859763) (lf 7674701315354766327856) (lf 1859763) (lf 1859763)) (lf 100064014286859))) (node (node (node (lf 80999653353768227677749252) (lf 8855247886883911794712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 7896107283534492270646) (lf 3288719403) (lf 3288719403)) (node (lf 1728709) (lf 5903624713299868942348) (lf 1728709) (lf 1728709)) (lf 3490073)) (node (node (lf 10256632912558071889926) (lf 1116976278928293912) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 1026943867054456890) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756520526) (lf 8191210134026410508308) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3227973)) (node (node (lf 720662262378037388) (lf 9150593952646429409308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7121298999747529801888) (lf 8486511190180933402696) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121098341) (lf 8191210140623480274976) (lf 8121098341) (lf 8121098341)) (lf 864774695634010123)) (node (node (lf 12148056197) (lf 981883680853540916) (lf 12148056197) (lf 12148056197)) (node (lf 5436416009) (lf 1080989263351119972) (lf 5436416009) (lf 5436416009)) (node (lf 16577781975) (lf 936857586492899398) (lf 16577781975) (lf 16577781975)) (lf 1026926274868150283))))) (node (node (node (node (node (lf 286725) (lf 963880277192015879) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 98964502691892) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1117024657439916144) (lf 14027399367) (lf 14027399367)) (node (lf 25233924214) (lf 1071971072872398928) (lf 25233924214) (lf 25233924214))) (node (node (lf 11610988677) (lf 8043600154838469885976) (lf 11610988677) (lf 11610988677)) (node (lf 4228243499) (lf 8855337975369133785142) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470487) (lf 828743704692031500) (lf 52232641470487) (lf 52232641470487)) (lf 3293467)) (node (node (lf 100615582834835) (lf 7379508363183486566428) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 1035953265466703930) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 6493992586751244533782) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 1319067) (lf 1026906485403975708) (lf 1319067) (lf 1319067)) (node (lf 9445602263833815416992) (lf 8855464086054305038408) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040878283) (lf 828753601907441700) (lf 16040878283) (lf 16040878283)) (lf 1116976278524854279))) (node (node (node (lf 106663500726404) (lf 1080983764853276683) (lf 106663500726404) (lf 106663500726404)) (node (lf 12416589991) (lf 8265105214304626065460) (lf 12416589991) (lf 12416589991)) (node (lf 13624713357) (lf 6493974564656153624584) (lf 13624713357) (lf 13624713357)) (node (lf 17248952545) (lf 8191291228506517274698) (lf 17248952545) (lf 17248952545))) (node (node (lf 3288473609) (lf 7379562404179991855128) (lf 3288473609) (lf 3288473609)) (node (lf 16174817457) (lf 8486511180285328752694) (lf 16174817457) (lf 16174817457)) (node (lf 2040023) (lf 7010456379322219577356) (lf 2040023) (lf 2040023)) (lf 3326247)) (node (node (lf 1261025489527668744) (lf 9150404801462079504412) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115288703129) (lf 9150485886046581620800) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876195) (lf 8191246163922941165590) (lf 1876195) (lf 1876195)) (lf 3490135)) (node (node (lf 53330676293657) (lf 900814488306401324) (lf 53330676293657) (lf 53330676293657)) (node (lf 1459205866317692932) (lf 8486511197877514797142) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 110621361578709332299202606) (lf 8191264186018032074788) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 94561892663307))) (node (node (node (lf 10000375941) (lf 6641530511643681980440) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 1008905281033994292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 7674611221371986198536) (lf 7449862223) (lf 7449862223)) (lf 3383707)) (node (node (lf 14161207443) (lf 8043744270026546003992) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856932) (lf 981890277923356730) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711950489) (lf 7674638245168773726220) (lf 16711950489) (lf 16711950489)) (lf 3473717)) (node (node (lf 10404224881745549475850) (lf 8412580074508629049372) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685058205) (lf 8486511185782886891584) (lf 12685058205) (lf 12685058205)) (node (lf 15369535652) (lf 8191147086930162090010) (lf 15369535652) (lf 15369535652)) (lf 3285391)) (node (node (lf 2885984291) (lf 8043744281021662281772) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 8855446081551400173658) (lf 15369543813) (lf 15369543813)) (node (lf 140753663295664) (lf 909828291207708714) (lf 140753663295664) (lf 140753663295664)) (lf 1080962874132037643))) (node (node (node (lf 9740205138888510980100) (lf 8486276976612030644248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1080963973643714614) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 7305793433487435923464) (lf 5839151123) (lf 5839151123)) (lf 3260687)) (node (node (lf 99516339658901) (lf 9150593950447406153752) (lf 99516339658901) (lf 99516339658901)) (node (lf 846777897163456660) (lf 1026938369496236090) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 191321466421276) (lf 7010483405318030360596) (lf 191321466421276) (lf 191321466421276)) (lf 3277119)) (node (node (lf 10477894764999764770828) (lf 8855401011470265925660) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 8412679177889687191624) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 8191120068630932701216) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3219847)) (node (node (lf 29140078338053) (lf 1035922480751755308) (lf 29140078338053) (lf 29140078338053)) (node (lf 126458200121538) (lf 1026943868799320160) (lf 126458200121538) (lf 126458200121538)) (node (lf 8121147479) (lf 8191291214212866113584) (lf 8121147479) (lf 8121147479)) (lf 125351036928007)))) (node (node (node (node (lf 286731) (lf 1035937872303685639) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 8412580087702768582708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 7674512142180183867400) (lf 114912455598217) (lf 114912455598217)) (node (lf 140754200477880) (lf 8191237178713918963774) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 139271) (lf 8855256894083166552088) (lf 139271) (lf 139271)) (node (lf 7449600047) (lf 8265105215404137693238) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419007622332438) (lf 7453151215494289850380) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211553)) (node (node (lf 14429642899) (lf 8486313007608072929308) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 1080990361923141690) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510223393) (lf 7305658333195195957270) (lf 6510223393) (lf 6510223393)) (lf 3162443)) (node (node (lf 1269911) (lf 9150666010240467468316) (lf 1269911) (lf 1269911)) (node (lf 5033746499) (lf 9150620998433449492552) (lf 5033746499) (lf 5033746499)) (node (lf 15973761194) (lf 7010528450110397169700) (lf 15973761194) (lf 15973761194)) (lf 85765799510027))) (node (node (node (lf 2483101701) (lf 1026943867054456843) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 9150548929844295155764) (lf 11879620745) (lf 11879620745)) (node (lf 13960298636) (lf 7674566185375712411656) (lf 13960298636) (lf 13960298636)) (lf 3187075)) (node (node (lf 5436219409) (lf 8412580072309605793816) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 8486529194683838267446) (lf 3959857203) (lf 3959857203)) (node (lf 15101255833) (lf 6493974566855176880140) (lf 15101255833) (lf 15101255833)) (lf 3260715)) (node (node (lf 10805780631) (lf 963856087936090140) (lf 10805780631) (lf 10805780631)) (node (lf 16711688377) (lf 8412679173491640680512) (lf 16711688377) (lf 16711688377)) (node (lf 15504007363) (lf 7010483408616565243930) (lf 15504007363) (lf 15504007363)) (lf 3211615)) (node (node (lf 10625756967207516209176) (lf 1035922479140782124) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 13490495683) (lf 8486529212276024311894) (lf 13490495683) (lf 13490495683)) (node (lf 7584211025) (lf 855785095410728998) (lf 7584211025) (lf 7584211025)) (lf 1008900880973791243))) (node (node (node (lf 13221666949) (lf 8264843990133075312664) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1026919679543509044) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 7674638242969750470664) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3260681)) (node (node (lf 1220629) (lf 8855401009271242670104) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 1080969471201902650) (lf 101716973740197) (lf 101716973740197)) (node (lf 6376087635) (lf 7674701295563557027852) (lf 6376087635) (lf 6376087635)) (lf 3408183)) (node (node (lf 10537361555) (lf 864776898818342940) (lf 10537361555) (lf 10537361555)) (node (lf 35738356244535) (lf 8486529200181396406336) (lf 35738356244535) (lf 35738356244535)) (node (lf 7449927719) (lf 7453340374375221149722) (lf 7449927719) (lf 7449927719)) (lf 3359091)) (node (node (lf 11476967587) (lf 9150548925446248644652) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 8855464095949909688410) (lf 56630687899719) (lf 56630687899719)) (node (lf 811059) (lf 7674701312056231444522) (lf 811059) (lf 811059)) (lf 864791188308672523))) (node (node (node (lf 13490004101) (lf 6715425574329711493144) (lf 13490004101) (lf 13490004101)) (node (lf 103915728511117) (lf 8043645207327418089526) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728707) (lf 7674737322161552801800) (lf 1728707) (lf 1728707)) (lf 3227925)) (node (node (lf 99516339626117) (lf 9150611964845915668504) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437260579116744491030) (lf 117656200593466) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825498701915) (lf 855785094202769428) (lf 69825498701915) (lf 69825498701915)) (lf 3408193)) (node (node (lf 86322065875085) (lf 8486484144393913319452) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 963880279876485192) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870067985174806694) (lf 8781442900588476366880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408255)) (node (node (lf 11611185315) (lf 7379517383576880857140) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 9150666047623862812768) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800631) (lf 936853188446388286) (lf 8523800631) (lf 8523800631)) (lf 131948912001035)))) (node (node (node (node (lf 548899) (lf 109959619084299) (lf 548899) (lf 548899)) (node (lf 12282290339) (lf 8043681235024925491252) (lf 12282290339) (lf 12282290339)) (node (lf 12175256455500754599946) (lf 828744803935240200) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1720444884563640414) (lf 8191291221909447508030) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 647179) (lf 900803493190123544) (lf 647179) (lf 647179)) (node (lf 35737416605713) (lf 9150548930943806783542) (lf 35737416605713) (lf 35737416605713)) (node (lf 14967038151) (lf 6272568601973985820684) (lf 14967038151) (lf 14967038151)) (lf 3522851)) (node (node (lf 1253401) (lf 819740897981153308) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 131949851967546) (lf 136901614297269) (lf 136901614297269)) (node (lf 17248821457) (lf 7674638250666331865110) (lf 17248821457) (lf 17248821457)) (lf 3178833)) (node (node (lf 1826967) (lf 8043591158634331406380) (lf 1826967) (lf 1826967)) (node (lf 15235326147) (lf 1117002667207360584) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 855785095276511268) (lf 1957999) (lf 1957999)) (lf 1008892084880637963))) (node (node (node (lf 4630618117) (lf 1117015860944044043) (lf 4630618117) (lf 4630618117)) (node (lf 101166882275492) (lf 8486484157588052852788) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465223) (lf 7453223270889304653832) (lf 5436465223) (lf 5436465223)) (lf 3252619)) (node (node (lf 5570207763) (lf 864774699795087384) (lf 5570207763) (lf 5570207763)) (node (lf 3959840803) (lf 8855473083357955145782) (lf 3959840803) (lf 3959840803)) (node (lf 1843401) (lf 828753600296828940) (lf 1843401) (lf 1843401)) (lf 3457325)) (node (node (lf 10805780629) (lf 1035913683047759900) (lf 10805780629) (lf 10805780629)) (node (lf 1414164371814629418) (lf 963875881829974080) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 6494019610548032061466) (lf 1876069) (lf 1876069)) (lf 3375457)) (node (node (lf 15100813469) (lf 8412580083304722071596) (lf 15100813469) (lf 15100813469)) (node (lf 1646789) (lf 8855473100950141190230) (lf 1646789) (lf 1646789)) (node (lf 141303419363537) (lf 936849888703545382) (lf 141303419363537) (lf 141303419363537)) (lf 819754091852234763))) (node (node (node (lf 188423) (lf 9150287705672744402968) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 9150666023434607001652) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 936849886690279432) (lf 15101206729) (lf 15101206729)) (lf 3195149)) (node (node (lf 29138736029701) (lf 8412697165899917639704) (lf 29138736029701) (lf 29138736029701)) (node (lf 99517816152213) (lf 1008916274136809530) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287405265141786) (lf 8781541968785162420236) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522871)) (node (node (lf 119857237680274) (lf 8412616103305648078876) (lf 119857237680274) (lf 119857237680274)) (node (lf 69823350956087) (lf 8855473088855513284672) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143526599) (lf 828752502127362080) (lf 131407143526599) (lf 131407143526599)) (lf 3252619)) (node (node (lf 12013854883) (lf 9150566939844758159404) (lf 12013854883) (lf 12013854883)) (node (lf 118210990497987) (lf 9150621008329054142554) (lf 118210990497987) (lf 118210990497987)) (node (lf 2023635) (lf 8191291210914331230250) (lf 2023635) (lf 2023635)) (lf 1008906378532012043))) (node (node (node (lf 221195) (lf 8264952076524132401176) (lf 221195) (lf 221195)) (node (lf 846773498580123788) (lf 8855301946572114755638) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134419) (lf 8191291192222633558024) (lf 14430134419) (lf 14430134419)) (lf 3277079)) (node (node (lf 6641530511650192507012) (lf 1035911485635477528) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512784544503480342) (lf 1080983764853276730) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364451415) (lf 999900282278887444) (lf 69825364451415) (lf 69825364451415)) (lf 3547567)) (node (node (lf 103914654638229) (lf 8412724189696705167388) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557105825) (lf 9150566955237920948296) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121098343) (lf 936849888300892192) (lf 8121098343) (lf 8121098343)) (lf 702645106632753163)) (node (node (lf 12148121765) (lf 8486322028001467220020) (lf 12148121765) (lf 12148121765)) (node (lf 5436416069) (lf 9150621013826612281444) (lf 5436416069) (lf 5436416069)) (node (lf 16712130791) (lf 936856486981271620) (lf 16712130791) (lf 16712130791)) (lf 981890277923356683)))) (node (node (node (node (lf 1597573) (lf 1117010363385823243) (lf 1597573) (lf 1597573)) (node (lf 126456052375714) (lf 8855337974269622157364) (lf 126456052375714) (lf 126456052375714)) (node (lf 1794251) (lf 6493947543058389352456) (lf 1794251) (lf 1794251)) (node (lf 14093884494345342271550) (lf 8191264204709729747014) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2214731789) (lf 1035911484024504344) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678096) (lf 8855419040162426601526) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16577650839) (lf 6125012663782550487052) (lf 16577650839) (lf 16577650839)) (lf 3211559)) (node (node (lf 18143619751945) (lf 8264961085922410414108) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639129) (lf 8265042170506912530496) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214564843680) (lf 936849887629803542) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342673)) (node (node (lf 35736342732825) (lf 8043600165833586163756) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 8855419057754612645974) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574767) (lf 7674701308757696561188) (lf 69826572574767) (lf 69826572574767)) (lf 1116978477548142603))) (node (node (node (lf 9463472261) (lf 1117019159478976523) (lf 9463472261) (lf 9463472261)) (node (lf 101166882259080) (lf 8412724202890844700724) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989323) (lf 7305658325498614562824) (lf 6375989323) (lf 6375989323)) (lf 3350935)) (node (node (lf 10403094675) (lf 8486403077401597247512) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1080963974583681078) (lf 12282388643) (lf 12282388643)) (node (lf 1646745) (lf 7010528436916257636364) (lf 1646745) (lf 1646745)) (lf 3309873)) (node (node (lf 12416393353) (lf 7379562406379015110684) (lf 12416393353) (lf 12416393353)) (node (lf 12953559221) (lf 8855419045659984740416) (lf 12953559221) (lf 12953559221)) (node (lf 15369781444) (lf 7674611231267590848538) (lf 15369781444) (lf 15369781444)) (lf 3539297)) (node (node (lf 123705863938201) (lf 8265042159511796252716) (lf 123705863938201) (lf 123705863938201)) (node (lf 13490495621) (lf 1080981566769725526) (lf 13490495621) (lf 13490495621)) (node (lf 140753663541456) (lf 8191246172719034187814) (lf 140753663541456) (lf 140753663541456)) (lf 1008905279020367879))) (node (node (node (lf 40133852209157) (lf 7379472332187444281368) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292645) (lf 981884780365168694) (lf 97318390292645) (lf 97318390292645)) (node (lf 131956429430984) (lf 7305766411889671651336) (lf 131956429430984) (lf 131956429430984)) (lf 3326221)) (node (node (lf 99516339626131) (lf 981868290106933272) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163571364) (lf 1117002666804314170) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 120410617757850) (lf 7674521155976508391444) (lf 120410617757850) (lf 120410617757850)) (lf 3473723)) (node (node (lf 2214830107) (lf 900805695837372444) (lf 2214830107) (lf 2214830107)) (node (lf 11732417495893935570990) (lf 1080969472141819968) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 135805726941351) (lf 8781397864592202580000) (lf 135805726941351) (lf 135805726941351)) (lf 3449251)) (node (node (lf 8338730055520019054755) (lf 9150611975841031946284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117661167575234) (lf 1117012562812010586) (lf 117661167575234) (lf 117661167575234)) (node (lf 1728691) (lf 7453367408067613327408) (lf 1728691) (lf 1728691)) (lf 105557411708939))) (node (node (node (lf 9887580933094851559428) (lf 9150395792063801491480) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719399) (lf 8043681236124437119030) (lf 3288719399) (lf 3288719399)) (node (lf 1728661) (lf 6051198665889813790732) (lf 1728661) (lf 1728661)) (lf 3162395)) (node (node (lf 10256777027746147745798) (lf 9150359765465805717532) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802102669463) (lf 1035951066443415610) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195735) (lf 8191246162823429537812) (lf 123710025195735) (lf 123710025195735)) (lf 3342661)) (node (node (lf 846764701413228692) (lf 1008892086894460956) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933595545776) (lf 8855446071655795523656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584129097) (lf 7305793446681575456800) (lf 7584129097) (lf 7584129097)) (lf 900803493189844999)) (node (node (lf 15369412773) (lf 1008905279020417076) (lf 15369412773) (lf 15369412773)) (node (lf 12101424440460528091144) (lf 1117018060370149476) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577781943) (lf 999907981276201030) (lf 16577781943) (lf 16577781943)) (lf 1035933474257109003))))))
set_option maxRecDepth 524288 in
private def p29224 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18d63ab86348d371d5c34d466f8eae19ba387c7651e3d1bde3b2870e83971bdc0e546f58dee1bd2371c6f70dc51b2e37b86ca8e771cf439d472b8e7a1caa393c73d0e4d1c363a6870c8e6b1d343a146398eda18e2375c6eb0e951c7e375871e8dff1bac37f47338e6a1d22396c7350e891bee3a387328d271d1c34946318ece18c234cc7670df51a5e3b386988ba71d542e946398e9e174a273c72d09cd072e34b81ca803318e400c46358c6a0062318c63100313d6605c80fd80ae03f272ec04d1cb93d5e1cc83de9c9f011472746a98d52091a7aac077016a056c0a34f538a66009a7a8c62d0c2519b632587670cda036235bc74d0d6d3d3e31385c69e9b0d041394f4b8c5639527a4c28101560da414d46e980f20cd437481469e0b01641758f049e8f14640e146e789ee13d437383609df3101c22f46e984921a1677c8684870b1cd4374437d870a18441be4f4588b210aa33fc7650cfd3d0e03a80a104ae00d403e46a58ae20a7231dc0190c761a92083c10701991aae3558248881f011420746678b6a3a72107c059041d12be09a84828137199c04d44ab895e12ac0394f41892e0f9279fc391093a0f7a79ec4a907bd3cee02c82eb1d793c8e48b83571255198604d8f230cc13ce638086489e6f0c7c183466381361c443314efb9df606c275ecebd01351c463b387109d87015404d86610eca192403380071d411c1604d8ec301fd199604d86610cca1d943ab86490e0a019400483d09e6b0fe42274f3388b6171a796c0771e593cc61b4893e9e5f121476e4eab85d63aaa796c0b905d63b72795c02b010119ae335809a9e53026c33087650c92019a793c04b01153c9602a811d01fd3c8e3b2871708a13c86326871a8c6f015431b4f1f8cc2026a78ec3f3089d3a86750820e8dcf1b9c04d47518ed21d442e94f1380aa3c4a78dc64d0d793c6620183de9e2f0e441ef406b80aa01aa78ac5070a093c4e01780629e23015474d4f0f80aa00c41fd80649e1b0da414f4eab80aa3b2c39a86a5041a004c0038eaa9d97015432886791d953af675e82128dcf199c3a386e69e1719d43414eaf8032026c75786308d631cd435846fd8eae1bf2784c1cf04ed1a7634e809a9d63198c04d4e4d866a026c758814688ab026c22a8e4d0cc13c1e73983709e0b02e407e4245866a0912781c07904893c060c381849dff0d4c1b54efd8ede1b6e3b486da9df719d43484ef98e8e1aba77bc71f0dd6197a32ec6b10e6a197276ac26d1da939ce3ae86f08c771cd431d47298ed21ca236cce730db11d763af875c8cd319a404d4ef58e4e1cf43b94ef382320b2272bc2af05911aa63548e5705353bc61b58e799cf21b62743ce87058d171622d85c49ddf17b4278861a9ddb0abc1634eeb830e0e02774c2b506ba0ce2773c19506153b6e1578eda9dcb091c355c09b1d5e1aaa771c7650d511a863ab86a09dc31a44326c7570c993b7e0ad81aa9dbb015c04d8ec302053b6e1638e6f06713b663b686d89daf01d412b80809d8f1aac763829c826b010409a46578ece195a74ece9d05393b56024808a9d9b01e402c81c91d9a091c34f8ec18ece1aaa75ecec10d411c2e02c8ecc8d3b19843b286548c7f00fc045463d8e16026c31f866a8c5f1a74352862f0c7a19243848ebc9da7199404d463781361984332862f0c6e19243828ebd9d7a019a768c7570e093b3e35287350e113b360e4820e9d97018c00280fc9d93195c763c7670d753b16761809a9d7f3afc04d46758eae19d2761c6751d831d5c3324ebf8cce074c07e46bf8c7a1afa75ec00907a53aee1da853e9d7305d474c46718eca19c2319c0570c653a6e031809b1d36192275bc5b1053d3ad63a386849d4f3a9c34e4eb38eca1a72340c7670d011c063b287009d631a04757c7670cc53ab634681ac8c6702e404d86610cc6199431786330c6e1a343408675035a052427580fe8cef19dc3a386a29d5703f40318ea98ce23a9e3b286489d4b1d9c3364ea38c7a1a92750c6a5013618f43344e9f85363a7604d86b91d371d943304e99808e022a74bc3210c1d3a56274851e8daf115c2df46458c8a1b5a737ce6f0db1075e0eb81d90bc13a4e10382f09d23191c73b476b8bc63a34323c6470ed53a3e085830a9d1b178c30d4e6b9cd61b62745c2af1d13181c1648e878eb61b0e3b486c29d0b1bc41b546478c8e1d643034e8385720b82740c0cf059139fe310860e9cfb178c3034e7b83a2009a73cc6470dd939de2f7861a9ceb069c1b64e738c8e1bb41b646cd8dda1b163b686cc8c831b141b686410de139c63b58e6f8eda1b02736c2ad05911d4e07d82f28cfb1d4c2e946438c8619f2735c76d0eb139a632086d105e51c863b687209ccf1d7c3624e658bea398e07d848c9cc3107c2154e5f8bde0d5c1784e5d85ae030407b4e5b867e0b7a72cc0bd01ed395e3b286b89cab0d043094e5387c217f41ef4135826a01ca728c70703a71d1c33b41d183a2074c2f04e4f827610440394e4d8eca1c5a28ec51d0c25392e31586129c9310041c883e0881310241f0440f881e01ca723c40907bd3916204845e9c870d243094e418686184a71fc1d5049938f62ef85d7031e06441844e3b8ac238aa71cc6191c6f1d6471ac76d0ed538ce2f386069c6317a43034e2f88de11c40134e2d856a0d3c19b4e2b83aa087a714c29904b1) (q (ReplayFast.packedGroup 6 0x40b281ec41f086140ee292853ea0730d240448276a06f0d5c1b65035987a36c41f78db2a06717dc816503183ee0b9a753cea700cd40be2fb860ea05b1894307502b854e171a814c5a90b8133866728ce102ba321a813c2ad01aa0b2280ec75b0d863bb27d7c5f50ea5338e21e8fae996732cc6714ce78bd2409a659d01d19ce05846594e699cd21dc2671cce31a5d409681282f2a04f0bcc30390258c8a1d8a811c47309bd40863b282f2a03f19f43b847ff86821ffa671cce302c6329a80ec15b02ba322231ec63d07a117367878ea901f917262e485cd091507760ed81dd0bc1406e05c8704a03301ec21f870ea02f0a2c7694d95814e02a46ca50158bd61862809c25f2023073c1264fc3808601ca5c6c5810afa2e325c3c5770af615cc5c34fa39f8638c2694cfa307a10bde694854f1a1d0bbe17785cb05ed403e26a84169e07094c03e865d1e0540363ab8066a017158410f5009872210b2803ceb50cb601fa7ffc0b9028d3ff63b486589fc702cc05c8c7a8e0b015c3824fd580a2009a7cec13b00e53b2629785ff0bc13b1613e81c704a2091a748cec9053921067628100907f0ae41a382e09077399c378483186ba3a4240dc08903091ffe15083868fdb07dc16f47c581da0c9c17047b18c4a184a3ccc47309b91ca63d887990e5220fc27284b910611ec6394883f0f62184c31188310c4a1ffc3f68729107e210403b807906a60cec37187751dde129c40d47b180ee01d403c8349068e1ec43e287ed055e0cf436f86b704ba07840f48fbd107520961cc83e09023188430947db883e3e72394c8410e521d6c73e47298e521f6c41d8fe3104a120c1db858110212096420807700f61184236846b104a206c26bc4f709ad1f6e7f18fd50eb61b6c7ff88310fb61e642718ffca00b11b424147db8fb61fb2801c35306753ffe7f18ffea0030c9c1734ff18bc6149c20f84db1fe216327ffc4e11ffb20942368ffb8782120a7fcc60109413fde30083089feb18a415385c09fe7189c3094ff18b2e13a430b4fef855a0d5c1794fed867e184a7f5c2b905c53f9e19f82e09fcb107c26f4fe39fca3f8c412846d083e3f9a7f4c3c10a893f9e3cc84e510623f8c412850109b53f9607987c5019e3f543ad86c31cae1fb27f1c0cf108201dc03d84e109c620c43cc80f30f8a3f543ad86c30e520b242e884d709ee128c40d4fe18dba399c72b4fdf89d213727eec5270b191f6e420807700f20cf4774833b055e1f6c1a683530f8a1ffc18883470c563f6e0e083809fb3107c26d4fd78c2216fa7eace7d10813f4e31482a7070d3f4634c87189f9f1d6c3034fcd8c52184a7e3cfc705913f2e07884829f9314ac29480269f8f172c3034fc588da136a0dbc1b70a3d3f0e739836c9f8303cc172425b8532096a7dfc6b70dbd3ef629385409f770abc19e4fb985420dfa7dbc75d0c0d3ed602c87091da23a8c769800f041d3c661c88f189f670cd41b04fb1815202740538cc69f5f0e3c1fa8fad87a63ce40334fab8ce219521afc28106d20d7a7d4c031014e0fec0334fa78a5a16327d2c03107de0f4c7d1cf3900c93e8623984da9f3f0bac07e4f9d88e613fc26d4f9b84a2071c75e42fb893a101c08a82fb07bd3da604481809ea73da42d54e1f8a6a3d4a70ece1f0872110c70e4e1f9c4e10dc70f45578046030406183e705ff155c2ae85e085f70bec17f8f99873a0e6c2f04f979d7205d4137851d06ee070a726c079050e3932782c34705bd1aae03c8287066a1aaa753cea7041d0dee1758f050cee08321bbc37b06ee184a7cac40707c93e4e137817b0c7d3e4627581ac9f1f127408a4ecf9d9e08427c6c2b905bd3e2e20580729f1300ac1fc8f878eae01927c2c2a91f0716e43094f818d9a0daa7bfc5270a7d3df6150863e8b7b16f43094f7b8a4214f27bcc09d0056018a7bbc335050e19fc7718f75002609227bac335028d1d7e0e382470ebe07b27b9c5ab0a5a164a7b8c38b07a13dbe37586a69edb06b403f86570d1d3dae13f854f0b621692767cecf07a93da6296856a8edb09543b64f67855e0cda7b2c2c70d861bbc1b54f6384e2184a7b0c49707bd0eae34c83aa9ebf12240814ead8e1e3ab27aec02104093d6e0d687690d213c2e07f8f0b02913d3e2c985270a6a081279ac39107cd3cb60e882049e5719340334f1f8aa23c361c583d29d9b115c7a74ec788b2171a75ec27d1d8e091a750c64d00d519b633680628edb00d40e3807d0cba091a3b4c66f01b11aa603c8251038e1aa21cbc6f506d90e561cb83950bc11d9e0318ea91eb11d9636286c08ebf1a6c35647578c96195c03f430d823a3d62182c3050bb20c323aac2130e9f3b3c1e946a984fa1aa23a6c0591d411d2e02c8ebc8c5f016c31746e9850e1ba2122c07904891d260548f348e8f0a04786474585163cb23a1c0751e551d061428ecc80cf0154033406380aa018a034c05500d1019602a8064828f01dc0a3420d80b20832040c0750101091e03c8246829301dc0a4414d80ee05321e9c05b07a501f603a807c883301ec20c43d180b60f421eac05b07a9052e03b814a84230164108421580b20852109c0590425040e02b810281ff015c07f410180ae040220bc07b082d01fe03a807e849301e4124467d8ebe19f2392c75f0e491b463af86d08e7b1d7c3a046b58ed21ad2344c7690d11) (ReplayFast.packedGroup 6 0xab417951af8bfe0f6c2b551ad834e0dc28d5c2010a8d46a62f78618a34f0ab42f482f0a34b0f7c2b451a389c223728d0c5e30bd2179455d41f38a5607cc2a2518581c2120a518d185090528965128a3d09d628c2512c4f109de28928cfc18b02fd467614c836aa3370e8c01351998836009a8cbc5e31d114656111860ea2b303a48ac51938bfe086c29285669d0311842e88e80a0af415c30c50c589ee43128c8c3df0ad5463e884835720ad3a067408482a31b0f0481d518b8c7e10527b2c29903d23d928c4c5970b81448e2779122a30f0d5c77750ff81aa067c87f518581d2132a8c1caa116820d5c5ef51818bfe14c42f0517f97a213845f2517d89ee13bc5d5517ba2f22f24271897ca2f313842728972a2ef02141e18432a2eb28d42708a3ea2e745cc48684e3146545ce270890b89ca242a8b8caa509c22a728b7c4e112e925162548b669287250c2708944a2db142c1b6516b8c7e10ca8b4c4f71749459e29581f30a8145962fe85e0a0db02ac836516386ae38c488987590a1638d473b5161834640da8afc05122bb0134241502b8c5240aa8adc3571ec945261489148a2b306f40c24fcf855a1d447e751578912324a8aac4f10c2d454e153837ea2a317fc18551338bfe44ca8a7c1e91d0f3a1c718514d8c423a5a8a5c45b0a3d45260ce8370a28f116c2df51458346067c43b514388b216fa74bc5fb1d2d450614885c2a27f07a4822c2ad058d0e7e1cf9044a27b18842df513ba10215a411085c2a273078484051378c1e089c2e0456f843615ba89ac29104e544ce10d856aa1ff0d5c87f51318bfa15921cbc3970ee93a1e1568e86a25f068c0cf88e0a25b138446b50eb868243aa895c14512ad15b62b68606a253038401351278afa160450f51258afa16044ad50d5a1aa251a891c4f1173544860cf9112a23f0f0c7e5511d8dba446e2f18fb6a2330c641825117869e3e8a88ac1a322270d5c7d1511184ce098c11a510f972a300c2ba8bfc9f77050c7dd510d9dfa186a885c6230c253c1e7838606a21317bc1ab8618a20f033c0a18182a20b43447b34e6f9cde3d9a881ce710c3144061dc903aa1ff190473650fd8a4a43ea12fc23d04be08ea87dc5f70ac915b62b6875aa1f311dc2f050f789ee2e9a87ac83b06e143ce0578660a1e3189c28f50ef9f7639bc77650ed86a62c2a875c2a104f543a607c848ca1cf014421943bb877610ca841d0831c6143961e282030a89438e2cc9014a1c315ec5f0484180ae210286fc6db1c5943761a98edaa1b707ec2a350d983f6150286bc2a106f943560d088aea1a7069c42350d19dfa1862825c0a92095051e1408146906317bc41842fb82660bea84bc09f212d00260548008a02f016480b4fb3850e3eca1bdc28b06f53b5e01a8ed6971b15cc5c650cf814601fa26bc46309ad3e260518f88848b0a1c122474781561d1a859c4352165426e019909aa0cb18a483247c5867e1f123a1c3571ced0c5604e874281cf039c18a50cda1961fa2317c5550c5d432e03b80791f75432624b8f18a18f07a412e50c58bda185a332c665000600446944eab823a3aaa861c5df0615430675480649f5b09447a4462f9f5a18ba85fc57d0aee2c1a85ec5f10bce17b46024b8f8afe15e42c18bf684db09b41544b878ae215fc2be8b8e970b2e245c38b84a177104c82450b9838a0a2c10650b788da137285ac531004d42ce1c68416a16300f41fb853b075142be299841d0b1942b61a48ff2839b073410f4455850202bc2da84549fa30e9c7e8844ea09b155482650ab8cb21a6c0f646478c8e185a84bc033212d42a60b281aca14f16a42b450a581561c12851c48901fd428614c8370a11b0fec846509f845a150284ec1790c25426e0b1809f00fd42663378682a12f058c7b650758066027c83a50958bb6120a849c4cb212311ac241507fa0fe319c1fb8c6e8a2f145c309507f87e241fa847c64900c542361fe8e18a117071410650898b320d5c80a508783921d32385c2850e1542161208e2c8d771a5c35d50838eb61b0c73650818a4a150283fc3ed18d13aae1458eaa8adb1b0c16545698ada17542b4507d9a3604746b9507b87de37da83cc5bd047941de1fe8c54a0eb058c7fe45cb8ba2172c2454ffb88d63fea839c5e30c2d41c620f858ca0df0224219506d838a4142746c3531d1941ae1c784169ffb3ff403f5069a05a3152833c6411cad3eb600b80071f5941961a082a5070d40b61f983f91be90c762fd831d2059418e1f883fd18e13d961568f649f4b0e2c7d250619e360a7282fc34d061d305e08c8c1699cb339408e811f19b93396672811b1a05417610a86770205303e60e8119181d401e80381489c4b04746bc4dc398b2348408d8cf69b7f38946df854d1b8538962a8854f1c49416e22f8e04a0b30d5c73b905786d6415637a877490370d2440d4cdf83c20a4411c4727823a047c66f46d58e4e1b52829c5250ad50026327870707e60f440048064a0a309fc3a6462f8c5e083a827c6cd06d94136146820ea097113c795cf2b0e35412601f80729e071bf438946b1816a05840a44147866a094c3588147000a004c78146b18d0e3ad4358865b048a001c03e4f0384fa3c0a823c0b9020519a602b8668a08b0e842f04f0b8172056c08c8f0aa08722342b9888aa08311ac30085e0862b0c5441f503f865e))) (q (q (ReplayFast.packedGroup 6 0x197e37f865ea61b25e442981a712914c2e4ac857f13114c264af895509de254a983c18902fd39660208e58a60b045400d80729f6b0e641f340119f6a0f4c00880170e9922a627888a9034e068c42548a9915206844a0485990b22d3445b81a1129d216642c897f033e23a242cc1a703462162981c05700b20bd2980c6750c6a119493b52ff91e212ec5f3412b82564bf605e8114a5f703b41735061814e41840334e8fa5e6495474752f9886a114297bc05104094bd62ee8540a5e714bc1ee856aa5e303cc41f501fa03e186a397c4fd02921a0439751cf8572473a977c53f08464962976c21b0bfe4bae2968566a5d313ec04d52e783724b961b1837ca5c30cfc97052e3863606f41be431186223a0a970c3111f193a7e05784391d3d4b7e0288392a497184407484a924954b7605380af18491d962f78764a5b7135469a4e698bde39a473b4019871a00f400c4f2980aa3ca296cc02d016a056c0528149251e019296bc43d071e0f4296ac0b502914b4e29390d8a5a3149c2c752cfa5861bba966c3b71d014b2e2f38e8aa59311b477052c78bda39a477752c5a0aa49aa712cd211c4a31622aac445038a1552961c6db25830abc19c52bd855e4af474452bf9cae4af60678ee1876e120a0d5c0a503563b8403252bb82863ba295cc11906d94ade1578638a56b1b0c1578e810c714ace15a834f05e1425684a85448c77071431d90b8801310dc0045207823249da70ec4e91c39413604484309daf0cfc9034ebf81423b5a3a7c0571d7d18ce03b86328aab15543a7904c9a530fe40188064800b047400483f303a63c9400a80051a51406e03b901aa1eb43d472b52b1854607dc11f52af81aa395a956c04100e51fb61a287eca5570d1430952a9855e4a9e06a8e88a38b471493552a589de39da951c3c11efd4a861a99056a53f46ac8b383c11d7614fc2ed912909054a7630885c6a5370c24111830ea53313845c05297855e0d4c32052958bfe086c8c84ebb8a523aea0a3c0a1028d46ae1e391aaa527089c18752918bba1754184528f8d02192a909c5e324254a362af85e0a5170d4c44052898bfe15aa943c18b03220602936c52b03ea1502927d17d249e2f22910d26d16c1440e0c5817ca17b42f4910436f9ce60dba764c2b91d9133961a991031dd913fe27f8798982f33946148c1718154a161e78bc0a50709441b552818b52163a93fc2511ecd43e62fe90f8a4fb38fc90e527b8c2206126fdcde91bf218546fd527986a60ce28d9c5d7236548762b4921d1ead488e0a99222a34b48748d250cf806e433a1c9c393004d49de05980fe9c3b10fc70e52758616065418346418c820b1a939c6db0ea2134c19c5213a17a484a938c14f02fe06240664fef8bde3fba937c489203549b658c834f158149ae1a9836ca4d3149c933c593039e49623b2d0450eca3fba932c15109b940962f190251cf949462ff92550bc148e691c9250a4c70d4c52d5261960613c4576525f805a019292ec39124ad496e18580c70bc141de1f89076a4b309342c940df81be009a92bc2bb057a009a92ac2bf24a9127e24f84950bc1495616080269c73178c71c52538c2e18742f58b1106a62d62323c5e30c8d4946568835d14f1493e2788ba0a49b0d4c30d8efd0675492e2828151036605fa924c14f01b606cc0be52478c0211dc16085e09d1f18047475245811210ba921c10b060949062ef8306a1a30d4c868833a94bb0d4c1ab8a5ca47f0d4c19b523d869e2292463c8c711aa13dc464523b91be234e27588d28ccb016c332523986ae0d4c534523782a2137a7fcc1131ff148d61a983371dfa1872919c6d10ee1030e2fd92308183030406185e0a3f7178c8fd523185820c1a917c18d02fd48b61918306a4573bb41a98e6ea4530abc1568a60a44f377419a8d44a44b0d4c871522388f61372910c5e51775487e22f8432a43b17f42b3521b963629ac07d88a6a433178c2f38bbea42f178c2f48abea42b15cc2be8a50a42717ac5dc521193ca07a4529520f87220f8a906ca570afe2882905c23d1f8608da904c5751801417e2f6905e9cc713dc7315207864a3f4a74ac19d1d2948168f482dea4070d5c1b54e6388c6398a900c9e903d2295a8ffc1e90bde44fc8e582ad0d96133c2e951fd8bda454c30b51fb8bda17bc54b51d58aea47528fcd0550c310e5e1ab8397221147de3888718a3eb11bc8c851f38bfa178485ac52f21693d161db8f44a3e311bc8f5505f8e4238d423184f7091a186c07c905ea3df17b407d874322a73bd4246511b88b240aa39ec62922a5173e777911b0ee10b2e39e8e6705960b1c06785cf0a7a120a8f6ce2f23d70ecc24151e983e207f401351e78bfe086c29783d90ad509661488258a3cb116421951e38d6a1bba8f0c4751d913bde77b844ea3bf1bdc32a4fcf8bd23f3a8eec5ef0bea2eb28e7c317239d476e04d86fb09f9476654d83571795475e0428184a3ab47445ea51d3828605fa8e8c32f2065473e07982e08a7b0e9429e4b9f89de13c45cf51cd89c22f728e5c7431ce24112463c4ef09e2231a8e4c4e11415471e73a91c590760b2233dc6c30cf5470e7cc83e69c7338e430351c1834e218a8dfc0c7022946f623a83d7074546ee1978fd2a373012c0c14e6588c613ac73251b78bd62da28dac2970526026a8d9c473232144c61ed9130a363) (ReplayFast.packedGroup 6 0x4c7af46bb83920a146458c7f26de00f41288c4f0d7607b268ac18b19120624145818718f231ec1758d3d0cf23a8c8458d149a7b411c242840b1f3a007c1ef421580ae0bac69e8ed31dba1a8400982149a7b0034007905c9a6716cc8794d17990e088c63f4d15987231fa33bc015002e03fc33b820e9a27310c6474d1185021c3a685c079050e3b4a684c3991c8d0e561ca8fd49a0f06648ab4ce18152019a652cc8518c308cc6434c4f84a20a72626c131081d312e0c38c7c989301e48434c47827e321a622c2510e81310e2118c8a8dd3153c374938a987308c464346e98006003c75345b79ede083a1ebc223190d0c0e7f092c08033158400c83e71f6a16da00cc0190ac220942db83e08033006437481990ac20c0c0ca83d7187130ee4c384e317a530e62359340986f0a8c9ad46e9a01607643748592986b32946704c33a1da2d4a613d32316260d3c55d4c23956a2d541a78b0c983f307c539835d1595307e1ab835314c53076991835706a6299260dc883247a22da449c04908651aae0e6823e8033158435580189107220c4494c15a4724882609ce3115693046538835d15911ba62b086ab9f6a12944124661a08622422dcc4731fb100662b0801907ce16de1ce8592849341f462941018736120a00cc5610b5a342430886290c4e16e42db85930bba17541ce81d907c2087c17481131fee4a6c18f822b04e6006408082491a0e19842018da08cc30fa401780670c923b8c3308ec50806374a330c4031bbd09266228c1b049230da080c3e9073a17742ed84850202198435582490806310a124c485038e304437490470ce63b047628c49050e0cd41244c11830e100c62546ab8d56304a330c02f183a19840538fb11bc24cc475c804b030e4e02330c02f00ce30447cd8661050e3772608c6510d7e19243388c1f1b8a373c689818d03261d1c8238d2a8cc300bc03386491dc6071c6118f9b0492064c913410187d204046ca8c110cc2100c6d1466180f610d43304c11982236341408d8e982309f41438d928cc30154330410180f630d46198c11187209f402b843521e500661f48485092e040403d8019182a30d461d8c33182230e413e843f00ae43ca60ac07b006230746ca8da9183e367c21f82871e51006601e8c15183a307c0e38c23014e4cc468b818700323512611c05500ce3e6c3248de71bba0a1c80c4c1f80f637146eb8dcf014e10fc1408f28983b02a479592f8982b00f460a8c470a7610d47814c1580f6071c355805700321ba40c38da71892309c6278287015a10d433046e9983e4b747cd46ab982a345460e41019ab204040c381c302b2313401e86ab188a306c6308c23038e02e437446ab80aa341c03386ab0c92344469e8671208d341e05380a91bc51aae0e38f9b1bc6350c6ed84390d55313661b8d331b4a36446858d9d1b2a015421c93788203341c01e8d651b4e35ac0808c4c9b4f4ccc7cd4d659aca04046224d599bca37546d38e271a2b02bc7cd4d098ac2164c2ee839d03b20f8410f8113268a3fda683cd59186e00c46834101814a019c3248ee30ce2040468a8ec51a21341e05280670c92194433886bf0202341c3a38d08820304740804c4b98964e34615401980f6015c05c904703a600629c6c0ab1f354e2e1468ec29f23074c75a869301fe3e440a453898bee4bae2d492eaa51700541e84883a516220a9c3c35306ae2982931c35724c52cde5778a99069e2cda9c2c4b9094e4cbe2828193265d4e0e50c8e5715ad46de2f691b6a7030334013537f98ee0fd4710516588d645929bec21b04794dee7188e6b1c594c6e98d8742a6f302e472653218546170279cc02b1e724c829bbc15f0c814dd67b98590a6e735c408e8d18a6e3046c67751c5855e4712846c3f5211931ce2a88c72a6df31fc29d8c8aa6db18a47f6536b82ba06b27dcc3411f714da601280230585466623684cb090603ac99c80dd233142561e09094a6cf11e499c5363a6c62bc49b2c4e512614d8e27184e112654d864ba84e517954d7e4a184e509c62ce29aec1bd01d2206a9adc34503ee09ca8fcc35323f249aa069c2b301a60b229acc5ed01f60d5c1b5931d0de14d5e1a992cf24d54d56131863ea6a713a47ec5351a42a29242bb8a4aa69f3ce496b534d886e113a694c0a91a514d2e36d8ee8a69315dc476534790fe07a44775345844e3b1a91dc3571cd1231e463923b11d14d0e2ff830ea683128425283e0a67f14b42c750dfa1be1bba89ac34f1c5a0dac1209134a67b125c7ab533b8182009a99cc4df266f064c26d5335846e08e40388332a667029c05580af185d4cc605480a51ad93c6e78d8f12a65f11b47f253278afa26028a9c5ed22a6186a7adc0b31eb53c0e1c684191e060ea2940c35d056a0cda696c52d250132969938d2d19494cb61898f8ca657116c21553298b523e9a993c16319494c961458212a483175c92047558aa20a2c3aa532396b62b341ae8a748c5f11143175321813a019a778ce2d069e3bc298fc319043608da98ec6d10e4a0bcc247c5d1091d4c6e82a9036994b32c40ad8ca49a5b058469650ab806a095c8558ebea633008407b5317817203fa98ac1dd049906ae08e81aa9e373c6c14d531388023c5a988c02b00c90ce615a8338994301e403b8ca08d53321463f86a919054c3e012802305860e5277dcefb01f9)) (q (ReplayFast.packedGroup 6 0x6240c3818b18f231ec64482eb0026312c1bd867903a6001c751864f189e15249924013839a32040498011014a31f40c48c79031a324c0c58c89002632340538c8503aa32542038519002f16ec22f401385d615441fa84890eaa005c7674011812607346408013191a15441fa8011051632243288d59041b3aa40354013839a32040498441191e01ec20385850ca2322480b86a1002631e424e83df00460bec643401385160bac3a5820d0a92004c79783e48ca3062c0ca8c7d023a31e22c2c4070882323c03d81cd1902084c64980931a8632542c28f0f1e26018c6458c7f000e39242a4874d20a20a1464290131905161603d81cd19020164324864f0c9a19c433f90190d26405c142827f191232140c5819503220c342dd8c7d18f231ec22f8fe309aa141c0a68ef103611106203844089eb0a3437444418732073464088251ca615242118c8b00620fec03386491d661c2c641835f8a5a16242b340938126084c649843f191e0d7c1fd8c4286bf110464a80930426324c2218c8d06be192421f8c8f00ce00c46214213839a32040cb8199031a31e427a8c88813302640e68c810aa2110c1098c93032e066463c82eb19110d7e759867101320734640835f0a921c2c10782131906004c2c28c7905d632240c5819918fa324c792843f090a323c31bc4071ead16160cb8c93087e0f5e2c48c8e86bf19c404981cd19020f5c644835f1926065c0c68c7909eb3aac63e43d7831606540c8819918fa31e47f18c931e4a10fc2428fb5191d0d7e21f8585191d07360e6835f18fa34540c3818d0316302463d8c931912075403b8c95190e089c1118c8518fe029c140802f07ae324427a8f29088610fc6468c8f0ac21616203882489eb0fec1fa8c8b191a158472443d787fa1aa21afcce3039a04740ea80a518f232546438195031e065c1118227191231ec6498c7f190a0a0403b802f06be0f5c64884f5191a0fd42218f2889eb1584203849d07c90f5e02a83fd087211521afc1cd023a31e464382fd044631fc0c78c7b00ee089c642819519120a040cb8c9303aa325405285070a1a32441af8fad0e8e320c2d68e2b1c76117c2a48c8d07d2110c31b435f80aa1af435c864d20323ea468941cd8cca073405580a7053731f468a8c08839b345c643822b0446302463f8055039a1a9c3288c930d7e341c64482812032323c14d8c79031231f41b48fad0ece320c2c48c948537321c1158d0719120a0460481cd0ca21afc3538c930c9a01541eb822318fe345c33f86710b0a0d7c64a8c7d030e13d47f1829b214609446468e3b1905341e68b867107ae06540c88d5918f23f8c646858501fe3254683900a89eb06240c3818b189631e463d8fe319120d541a780ff00ee053427a8ed29ab306540c8819918f23f8c8518c929a2f19240e68ce28ecf0a0c75b41cd8cca0f5c0538fa900d63c4c64583f518fe32340e685611e32325424e858518f10f5e1eb8766989f018c03480a907f60fd46488c8b1c9232323b3cc7f0ece1992625c189030e31e47ac8c7a8ecf313c604802f05d2029c03186490ce20c3464382fd18f21d9c1af8c4b18f50c360c58195032231f41868c788e5b0ff405486a988723ca2353c1970332063463c835f18f9075622081d48b4f3c6408083de83ab0754640828d0a9e1aa463c811d18fa061c0c6818b18f63f8c6498c8900ee185417582130e961a8c35380a903a61bac6488f5f0b4e146464685ad1df11aa6146818918fa029435486e883ab015402e858503aa1cb463c8c89031e062463d8c7d00ee02943878c870d723562220c445088e10ec2208c8d19263244647840726791aa61f483f507f6323479f8c8a8b0b1aa40c58c7d0b0a0474671cc4f18111aa66278c090d5201dc63d818718fa04741af46a99812322414786a9023a321c63e8227044606346428c7f1926029c2d8802f088e18543348f290e660fd41fd83fd0b4e32346458c910a923922354cc0919120a3c1af8c7d030e063463d8c93088e1aa40178c7f0442345c0538c848d5306346498447051e015c74d80a70ccb35946424585989e06646498447032231ec03b8c09014a07542c2435f9aca0d7a186c30d18f50d7e6b58c95181202946448c8505020da467182e91d960e1435f835f1e920a7c12785ad1c7e16ac6418561066a32343548c7b0cca064c6494ce3981232241b48281014a0f5c63f802f1e3609446418e3b1c5632342a4858919c6323a6b5cc09014a32246b28c850b621d1c35e83d70c9a3c4c63f4d65844e321a332c0a507ea12242218665050208846424d59844e32141b48eb69a2f01dc68b8f108e5b062c0ca8191033231f463c8c7b1926029408e80770b0b49bc6ac8c8c83ab30240488289051e0a0c6418c89190a07540c581950322066463e8c7918f63f8c649811d044231fc01780630ece192432882e90ce21cb410f8f252146089c2a48485191a05042ad8f191916150c9b783fb117a161420385af1921356603b901b1e2212140188f191915350e02a828d0a9e1d343878007211d341e6a185611a0d350e242802507ce341e6838c8c9a2f00bc68b4d3d886a0e3420c4d158422313e1158c86842332041088d1519190846108818918f11c262da92f8842332042a88e4f19160fb41c5818d1926110c1e987091d461c1c0e9821105d6062c64442118422) (ReplayFast.packedGroup 6 0x151a627d33702ad312e7cc83de98932b5c0d38ac2988f0d3c1ae8b28988710fc8074c398302011c0bf467b81aa048433d8e6c98370c5c7414bfb9f320f8a536ca5d14d92e3e9278bf2841f083c5c78bfb0b0215ec5fa4bfb971e306c5fd45018a02499260dc537171e4822604c02504992e3601b809f02ba401a5c3c13925592e167e48542910711ac2379294908341147389108901b18a415285c68ecf0f0c2414755867e40023a7c34902fd0f6e1ed874d843615a23a5c5e30e8a2f2a3a3c2a31e651d162f185e709462e8a374c34503ee4cb235dc023003e03da354c98f01aa295a353cd1f19ea046c62b469f89d62efa34bcb9d09e22f12342cbc7173e2f722e6c0a50b9919e645c84e1117519961db84328ca3175c2ef83088b0b18ac1a18fda8ac7063c26585fb06110dfe152837e8ab70a146244559855a4a9a2a2c3471f8113d60558e9c88974a0477482470d0a0522220c35d056a03ec81244099dd20d740a18fdf0ed50f5e73e83570ec638e437a859722820daa1eac41f0b250e0e8f6802686f7022c21843698bba175418341fb83f64202188c3431f99073605581cc861b34040ae8c9885f7220c60d835706ba225214dc343070509fe0208f8a842b064488142138b760aa2108c33f0621083e5c28b8d170e2e4a106c54907a9075601883f919c107361418ed2838b10dc1f58f0c80d3149c2a2403d83a6193c03440138ab6158c2f040118ab24a32006c6530e3e1d22003c1cd1902001c648803d001a07146048d1518fa075464981970332064c63c8c8918f63f8c14582eb00ee00443a7844b002500460ea8c93038a302400683e90022323408b8073003e3d820eac1c5181200341f480071922075408b8073008a0fdc64541d5800e32440e28c091a2a31f42868439007a0734640805903aa31e40ca818f191231ec145807701361a4c14d81b083ab001c6488439038a302400683e9007a004464681cd190207540c88c8905160bac10a854907ca20942428c8f00f621020eac1c51812073464081d504fe32920eacc7b000e324421c81c5181200341f4803d0022323480d848507be321c00f813f00e50716006800707fa3242006c007192200f40068439192607141098c08838b001c648800d086a323c21c8c9300223234205933c80270a6c77d400d801a3024623800d18120044646840b000e32441078c7d05f632240cc8c930a1a00f40098211039a32047e1807318fe01140e28c8b0e9a0a3464a820d03a90bee0038c91007a004c0068c090422083c63e8011191a073464080590516026c349821518f2065c649850d053606c408b840b093a0a7e1ef801f00e50a6e1b48ca4842b07346408007192200f4108828b1e7508460038c91007a004464681cd190201ec03b8095191e31ec1cc818f032231e46448215090a102c1ef400d841e31f40038c91007a0734640821100ee000c0068c7b031e064463c8c89023a43047cf4211841e31f40038c91007a004c0e68c8104263b0c649828b191206540c8865118f231ec7f1806b0c9e057c7c8420f800e324401e8013039a320410881870316302463d8c8900ee0a2c761403d815202b414d40138a92004464680131812102c01e420d839a32041428589190507560038c91191e0e3422787190e22106201ec011191a001c1f088252011004e2a48011191a075401e83e1104a0e446478c8b00f6004a0eac1cd19020a2c1058c890ca20834186403d802232340e68c810806322c27a8031192a3ca403c807b07ae320a009c0311e5100460038c91002631e40c48c7d015a10dc0c78c7b00ee07346408059032a3224145870f0e2e065c649850d00223c746044011839a320402c80071922004c63c818918fa02b421b818f18f601dc0ca8c8905163b4c3508ed1007a04c4008807305d201149828c8b090a02661f58f70807b001c6488437002631e40c78c7b00ee07346408059031231f4056819519120a2c7698ed10131004e0038c91086e07346408059002631f4056803d0912324c0cc8193191231ec7f1828b05d601dc769874f1da21a8408b811d1812004404cc3e908223c7c6454011839a32047e18010807b001c648801318fa02b421b81cd1902016404c8c89032231ec03b81d5007a3b4c76883f107a900f60e68c8104fe32140038c91002631f421b80ad000a00f20eac1cd0aa2320204cc0071922004c63e8437015a0734640828b0aa20852009c007192210dc0e68c810422061c0c6818b181231ec6498c89015212243a2400780263214003803d98c23022009c0071812104c01e801281270bac85c401380260734640827f000e302420780731f864dbc2a3801f005231fc0e28093041e1a7c34b81ed04a2320c21885890b1632548d285b117e9024e2a4855103a9004e0038c091a2a31f405581cd190209fc02c85ad187231fc00981c5007a103c039936f0a8e007c40688bd01261af435c86a10e1e083c04c854903ab1024646409398fa02ac0e68c8104fe1d1c14f8c89033e06440be8956807b07340038c0918720a4409f8236802716b414880071812073411b803d26de004a01ec13f081d004e0e68c8118fe07141488237000e302468a8c7d015609fc64586bb007a0fb46418c8d027e01cc00e801f08121524107869f0d2e07b4127824c802342e463f4007839a320400880a518fa)))) (q (q (q (ReplayFast.packedGroup 6 0x12a40394405a1d210141c88f3ca1d31014861c04500e543065f784e117b542f649f8145163932a603a807b19513b8e2f38ee2a17338bc24143ab87561c0a7d9cfb3066a1b94340814a9e93178423cc47b08f2009a354c8f90d522c545ae8a571e92301a859cb0916a23a345fe4f8d97c62ec42788bfc848f0724142824680c73a9c947806285fb08e411f821f05fa3e32847c5350496163a845d37118a140c61a290308e1302bc1fb87089e4701dc3874d859e46361449e5087948e13dc5135069a2d22f9a80dc4ef09d62dba807ce311c6e4422793c0412675036e06d817c9a6710ec6994063805a029408f80629d0301e413e8ed2998301e403a8cc09227116c489483f862620fa644c5df08de11c48f4854492d317642ee8566922710bc793842a8f3b0784776459da03618443a3834925a6261480d879d12760d044a6834512260c3c4b4824f131e421c0f289930bda167464483b720d1167e20f8fa68b3b0d4c36086c31c6a3b6437786191ece49ac77f859f0b3a403a644c3530bda395c74080cf090612ec236885712e613dc30d91530eea0464644508786920d044a68345122624ec187896913263bb43608e350bda0d4c86e861b0286134427490b712e5406e1a4830f12d20d044a6893b12fa406c3ba8c83132541ae0a19000a0370d2480d8341129a1bd41b6893b06a6264a82ec2170475041e1608106a0370d244be901b03f641741a48985068225340d38857131e12fc834c57f12b9417630882a32051415629a81dea0370d244c5917b06920d044a6897d034e215c25f895d06920c3c1f48575130a0f0493691989fa70edc10746cd8d9a0db2064c0c91fa540262718a389fc7068c0a289529e17139443b40cb82ae063c065802307c21282187c30f0946140c1a484a722f5254e1a786d91ec10c3e281830f1fc63c2c4a984e51d16138c3a5495392a6128c1a490091fc60c3c7858e570d961d8c2518503069239f4270936092a7140c1a4901b09ca12942708952a0a325dc2718bc2a08f16a48a1501b8946140c1a484a512aa138c5b85019a4c62b827f1c4a30a060d241a291728193055c065802301910c3e2518503068a0d247f1917281931804064818f03263fe40c8830f07c1405e92a80270a6a41027f1c3410692128c7f1850326bd3f8e2528fe2a01f02ac670500b89de308a804c5810af625dc0fd89789fc712a47f15001a59e0db27f1cf0b0a060d247f1900120123b0c8b75009869240047f18503200f1384426500189ca3f8e251850306923f8c46a84e3109d3f8e2518349019e035423584831fc60f044bb4fe38692128c06a858112a93c2e281834909464d8a276c34f056a38c47d18ce70eb61d8c08c80b3240e1b6c37a86751c5a0ce41b5869100f209f40ad8f0b0156429427681ac9fbf23747edc4e310ad3f56120933e9fa717742ed8fc782220332791cd851e4507be0f781f9004d36166c2894f06ba24627e0c9850afe263a7d8c36d0dde1bc4361875d1f8d3eb606a8f489f1b4954066450388e63e3428184dc9f3f2c042bb8afe9f1b064c2dc4f8b810e014a7b7c4e512751aa635488f89cd739ac7184f61869e0ce27acd127241936161a9834f125135be0d1926a9adb35bc6b685b11b0935be2da85af1add3d369bb90dc9e93067c8e24f3ba23a3c4a187c013061d3cbe5848ec317f93cae6778d7102323462143c28b050e36aa459c8e51166068c42a4f29909224fc0d389549e3f078486e4f1d82b649aa611c3530ed5307e60f8c229e37050c7ef4f1386a64b02786d1251305032606481569df7118c27b848a9df30d747774ee586ba39da771c5e90bc62a62767d24f17bd3b2e06e80eb004d3b162c08bde9d87069c6e24ec18bda455275bc41b26cd398e2ed8e629cb310f48354e558c52395204cc437013109fe09c827e825304a472c4eb3813a4c42755c2a51e993aa62fe92f29d4f056c96a4ea386364b9a71dc6051c753a6e2098b86994301d46504e91a0e6494a73dc2c124b539ce2bf91d49ce317dc2b34e6388f246ca723c5ed1cc538ee2f190bc9c4f0afc8c04de78c42450a080c391020137965b18b7909e22dc2355c6ab0479124e4128f570926004c8d24de3809a39ea6f0c09f26d51d2621f850d216647dc3a44ddf869209326eec0a11d2201f26ebc5d7218537568348dfc9ba703c407090b49b8b49ac7398e7c9b530d3c6ca4da78906447c8944da58da20bc26d1c0fb1b3d368623090e90ca1367e1ae82b5258d36761a488109b2b0ad47d74d938bda0d4c77f90550c35364606791d29b1f3d5c21543b98772436a6c6c19f24d535ae10d91189acb17dc2929081232a46426acc19f1c6639cc9354d4388de1aec8f54d178c4e452a1bfc3410c520dfa68ad37318a1344e28192649a0f0d0439e818b1fa534062d5858c99c718ac7f64ce180f23b92652c207052208da64cc0fb05e932566ad8d0d023a30f218bc3171f19324e1a391ce8d9b1b341784c91856a1d42647c43708a1197e01b83a70cbe01fa646c3d50bb63f92092c05700aa0492645c3531cfa1dac3b1850b19131bd49354c87a03a39f2642c3690acd320e1a98eee8abf387c2c942c38436157c00881d7058532062bf857d172d31fe07884812335001621b800498fb047c96c4c7b8c424c822f8c5210be2174a63cc46d18c3107c99c45478772) (ReplayFast.packedGroup 6 0x13bc3b7931b20b2472c36d81a91f3638b2496ca2109c22ddc9b9850b20b2472c14881e123024a6a45cc15f221920c60af8b9715be20c44ae84e326962dda418c15f0a023d22319c5a91fe9057e319840902be29fc7f68e7d0eb61d6436d892d203a0d74418833909d24aec0a2912b137a1d5445c844116c6128c2728b70a03b2b649928e5526ce4bca496ce7d0eb224b4418901d25764c2280ec4bb1092110425189509fdb10240af863312be445c755c629163b0a9c7994a7f8c664cc4204863302be2a2c73e875b0d86246c52d862909763fb4957415f8c661024623911502be29fc58e4b718286051485b8b70963b39f43b58eab0eb61d643b186db25761bd419c9309028a2c746b78b7094ff44546238e7d0eb61d6436d8a7f25760ce480e90bc94ff12ec53f415f82be2b8288bc4e51705057e594895f1c623e8c3ad86db02be0ce288aca8b14b6246c5358dc5033e068c44284bb15013aae561892d222a2b5a53fcac3125a448444b46338c66285e1888408937b0d7473e875b0db6285c643914f1ece07844de82411d5518ce6238a7f222e4dbc9c08633163e39f4418875909de4aec58e51d39bca13bc27b8b648c670ad40ac8e311b8a18cc673875b033a046476186c30db64e0c93c834701e6474a9c5cb7b1d86173c4a2c94511794e0653f936f0812311c88b84bb203a229c22084a316354dbe2048c4714fe445c561936f15ae173c56a84a9112e31247d1536fa4722b0a88bcae117162ca49b78b831c62445c3ad819d034e1b6c462833901d2050c0bf874f068e27148a78a22a6df2b8425d88c5056a339c07d936ea047107c8114633856a38c4418900f1b8a339c3ad8763088e1b6c37a928124f23bfc13e8632a03b20c480e8dc4a473444c3b5901d833a48e253fcc4708122a2c5418a5b14d629fc5408ec30b9e22142548a7c94ff29fc85684a3203929fe5358a5b151603cc2518c890906308c6e28a7f09d206747e2842321e148e62748d16881310245cb8a8915be48e44ae84e316ee13945c084bb0946230c5b6937781f60ad41ae938b1f5d4d2e5448b2709ca2e049b9819f0976230a91cd34b08122b7c5448b89172e3f9c510923908122b7c54482b527022e5a7f3c34301e632241928fe709060b9c15e82bb00a20e0a9a5c409164e2b7c54482b517122e4c5cb835d0bde4ddc510938f16ee4dcc95d819d0d821bb477682c91dfe4a6c06785b10e9e4d2c30c538f94422c9c56f8a89056a0d742708b81271e128c5b6538f8bde4dc627b846326e14d2e0a1934b0edd48e65bb92bb0d823bb40f0923925354aee1ae8e351db24aec73b538d81f64b1a9c5c6cf1cd21b6c95dc4e925760ce29c0c35d09c22e0425184bb16da230c9bcc0fb09ee39a29bbc409221b2c9c079834715be2a245cb835d0bde3d24236848326e606740c2817f084e050c7e28ee909d244329b9d31b12a613a495dc143216d140623685009e932b7c5cb8b771e92138425d8b809e932c9c54488c30daa2db42518b81034e13bc98d46d586ba391c36a8d948813489c6408f49081215f49b98b7f1cfa20c4270875b09d22dd436d92bb216d4dce25d88c10882128c5b5440986ba4dcc5bd85cf16ce11ac73e875b09c21b6c2048b72a6e712ec45e844109462d9a9b8d01f0a72472a7eacfd51ecd18ce0558632a6df128c5b7536b864a40c22adc35d056a178c8078e31222e1d6c3ac876310621b6c36286f5088e4a041788eff0156156a2cfc5970b3d4da62688830a25744ac5b94f499e922a0a640cb8b19022e52623d01914d640646238ac294ff2a2c5448a6b14b629fc53e84f71845406680c834f24c62a2a9b3c33f1fe524fe272893ea68b139450c53418696184a45dc4e5117540764f7899d14b64d040f4901c8eab03b43aa5341951238cc53e52af910a4abc4f7533f89c62dd299dc19f21414cde85b88b8a66713945c05331923613945405325925a139456b5323819a1d9c013532192ae138c5b94f019e02060a14dc19105354c462708b1ca60f411473681e1019e4522827c34f034e413c6ca52f394b6269c8a789faa5cf49541855149903645248c0529ba5362882910c34924414b76039823aa5b3430c11d52d5831e4c1a913d22715bd20fe079883ea59f086471782c298974da462548838bb6220a94dc1e91385467e0c8919ea51f13944ae528d868e184a833c19f01aa419a941c36b04820a4481c526f8686204292dd14d1339494e8a68a5aa47b0d0c3d8523985424602913cad90afa2b720dfc1bf1035488604482789e932a1c2be8a888cbb02240c142559c3e1782122c1f123d214cc7a441c7806a09540e3807d0cba091206fc0ef01bd4836044881b2413061c0c146d78c4e1b5a8fbc38b074d15561c58554a3db07848c051d581da132a8e7d1b305c946e621b83d0a367177c241519b834e14428ccc34f250638b2139c34904e5465614891818692022413d516f8c4e4aaa8b4c0f3068e455e24185df05c10ef61de8f7ea29741c42ed8fd88f8b013c8dc47558f8a1d5415e914b23d14556153820ea2971f142ef91eaa2832e042bf8bee8e4b1c942e451298b56163a893d3150b25449615a82af13e5440e7ab8fdca1db165c420508792d6258c27b897e998b2c542bf8ade944b28948438a328143028466580af1989028605080a31bb143a609893049e7b)) (q (ReplayFast.packedGroup 6 0x3a2c7768e8d06a63bfc08480d701a2079427d8619039a119431a421389760142084ceed0a724ada028c0490afa15cc0288be909ca01242b9857d00a2262402485730afa01445db8be90092042441f9214821301242b9857d09c22f542f38605041e11b495e8b0e80a3181402884cb009215f42c0805116fe181410d8b6b19020c7c1094051809215f425f81090bfe086c8f3874d175223942f380510632084458092a9148501462f3857d11ca16045a48e33033e1d843b18f070c861bd41b6834d050201441898a4301aa15b409381eb03d241823a6c4e5021301242be821b0212215418c874d12f6084c4b34aeb8bbe49541df8fca8917178c2ff92890ace0f242cb848b1dea41ca3a6c3430632086c8f3874d0b2e38e41a68d6b24820da40c79251036a30e242ac109009215f425f8aeb12f621544a58ec312712bae024857d1cfa1d6471a874d0b2e2bac5a48ec116651d3610d85ff0e9a159c2ed8dd30806120a575ce390c8e0d4c58084f115d50426024857d00da2fc45df8a59162e4b2c06792c9239903963ad8759076e4ad2024c04909460394084483b8c0a12dc107421d875e10aa072c0e517fa32140728bb1107623b42ff85e7043a260c02484b704360c6458492a914960ae4108837313ba2f3a642c0e5107623b45a8821d13062ec45fe8d5916112fd6071802696e3398c99c49e19eae3d4c2b440e58212160c02480e5096e2d9a072c5e701ca17fc2c1821d0092181410d8319107612dc6408957244e22f49548a1b057208444ee837316e527767318ec8907712ec024437389ee118c183830b069a03e48a9436f928e138c59d42fd9dda20ec77f421d843a04263028109041d09b60a192c2843b01240e0821d00da292c10d8bb11c661d6471a82fd179e0424731826c85fb38d45fe84f7216509b65a88bfd161242cc78d8f3a843b012407281c18686070418c862b06c60e02072c5830c0a042464080e51641042625b804881cb42f41a98ad8809301245b884a500922f8c2bb8be100da28fc5b891e70bfe086c5d285e701ca2d1418c8be715fa0abc7198e89190e1d6406781e1259208ec5e1806f24aa417a072c04917c62f9c85e835315f90126024883f142d01c610e928880db17fc15c8313043649d2024c049149601b41ed804917ea1794302820f097e23b430387590e42285c5d88b091d16033c0388b5106322ff47c685cf1e920d342a68da10922120c08d840308223152038cbf50bca181c3ad86c316123bb40f08e8b019e181410781a71e0e13841488bcf08da120c1df83b1082208e410b802702a60bf2036c21b0092292c036831917fa2c2415780e5232e084c64380cf1762078423584a525b2120a036c049142e2d440368f2f11d901b610d831f00e22ec4036818b248501c618f821b04262ff2024ca17107e15dc3028049041e42fc5248bf9055e465c27080cf25922f32024c049063201c42c186050436042408592271902286c1579197190e138406781e116e64b647318482821714b47ad41098436012418c8583142e18140848c8104262d9a084c21b063204245da8a2915ce178c7458c8709c2033c0f08b9b047611b420884828213479c0849175076e042a109c5ff0425042610d85ff06320424586821389e2191c3b58597069a3212085c46d1c4e369a084c2af0bce479c10d85ff06860c643038e890eb6033c3618eed03c24c7c11d806f24aa0c1c1858373031e05fa038c049142e181413681bd063601b403840e586360422038c58300e212fc50d406d843617fc0858e8f01ca01b40a04071843617fc302836f03c208ec0388c8104262d9a1b7c36f176a321c573436f843617fc719875b0d863bb458682138b9e3d241a6859712d23cda024c577142e012485f8a49169e0dbc47581a704262ebc1edc605094a083a109c5770bce38cc783875b05220a64361821313b90dbe302826d897e083a06dd2cb09c2033c9648b3a8093160c50b86050c5a012418f80db04da178c270836f1596283c59d8e8b019e4b221b7ce7d0ec61bd41b78353113a069c8508e43135909b65868a4f16aa23c40d391150bce38cc783875b05220a6436189e1042747b477640498b06012406d8051069a40741ed836f222d036e302922719022c8476188bc80a3086c2ff83072462479c92a806f26fa08ec0f782a88093086c2ff80db1e6e086c4b485970b061814024922719022c841a98e388093086c4b491e700e249549be823b03f2012402882130865036e2c18a170c0a0d3406d922719024e2c59040db8436479c038937d0476062c0c882a904da036c0f75117834e0db4378875d1c6644562528bb486df0dbc0d383daa21b173c2548baea17b39f43b186f51c7240862d8836a86df38e473e85b106dd0f6e47885cf1c72232c2cb83daa03b2d5480e8b550b9e2cba80ec3db0b2e38e2108c2b9042229fc7f6c0bd06153d6e10d91ae8213086c1b1810906092dc65bd858317c5285e50b8b709e9313c43234b7192ee138c63c8bc294ff47a49704a1789ca138463c896c88eb11d48f949bd883a0dea496c1191eb522e60f09194881310240af8a89106222e44ae933315be0ad45cb835d0bde2e2425d8e550946230c4e18b6d01f64d9c5109021227d22e650b883182be20c45c0928f02be20c45c08b97164e2b7c5448b89117224b20d4c35d254a) (ReplayFast.packedGroup 6 0x412413d501d8bbe11c423791e905c53fe62728d849f972a7c2708aa886170ae42ff831304360c2c08891e123d125fe9b084e109c625fa7cdc1fd009e0b9a7c6c4e11eb313944b64f4985c63cee2ef91eb1e653cde4a091e905cd3cce15d89410ece495a797c2991dfd3c6e1ae8d94891f03ec2478fae9e1b0c9419f85df08e211bc902474f81d21d3a782c93509ca2bf277ac0f319123b825abcb510ae62d5a4c4c9890aee4c9a4c4c9890ae6260a764c019156215cc55b4ea392f6138c5e345e78bce17a454a4e95855a299a747c8f111160d5c4574e8d86ca070c0cd4e8b8ae63072744d123177d398e2b98a4e9c77283c2b98a10990b35246f68c511be235c4677806389aa018a613c4591909307660e8c2697eb15cc46545e58bca2fd26e2d1ab0bb646147e446978d2e13bc87b4da78032368655a85731575039622c84a5076e03947a24d6b854e1aaa689c3bf0762495a077c0ef03fa07c468943bb810a0eea250c199094103be1a38f0505ce03bc92b4d13868e037c92b82e0990b0ebc1ec8414990307fc7de4bf58bce17a4549415f8c0a057a5f4cf9d06f9203622d880c9647423483f4b1da0ee315c1fa8dfc94072f4c2758bb4935f29cc5528ab511163b0c531495989ca2d124a2c92109ca2a92407c5e30c31137e23c815509bd1fae2cb874c8fd338c43b186f5201e111c88984f5240506ce85a8566830b06cc0c247478a4a414c1c8919080334a8c00c4651897628c229cc62b1c8114ae20a8fb5085514a60ff932c86e7459c100802686e314a4295894085270d1c7f942138c4e116c4ee40db8a4e491a06bd30d033e068c471401981b612dc00c40498c4e1d1a00cc0490426006406d80d705262fa218fce7d0ec61bd43ad86db06a6321c93f8efe85270a4c0d241c18af6286a06bc0db0032084c0e0883f09760c7c25b85730e5216045c8880f16462da445f8a1d01ae2b6a18fc4a301b5070606d8019042601242c085730c4e3ccc25b84a309760a4459189591c76070445f42939cfa1d6471a85e30c4e1d34799845b0b2e0a4430b8e951e0d07060cf8f06834b2d3c2bd8b208217160487040e59f6a462c21940db803201242d680e5021615ec06d8be7168a2dec149883f147e070447084a5174a38cc3ad87630db61bd457e8353190e371477f8f67034a3e6a149c0e501b62f9c085857b16f600645a28977038223842528ba51ab22bf20e0c0e501b6042c2bd84bf16f5036e08585e50af6039406d8b8b0c0e1d6c36184e5130e20fc52784e117a611b495f8b0c81b70c7c085857b01ca036c0e0829309e238cc64585cf1e921d843b187e90fce22741ac873b0dea069c8cd8d3306e1070606d810b0af6039424284a5128a3b0c56c40db821615ec072801916422b2c2528b2f0382036c41f8a0e81b715ec06d8b20863f0c7c085857b01ca322c25f8ad8863f042c2bd80e500320c7a0e0c01903810c7e25f8b2085270c7c573410b81ca084c58380e504262fe41098019169e2f8476188eb06a64432084cfb5082903961b985730032084c02480e515fe2d1c5f685e306a638e430385970ec61bd40858efe81cb2c741b985730426039458984a51c76181c3ad810914aa0c4c97884e51319042636192cd0211039607285e3042615cc3948581009214e45018c8b1cfa1fac44f8459094a0edc3b081a70ca22ba4837873b1e0e13c47a489af0a220a4c699453986264bc42728bf481cb15cc00c8213159a0394508831325e213944a440e58bc6321c73e853901c92fd649b8ec310a5280e5018ec310f52c7625f83728ca339f43b186f50eb238d42f1865115fe25e46e28f3b02b63a2a328c6511906139449b465195d235bc4b24373842615cc2c0801916462df45c88373117e3b0c56d4373842616042b98b7d15b616042b9821300322c8c1a985cf09522da200cc0490c522c741b1837317ea0124314860506320a9c7dc837d031a062488c86511c7e00647fc911b099530e61a1915886e70dcc0244bf59fea01225f4cb8b17ab15ec5fc4bbfa0d22f0a5bac18906092dc62398d1293c306d41c049dd8b5216fa13cc30f04f1250607a8bf4925f064c26f4855925e13dc498483b9a3e047462b4815852217023a6c627228d0f6e3138f3286e70a9c751410b8522042a18fcec31195084e02482118bfe086c97541cd89ca25020e0c4e5128d042e22c85c280a31af414e404980920f6c028404980a2128c0e080510c0201242c0860504360c647548211021632049138f590bc6073473e8c870eb61d640f0853925b24ad20e6c31904360d8c92141c1809215f42c081c116fe2c9402485810c0a3204028857d09522304761922683831294028c1c1107601420e0c0490afa01442c082130382086c2ff80490afa160430281cd06320c7c6408f5904220dcc4ee8b7483830704024857d24321604302874d063e23049549226902702fc0ab448b89c62bda1b9c4630bfe0dcc27b85dd09151d3602881c1043617fc024857d0b0213144f08b71267d0c7e25b805083831d34024857d00a2070418f474d80a201240e6857d0b02084e25b8b6a839b084c0e6431f896e3c320e6c0510092181403681cd096e3d620e6c051009215f42c08605096e320440a8813164a230491380d781ae3712084c6c3055e3bb429c875081af38cc3b186f50eb238d43ad86c30bce))) (q (q (ReplayFast.packedGroup 6 0x83a79bc0130c2245148ea8f3700253e661f290069e6f0b548b280f501c642d2799c47909b936f631191448d0b1a1425085711d1136962a7854d1b7930262ef91588d3f14cc1d0cc090741004e009869f22d2004a59bcb05169a0d3c5564ac58a66496252eca5d166d29b62f786191b4a1dc252eca6d06ba2974562469797222e5c2b98b8a89431a5c2504f29a0c64dfa793c57b0b0206945fc900f155d3b5e6328e1307e6385a680c3991a013a365df85698b521b5a170c21f04750af671f85688027004c07692fb05c207c415e91f11e6d344e0d0819f16952dd62b888f885bf0bec16f4813a5fa204c5ba42df86ca070c6894013802612dc16f4d1392ee35c2613cc1f1d1630523f6ce8917a613845f342df80260b7c0fe81f10fda0b8468990b88fdb0b7c0fb801309021fb44dec63f082610ca3f6c01305be3a340fb81f11282309c07242e791ce068c45a42df85be0aec1738013096e12f43f68ed7128210747a247ed802626f420991e10fd93c366028beb09e22ee26eacbeb09ca262a5c7c2a9046d26f6173848101ea022c21947ed83721656154823e85af0b5c8d740139baa004a16bc5830b0223b2009c013137a0b5c28d92aa85af40c425192fd0fda0aec4a082bd0bbe06e41b2832502ae184c28a819a8027004c79991568027038c5c791e905ae26f425c84a3090211fc07a8e1f0bc2180c8fe85e1073215740098595202608f25c7cb8f05bd3b5e0dc90be9d9f215c27288e699c7338c6234ea986ca070c6238d15117526f64de8dd525623a3272dc1c31cb53a364de87ed057a177c15d903101ea40b4192815703724aac31684a7022a2dd272dd3091e5235f25dfcd2d0a5a4ca42d4927c937b2efc0fe81f1137a40b2722c8af11de23c41eb888a9c0337ac1f88dee99c730742ba8c1e937b0ecc4de4be981ae22c25dfc2df05ce2e3e15d89410bba17642ef8e0096eb141474645298a521a1253fc533074110868099194867f0934894432588424ce20dccce3064a06e4077833f05c2177c6898482837303cc0dc430b96ea0df20dcc0e3037203bc25e830b140700648bd43a1883a164a185ceb714fd06e67f381b9140603bc25e860301c60cfc18581f1064a3cdc1d88f0d05ae07dc0fe85e107420dea501c0e3067e0c2c0f883251e6e03bc1ec8f0d076207f485a91fc8f6313845f7475597ca13944c245298a521a5c2b8912314051a5e34b8bd909d62eea294c4a10ae22efa250c69717d9126e2718bda864f493c5c78ecf09d62f02185c0ef064a396c2ec830b067e0b9c68985dd05763c9c2ef827f23f90c2e19292e123e6396c15d82bd0bba177c077833f1e6e344c1ec91fc83731294077c529064a06e424d875501de007c039830a83733b5c185833f026a0c9c0dc82e68937126c185833f03ee0a849b5827b0272412224dc30b1f32089411780430c7e1ec419f8f9b05c2177c2ec92571d52422c5f484a11c8a126a250c1310941422e7e1830a9f370c2c09c92ad06153e66185833f170e0b9a297d08b1a310c2e185852989461ec224dc8251f3610b2185c7b1094e0cfc7e6830b09360cfc294820e8617126c970830b0f61126e90287b108d61d54192833f1e66126c84980e30a5e48646f182d71f31486619291f28a5f0f742975205a6da0c9419f8f33243207fc9025219867e0c947998371240b102422f8b22a3fb10741d151f39cb6474e11d82bb043d14be2979165057a0aec79b4f9b9f36497287cc98509c62f42803d00723a60fbc1fc8e10a00f383462e83f31c1511d629690f908ea009a427d007109d47ae2969164864f3f0c193469f81e61a7a8f0c5bd047d2ec65848bfd11da2ac42208bb0a3a7317c1f58c628f631ec43aa8ce309951ec619f87b0a35746ac61e51cd823634728d7c8f90afe23ba816d2572059380620e912698e7057c4614c419882153c2a88e00988336cc2a68dba987f31cc61f854d188146ae6d983f31b6d46562d583879c3e163a193c13505cd06e61938629067e08bc0dc838698e7153c639501b87ca0e8a45dc8bb109137968e98de520362e0a003c02d0056001a8c5c0a5036141ee83d857f22eb2ecc5e884f717fd41ee5de8bdb09ee301a6eacfc300e603d41734c539baa314c83d8c569e67120434fc3b31e651a1634f8684a2b317741d1452f8bba14bc298902d92820b825cfc57911d51a165d48bf109ee1a1234fcb9f0d3e1a12629d02d07d6314a8a3c59923f945162fb832b0c1d3f267e49255208144be4a3814516753c767898f1d1cad09760f0825ca257247c2718a9a81bb42547f480dd01d63f22871c35d21c5448684a83c124da080c85c511989ca244288bc0ad089d06fe07481bea01340244884907a68a241a799cf3305c144561209280a21b067c4bd50f7a12a3fa407880e11f910e4e83783932489438607081ee9d3f0a0474f50d59de63fba869c45907ad42fe31692aaa17b0454062927086e33fa41b8909492f7252c0d3897a92ef25dc89790d51689410e00c90429e67177c79950b38692483277dc5ed1df500160528004995301dc6544c7f88fe31fa846c0bb2601124e1cc84928c77016431d4f9181723e42699c2831a6541fe2fa931c8ab317a42ac4d1181563442317c28d0c5d41de08a8471090525de4a38851034e25da839d14521a62432834c517086541862eb91f4a0bf) (ReplayFast.packedGroup 6 0xcda1b7c76b1c7239f427484ef0b2e1d6c8a586db158e4a045374345966e4e1c60842e38b520b562969130834b02e4397410b85aa3bd4009801103720b54195810b05c60ca441881a50aea2c4447a8b59157230145f581a70bde138498d91f900a62f5a0d2cc1517ee23bc5598bff16a62f9458585f3034e0ad48fc854f0d99042e0dc810b183e0b540d28e8a85cf476459c41a585c60042085c10b002600440dc82d505c60ca40d284592342181c3b186f50ae60b9c1b5836d0522170c2cb8e3911ee069c5f642e7a342181c3ad86db168e29d45668b5b09c24a0419c8b3d05cb09040a18c8c834b042c00981b906561604418410b802600440dc82d505c64684194832b135e042c22c86071c8a1d6471a81a51f460f5c0d38be6834b2d145aa876b1c724a94274859722962cea085c013002206e416a82e306520cac418810b0af606945838bf91d8623aa171cd2d0b5238fc4b490110a890b5600882e501ca0b940dc801306520cac41882e7068a0b542ba8dd485bf344c16f81a712f90b5616a82e308e64d4a1a2c013065645ec173c2e705ca46840dc8013065620c419486070eb21d8c37a858112ee307c4d7836d05ff2b2c95d8b5485cf06e4009832b10620ca4173801306563802173c977183e26bc7d1836e85cb00440098329037234b499485a90a5a2efc8a18e3f083e44c430889692022204c17242e392ee2acc5ff931b16a50b7e45a8d1312990b564bb8be515662ffc5a98bb309e24c6a168d26b23f21bbc2cb86db210a4b42008cc8100210b3e2d08e9c83372b4c15a8a7a80a713a42cb914a8023014c77a801080a7014c0088013065206e41db84a5096e401424181c30a0a11c408a836502ae066a166ce3f0acd022e778936280a7004c0dc82db00220cac25b8f508023004c195820f00260ca404580110456014a15dc34504f5014e02990c30a5a128c830848280a7412416d848120d10046008834700260aec644805303e207f4167927107050aee079801080a73cec17240118116014c00883450a2d014e029852d01160b34009832b037200440fb834525560d944188c150902128c172847d0a2a176478b85650ad63b5c113907b26b6162499c401180a6120479d8053002606e41958329059a14b415d847d002240441ea8fc1093643e2008c1b900220aa411c40118a5a38fc008858e857731cc4ae8b27172e2a240cf839709c6165c8388b7680a7022c009832b0372128c418805305a20b6c28b82ba859b004c195808b09460ca4166840880a714b424185d708de464410c8223239e0d1471f90b907be163c7b98053084a2c8a166c5830b022ec215dd1eb0a5a2c8c23f8f5705fe16320a0cbc111fa03ec560408b80260cac045820e825f0b9c42b408b80260cac194808b059a47ac265408b80260cac0dc8f508027004c25f808a820b20941f080251589004e04584c10976022c076801309520b5430882bb020a06e41a38f3b05c608bc2e0859703e20dc41a2863f1b7a20c41e191f1022e0d948f480b10276338c23a85051e4e0c9c67e8d7d20ea3342082c08b01da47c480e8f3b05c647a4082812f030e0332082c1050281075e0aa80cc8117075c1db82bb011636f40eb839f0372004c1b2834723e20b7c73f84b921860f840e186ab1a2a3b5480981f123d2338c24f85871d5221240c78cb28b0f0d9425c81c30baa17642fc847d23e2161c991819307862144211859290a33ca423a88c68b0f063c65988530aea214224fc1c31e56063c0cb86851966396c58e842319090b7e0eb82bb01160f0c8f8839f00260d141a3861105be128c22d8603203a495c2f085bf0b0e244a16fc1b900260aec0458dbd1062075c1e191f1073e0d941a381c32186495c67184cb093e0b7c2ba858111e9127e79588bb093e108c2c38fd69c0316048bd4dbd83fe15042ee82e29a2b474c17149bd9f8a231a45dcf2b031e065c6424395872a0b8a26fce7f0bae120a1c3c38718ba0fd4705438787f60fb462f41d786e2022e240801305ba0e7c07a808b096e12e4251860325ba01cc170847f03ad022e009834701ea0d1415d82dd0116038c1cf80e525ba01cc715823f070e005c219439f85aa0edc1b88013068a0aec16a834701ea022c8f242d580260d145df82bb85aa0edc15d42d585aa0e7c0f881fd21710e7e26f82d58372004c1a282bb05ba0d1c4de859485a70e7c01342bb857607fc16a82d30972083a15dc2d309720aea1d0c3a1004d0aee45d82d50576120417142bb80260d142ee82bb067d22ee16a84df01ea038c5c2820e8d0b063c0cb90b689bf46cc1714371a03a120a16acc8105a6004c0dc8dbd06ca0d1441882d50946407424183711176137c7ab84231c01126e2c0857f0935137e296926686e33d2416ac013068a0b4c16a82dd097603d41b88219097606e415492ad04690dc62968e2f06e209342c7437180224b72169c01306e207c416981fd03fe0b740dc8365068e47c48f48ce3041e129c23a850503fe25fc3428df088eb107c26f42d385a607f40f883450c22451423a852d24b2107c2828f57037207fc41881fd03e20b741b283472172108c45d8d15064e25fc2c08e889a2b385c1f88e129177307c2c08c1486e33d247cd8f37002606e41b2834701da0dc407a81c325fa01cc6718d15117612041b2845f1f313e6e79b8371094e)) (q (ReplayFast.packedGroup 6 0x28420a2c57d083e1b6490a8a13028a29647d3848f8dc6165c24746d9883e3d12350c9f913ee16a4296856920e245ca0aac9051222240c480890f05c60d3c2b489151212173c4864145942628140fb81451ec1014e88480530e85012e22d8627083e184c730842f009609a464681550abd03962be858101ca14dc3508f4b0db11a8631482a51d8e057a072c6a10afa14dc2c080e50db331e407640e58c52057c82380e48d43160429b86a08d7344ac27284e112391a8625b815e8d2f13c44b041ff8c4e40a40ff93290b5214b4110921c8cc301347ae80f68ca30abc74a4587925a0bca036c06d1a59151651485cf147d13fe3ad87630d861b6c37a8f1c891f1dd488444798a5a494222ec01114a90f5e2b9857d26a23b248a789e2874327ac8a78abe873f181434b858117a90aee25482ba872b004496743718bea123a195d1f126450c4e0708c7e8587004416142dd80224cd216dc05721190b660088f2c81af0d9c06b42bb89821942122c187216d069622381a483ff11744ee41fda00a3b2c26541f181e23c020dcc1b525c905160a28a38821b37ac6f783f318a103d6142875e81c717840ef8e2e80db09049bd40139f1a4142008c01100da004c0718c930021038e008810d002617ec15c86e90656038c07a9275042e1204122410d802600442fd832b1d06184430740ed9d4613942708970819311e420d92368027004c41f80108027004c07a80e301da004430082b9062613fa009c0ed0022180415c83131fd6004c84881f101920e52076c0110dd206e40728313021a038c07a80ed065207c41cf410d80220c4c7f581f103fa0b6416d810d097645ea086c01106263fac0f881fd0dd206e407282b90652132c0ff810d07410a4e9428b9683ff08841ed41b983fe004418980f5037207c416e82931d6e40b2149c2db05a6320410741b983fe004418986e903720aec75b8292857707fc16d82bb05a712dc8bd42bb802203b418986e903720aea0ffc01106263fac0ff8fd306e10916169837a82230894182401380263fac0fe81f10c020ae4122811107ae3fda27fce1f24ea178410b8e2e893f30cc5ff449b842e0cfa23ac727181d0f5e23c83248743375c066819106090e7e10b92dc8653387c1d043258322066426e42db80320042064c0c9248d0b66236832508ea009a15dd2ad0b290a4e4a08217171d032625280c883ef3d841728e2c83372d5c2be8577169d042e302858105750046640819b002245bc085419b8372066c008810b00260cac60a8c1f1d1a3a2a0cdc10b002245bc0fb819b0022042c009832b05b22ffc149801306520cac47e899315822c640088e8d180a17cc290819f06da254c3778143028a32445ef84611fc90b66085801105260e7c0cd8013065607dc008810b05b229a4493819f094647ec3f591f885b30e7c0cd801303ee004408581b906ca0cac1eb849b11fe3fcc16c82db056a127c0ce8d1709d21d0c734876f0eea046436d86f5233233aa24fc5ef12a64c6c8fc84d109d2165c8a5897289370ad42f78507033e0db44a9931b23f21b3437786f1028a111c36d86d12502365427e87310d42153c38543d79276067c98d839709d2165c271914b15f10e7e08580110526004c194832b03ee066c08581b906ca00447f982db1146224442b84e311ba3a3447a87db1d6e12dc9b988d107c620c40b283cf19f107de008810b0c4e4aac008810b0526066c00983291d1a07dc6d0839f09360f5c2b9898c89370f5c4c3439f91e215cc47b41f78022042c0dc8e8d23420a4c0cd801306520cac0fb849b0cc2127c1cf819f0ae6248a1cfd1f90b020e7a24fcaaf1242067c8fc857b073d126e008810b2472066a239c291231107de0fb8a630ae629920fbc1f708e63e8c0cf8573126d11ce49a83d7833e3e8a0fbc89d0ae6227a0cdc10b00220a4c0cd81b900260cac4a68ad116c229e419488b50216138c5a087db26ee2cd20cdc10b002206e40cd8b5522de3a342b98b5a8337004408586272556004408581b91d1a066c539857314e9066e0dc80130022042c19482931d1a066c0fb911d08820ce41eb84730ae62522239c1b900260ca4008810b1d1a066c0fb911d0672050c94082410882051464684a316550f5e0a18b2f09fe44ba1cfc59705771b5c41841f7915e15cc458419b959615cc566410b8372004408581f705460aec0cd834501123fe20cdc011021630dc120824f00260cac0dc85ad03360e7c5f98b03155620d45a588370bde38b477886dd0dc61b6c36887750dde4acc73b910906da0a3422384f4873f066c008810b186e09040dc839f07ae2c149bd8aac87af06e4008810b186e09040cd839f049e16b43b58e391cfa111c3ad87630db61bd41b6836b01560a0c14e86b907ae4dec19d87d51e450f5e53087e30fca1fa21cfcb4d159229c42f1928106df3edc36e419b80260cac0cd8011021630dc12082a303ee0aec0dc832906de0e7c58c88fd1582069c36c8e2c873f02247b7839f034e0db437786ed0db638d4940833b190613845508a970286408a1cfc8571122437c6b7436f94f22d8456885ef25021b8c3ba92a50c3618640298b408337042c0088c37054607dc15d801303720ca4120808903360dbc42c8fa309ca24a21b7c76b1c7239f427485970ec6452c37a836d034e068c427419b86de066c5698a7b1cd6) (ReplayFast.packedGroup 6 0x38246ff85551bf106e60dc831906c60c2a0dcc36902aa0d8c18c81b906320df403782171c5e06340c384dd063a280a0aac369063205542ff821b26fa066c150823b077e08120aac155048a0da41b18319054e0fa418281890d0a065c2d583b70a56101c2948c591af236e47048dff014a18ba0aac1d7048a0a8471f815501e20384153919482ab0c7400c831902aa1d52110d34710d5075e1b4831903ae0d0c0da817f1c7a3b820ebc24504420c7418c8a030d0a0ec423682c103ad1a5e2eb86b8848b0d8c18c81b9063a0df41228a0286d30d8c1b4456f8042006c1024369878a0c642c2831d0ade1a5c10d83691a864a523f2cdb3088636e234bc31922aa0df22b7c1bb078b0c742654285a10e0f144bf41c983920a1467043c589de1a5a13ac1ef04e90dee2ff856e83e30b040f8433f8bf6188c30742dd8c463a5a0f9c375078207cc293833e8577459c7de80db24d24b7c7bf4201a2ce0a9c31485c703fb149c97740eb88da0f0426581f3200a0aec0fe80eb06f5037629383c101ba07cc1008e2f21720b74765437b88360dea1b9c69f004e0dcc1e2806886eb17fc10d83750e8e3dfa3f1ca0f034e21e23eacb9f11791f162fd903b2102149410d90531cf60e441b9475f8bf6066c36c8731840a4bdc8ae47278bfe49d2385c7751ddd1ba62ff8d2d1c7e4baa1bac36302260c12080c6bb020103261ba8685019111e6909861a848b0634122447781e21f1424140c9876e032410b845d86c60c121bacb71099507761a1836313c1055622e853702aa11ac0ee8c6122f5077625283431f9a083a0e8c2bf042e07440ee905482ab1bb41a184cb0c260dd40aa85d7033638ba0aac3430c2611747e684cb06ea0edc24180e11c3e0554013821708ed05560aa91fc88ef0d0c7e68c79218211dc1938363060a03e423c857117ad11e62708bab17d6118c8a343758686007c88f80f123ae2bac2eb837503120c2222ec45d09463d2c10d85ff0a5a49d415f8e7b06521a7c1df929488bb086c2ff92750bbe474422e86e908f2447c376cc7922f51ba629683dd083a0ecc1d1445d88ba132a36cc5fb0d73177c93a40c9a00a11b488f80e10192009a12fc5fb229a086c296928924ea3c6412f91e70816101c92a88930475097e10d852d0ace49d42ef9289252a3d5c00f91271ee64b747e1825e8d431074826445da3ce17fc0cd83bf1c5e009c22e8ee0877f086c2ff806f077e49d411d85df22b9117616080bd08b9194652b857114a5191e4e281e91445179e0f489d88943107c893429385263012247c76705b1122e2cb8e9088ef2fcc2708bde88bb086c8a843b1a00a132c1df83b10822417401343d9809a08120f8c4771f8d020e04181f0862706ec97242dd8766107480d421d94fe0ecc20e82670861066e15f821724e905160cd8537028a116416e418581d206120a2c1450336022c1519039248a16242e141458336051422c8312836f107410e41458336022c29b81450c4e15cc3a689dd0b2e06dc27486471b4e279c8a7845c828b00440cd81f70c0a14dc2c0857302be12fc2528c7906660f642968d2d0b5205148088e3f081608ea1ecc50506ca309c2508df080d73c8403543d78d861b6c08543d5810a439a1d0c24b2441066e0cd83138a6e0b762c0815e857b08140e78f4e833712dc0cd8605011607dc1d0419b98f207dc29b8605011600441eb819b066616040af857d094a179c30382a90eb61b0c16e81e100220af45028a391426290c8058a5885bb0edc29682dd047e086403790b90816038418983af883a009a1d0c62d1c850af632882c683ef004407241a9883a0ebc29991bc81cb022c1a18e4b0b02022c29b80e502be022487583b7209a42cc20e90e081cb03943148e41011503962c0853702be066c2be92170c0e1d6439084a518f2039443e8a4313f228b47328a3881cb485c30387590e420e84072914f1f95066e2c08537097e057a0aac3d91a01051615e858e8217395c6c892c081cb21a44d289d51c8e2732045c0110116042c0a285e90b0214dc0af80e50afa05540cd852d03ee06a41ea848b09c62f72245c5730ab50f562be848a835314b41ea834f20ce06a425f88fa87ab2c5c87f84bf114107de5678b5f09c60d7459f907107aa165c12091048337039404581450ae615f429b819b1806156c587408b828a160429b815f01ca11640fb85a90a5a34b42b485c320e20904148808b26bd07de07285810a6e057c0aa81450ae607dc36c84b7091e1a845ec8fe317d91a862b984e322c62f12247caf509c22bfa0fbc57309c61b6459e41458b0214dc0af85730afa051435041558216051415685e90b0214dc0af857d01ca36140aa8989132224e44a5852d035225c4252937112cd06a60fb848f20e105562b9857d08b21b6425b81550b5234b417185c304820a444a18ef1127a215482c4155931a25bc49b8949035225e20a2c5810a6e057c2b9857d01ca05140aa8a77157e299c1a99067111e12cc54a85cf098a2aa20aac5810a6e057c7a2841f096e1ae20a2c919122e24a449289230b5214b42b49071123e402c48e410b81ca15f42c085730a6e057c3508155028a40242c0853702be05142b9845902161ba437685a91a5a0b542e18241144a0a447789059140d1bb62718a368dd34724506410b8b0214dc0af8573021615a42cb8a55201e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x462480a483f894e27dc52a8a1110f628ac1ab80fb05de19143ba8eef07b6290235cc6b9143a15c450d46b98afe15e452445459496151435c4651941a290c14c89988a8b15fc2ba8a508a83194452641d9942221ec0d38a40838300440e08a5504460762259c2231f7907667de8e628383004430280e5044e088c7de8019066638ec0e089f71492160450e84c522c629020e0c0111f7a38ec00c93510ae615ec4fa8a1b06ae3b342598544803b007498c40e58632087c0ec82230a820cbc18c8223107e004407286512236070241fc32f00222934008831903ee292411393510af618a47638a1a8383004441f81f71f7a0704524483f802216be5298a211f7a15d4526437587920dd41148c4086eb153462d43738b5e114215dc1bd065a0d0c0cc858524960e0206ec4cd0a09036e96983bd002203740dc80db06e6004406e81b901b600740128fc881bb0c6415d837501b91cbe26a872e906b0044418c4bb1027128c0dc480981e238ba403c1e119490a5635c8b930032057c7de81e1150e17a4303875b0d86411414a47e9894607f23b6ce6f1cad1d7e25481fc8d731ae426088c08d730a5435c8adc8eab17bc17892331ced1cf61568357238d1ae625c8b7f055e2e5435c84a7150e07f436cc35d27191ae625c8b7f172a0c7459281a70cef173430fc4a703f917369628c82852b004450f41fd8cee187c58d85cd16ce0a5431486d9054e171c8b381fc852b187c58d86b9247a2dac5b682950aee2da235cc951052a2da45b586b90aee2db235cc4b90d711b662e692d316cd187e30f8b6e8d7313945b246799fba44f42118f7e8c3f2b5414a91b7055e0d4c30f8ce50c3207843b787750db61bd4295923f1dfe2544120829104a209cc4dd461f8b9a2d9c2cb852725a2090491581e10a81173614a8b6916de46dc56a85cd0ae62db42b88b6b0c42187c0f48ce508e60bf230fc29516d215c45b589bb052a2da45b78ad50b9a15cc5b6914d18f629f42cb8841221207843b787750db61bd42959135069225422e6c29516d22c6c2e6857316d9173614a8b690b9a15c45b545cd8b9a07a433c45cd8c3e2b541578eed0d821b142e64679937619961978d068b9b0a545b791b7065e0a9c8a6873d0b9a29f41a68e932415187e56a82af052a2dbc8db8b690a420d044dd81e90ae23bb45b586c11c6a3b6431c8461229a3fd453e859706ba3ba430f814309a613a426e8b628b9b46ec09d8d6a852b1ae414a91d116350a5635c918d052a29f40088664852b19e45b5918d16de2d9c2e685970a92202440382950cef004450a4295a2121dd437a87710da21dbc361835710820ab47368fef06d60db40f281eb1cbe3bcc90380b3052a19cc33b86308d73463433c8b6b16ce15f45b646798b521732332c321067e130405845cd8cca2dac9948f570b9a44ec211903a8b9b17345b68b67028a19941088b6a8ccb17345b686650afa2d9a332d1930022285453e82ad0cca1d6c3619139058d19962e68b6d1cfa2dba317c52d26523d5c87d45cd8a5a43ec7ab8fa68b2b440c87e456393de07a44ce455582ee0d2a295c6f50d961b8c78e4203972e2c9c1a98ade83eb080c0fa8026800f001c032452989e2364a24dc5d50bba4a4c948448fa026170222ec05b00f610f4769442196f6069c59040d7822e4c3406b81a1168d0f764bd81a1221a2d221eccb511306068c5f143a387660e8c1ee8a30878b00640a241f383e60fb41fd8c2c839f073c0088204877f07a47bd43b198960f7a1b4c4b720910c4e28c8b1c8617115c332425f861e09ec2de845e846b0fac64741f98ce21c0424484432516428a0f9cd7f07ea30aa0ebc3fd07e2317a094cce9185e046c68240c182020f8a058c4cb04be030405892ad2092132c2fd83630c1d02c606084cb0bf602c40eb812900821aec97341d789961b64061d0c3090503060dc80b10996453406080c301e2038411e84210475030e061834925aa467c18240c3a29a1d7c06140c1837202c426585fb01821aec0eb823b03de39747f641d78bf6066c8a683d901870aa411a40c18162132c36c85fb0336350c3b3802724aa3b9c06140b18162453426540b183e6132c2fd82170c1e184406080b10452089482f40c1818203c4070845f0725030604483628163086c0dc81d70902117c6a183e30386132c2fd82e9163a10cc02380f7016202f4060929118f206641898de518b237e46908e250b99075e10d8d4307c606e40e1821718f21414189897706162c741b481f903ae42e21b4c21b0386085c63c850506260da4717847d1f150da61f18b1d12ee070c3b3848303af495421481d7186a15d4986430b838614141898de518b233dc08f867883e7132c2fd860f061641240f992ad06c71844904927a83e70c2c956830b2092487c10d84cb1a8606e41859049044a08a42fd8045081e11f492a842f014217842c581f2862714a46bc41f38386075c61a81f312ee4c342b8857512b50c2e265821703720c2c1ec8594861717ec10d81b90b2a123c2ed849a848b41f408e83ef1a3907ce6b48d571ac232c413e876c83af06442b141b982aa0ef418c8155078a3d2c0dc82a703e506e61e283190625055603784b706d101be1b4815500de0c640dc91e70436495439341b986d2055418c81b9054e08a422e822f07d21a140cb85ab076e102c2948db91b36) (ReplayFast.packedGroup 6 0x1747278d5a80cf0174021c1891ab501061fb8cb7008230f401b805d1ab6031c0ea904b0c96195c27290ce808332dc03380430082361c676853b006e073c02e8d5b0cb2433c0b081c684cf0624686406780ba356c03380c7196e08bc6c3853b006e073c05186590e3621a486741cf8dfa0eb2033ccb71b5a019c11b41c7830e34d2033c5b5014601746ad806708a2031e21c8081831a36e2033c03701461c6c38c86fd0cae020412782531b56073c29b83ac80bb045c02e8c3d00ce343408c8ced04fe01f40208e9b1b6636c46db838b07d6004405680c71a6a0ae40338d0d022e0464676805d187a010403e8db11d3636dc13f8db307160fac00880ad018e34d421b8057038e019c6868117023233b402e8c3d00fa36c474d8db704fe36cc1c583eb015a10dc1178d8721621bf438d850f089d071e03b8dad046e16d4879827d04ce36aa063c0bf01ee05640b781c680cf063c02e8c3d022e019c05ec0bd018e01f424140bd80fa36c469a8ced016a056c03b819d032e36e405e83e90826102c6db8db30fca02b4286805b117232dc01f8011094a04540dc81950d2e36bc22a8e4d1b5a36ac117826326aa361c5c282a924ca14ec87887ec817b065c6dc8ced00fa36c401d8d3502b606747e19049196e05f404f84b31b6a361c0cb8db10a7602f47ab8db307da01a44ab40bd8076121424e8db30fca0e2c1f683ab1ee101f6208804525ba08bc9054067832e36e485b80bd022e017461e804100e6129408a84bd096e0064193405d833a045c02e811f192a33b405e884f1b7201f4033849d1f1e063c3938d351e6a3ed41f28db11b6a101c26a87491b6d019e08f806719d90ae64478cb680cf01742408db1206a019a0e3c65f196d019e6d98031014a044c325806682271a648fb407d80ba06744278db9023e33b464a80a5022e177c2ec85dd022632dc01583a305d20c0415f82b91b5e12046d88585038e36cc3f2807d0297063c69a407d805636e4052815d096636d46d7802b1b72015419a807d1b560a1c0a5407d80ea09342c4824f1b7601f4147869c838f02f424e818f1a6a05742598db507323ed46f185671b0e16240e38daa8b0b12046d8802b00ba0fa481a849d1eae0f7c0c78db50d7634d40ac84b28747044c65b805d033a213c08f8ced192a02f408b92fd1f1e12146d987e510a20cd642a81a987163ce41e841138bba01740ce884f023e33b464a80bd014a015408b8195031e34d408992fd1f1e06a472e8fe9090212942539035081106a63f28db3090a01dc6d780470bba177c0ac817b0c7a076c0138389066a0f447688ed305020a3c6d68dbb04c63e0c7c2923d0b0a16240d483a30b5518f66d98dab1c9a342c00a8ed107a20cd68d584292069044e0c78d3500ee06546d780471b7202f417482bf0572495408980f7071205647998481117636ac143833502962b8c26a8db5073236cc3f290350c79052e19a80770dce0cd403b814b1f663ad497448bba222093245ccef7219d22ce6d68d5b1b5e0df4798489398fa34d22d7cc3d023616ba448c4351b69223e0ae865e90d31394227437388760dca42ac4811b61099e133901090a704c46864851890240d2427c197192920fe3268fa88b5f1204676430b81120c2a2c8c41f06ba16bc2cb914b0b2213a41208e771dfa4a0241ad15b08e62102409c5f306ae166482b47dba2723a1a3a7c18304823eea19ece570d823b641578349244246041208291067a43d40a1819d1ed11ae61a7831888f7054c23d8fe48d4317ec916462b86a60c622d7c5ef06ba18643b786db25020b9477443dd83c23ef21dac1e107430a648ad431b87ba22ca06bc0d717d107d689080e10636149c87281f50742009a18dc3b50d4103260648b1086330c640678e570d821b0c76c86ef25063d9a18cc0890692206c0c1819d20d5032660285af01922d64162862b05221ae4776922b0d961b0c12086ef06362fac18c903913ca0a641ed8c008d730b1435c874f24224a7c5fb474f917218aa35cc2c5063118ae16280c916b20d4c1b582fd0dde1b0c36d8e571ece033c12081e106324884908909517ed0c6e0648b590eea320c5dc83531cea12a447a431981922d641a98a531316419c29588f50eea12a423c84bb1e1907761a9808903ba1bbc36186db1cae441c96041dda4d63bfc0ce82911ed246040a18f1e81d718a472140c981d6262c40980c917ae03ac41f40c98fb62c440088a5301d6032455c8bb903ba12ec47a41dd9316409c36086c51b2a0d7460240eb8a722fac2708c7917ad032606481dd0c5218ac5f5831909c22f5c25f84a901d6083a18ccb110d7203240738a53037a0a843a792e302860d348f68eda83bb1ae4064831b03b9032641a8beb0d7213845eb831901911ae600886b8907f138c4c546b994a6262c35c88f50976204e2728bea8d73262c162811709ca204c5f545af8022294a2a2cc15028a307a259c38d1886477c03f41c18bb617740664109948615c451f40e58022042407281c1044612cc2a38540896712f4072410981ca08ac22c8f45076e129408440e58382088c00885af01ca089c111801106620c8441f84b30d72151241fc20700223ef431084a7107e288c5048a1d13de21d40fe835701f60bbc3228775109d20fe31084a7107e15d45278a0f10f227d45148357079e03ec83f8771109f)) (q (ReplayFast.packedGroup 6 0x49dc33981870cae044e84d8d5a80ff30f41f48f57090a0034676802d008234d421184271b6e071c65b80a31a1a0584089807e82bb003467681630066010468680b30ed205720bdc621205d05760068ced0cb2426a0abc00d19da108c212811b1b6232dc32c865b0cea1a4c0ae8d3502ae063c6848d0d090a481a0aec00d19da010405a8de109c22e320abc1931b66003467680411b72027c93b809c823700346768425213632da04fc489013b063c686405d89aa1ac2018c48910a500be0068ced008206340c98d5b1a6a056c0d6402b884636da006c85500ba073c61e802f196e00ac04e8041001a36dc28c85131ab636e40188db5087e0e3408d8d35013e0574389409f817e36d404f8417099a055a0aec64d1ef1046e0ae84b280630174018811b02f5003608d803100ba073c61e800d087210d46dc933d1b6905ee2518f56825b0e6c627402f80ba027c0e78c3d00823a640968d87005e05ec6db85190a26109428b8d5b1b7236d41378269014a10fc03d8dad1b5609f4788417b80ba00c422484b7094605d62408d8e825b017404f8e99039e30f4138812d0a2e36e46db8439001a2152018c05d039e30f42838db3006236dc8d584370152113c053871a825b14547b1403190aa017428c8d5b0a2636e40e78c3d014a1f9408d8db300b6141c02083ef00620194324864f0c9a07e43498d0d231604b40ca87811b5e3b4c1ac88c4823712dc02e400d80ba141c020800d1a51027e02084811b6205ec6db809f196e05d46ad805d0a0e056405681ad0d2219346948c3d0d2a1c7c13f811b269a36ca0bdc09f196e05ec28b805c83ab109c448844e813f027c42a41c7893a46aa04fc05d038e028c04e809f1b6e30f46ad84570269071e01b805d02b2141c02081cf187a3e246db8519038d073e25b8b86838f3db46ad41c59d6602743ab41778062015c02080a503563c3c324867f0e1e06646d7835103263ffc69a41398e0219c41e8801501fd04de056804100563e1a035c0ad008201aa089cfab262d029e61e80411d41017602e8db70082120423f8db1026e12fc25284bd027230f413f8db3038e072c0e28c4102ee10cc05382371f263e0a053c05d1b6e11fc2408db1026e129409c8c3d04fe36cc25f81cb038a010425e81c702ee152404c8113014d072e1c587031da21a6438d90b11b0e08bc6d680af0b6a08d20bbc177269223ba0e3d29f21b645aa0bbc57316e904e608d8041015200c4694864b0ca61a6438f91f7074e0eb46d98389071a36d47da83730a7636ec6c385570aba378a09bc05d1b6e12046d8811b008204dc2548139187a00c4694864b0d3247dc1d38db3071a3d5c6da413780ba36dc2408db1023601049568c3d006234a4324864b0ce21a648fb83a71b6600541c68db51eae121424e80ff1a19046e1f583f91b6609fc61e4113809a11fc02086851a1a12246dc818d033236bc182860305b2419417d40a7808214144638db880bb01740208e9b090230f46d880310236044c09b8db3206a47dc37f86531d66019465b80a71f2e36b209bc47f080e117c30981770386062c077837f1a86394c1f093151a59044e6d88e9b187a044c6ad405d80ba046e09b811a80bb017408dc11b1ab506a64668bf511a1046e74d8481187a36c4089c3fb014a044c018804100ca192432586710d3247dc1d38db3071200541ef8485093a3c946864113806201041f4840700ca36cc089864a80bb010402e83e9076e36c40c48d0d0826101c61e8db3006247dc37c806783f2020202ed2ad0c2241e422f404180ce32dc0e58c3d008236dc02e8d5b031a06246dc8d0d02360fa4203840d1b661f946d884890351046e0e58c3d00ba356c08b80411b6e14640e3818b0386019c65b845f06fe0ddc6d6811b062a3afc1298d87202236aa08dc05d1ab6045c0208db70a32071c0e181cb187a0624686811b19da0ddc6d684811b6220fc32c41c782b201746ad80411b6e14640338cb7039630f4015809d038e05dc83c81cf07d240320e7c04108be36da0e3c05d1ab6072c0e38c3c839701046db805d1ab6045c20784131d36146484980c78a32137c22f406780ce30f402a80411b6e10a46d8805d1ab6045c0c3818d0316062469a8db91b5e343403b811b19da3e5c6d68425014e0a046da838d087e198c6214067808236dc08b90ba8083019c020811706d2073c6d9805d1ab60624686818d1b72122422491ab096e1fa2033c067039e36cc02d804100ba356c08b81c3030e06340c583671a6a36e46d78077018e18fc7be824f1d3e36b2063c1cf1b6601746ad811700ce0624686818d1b7212240c38d3500ee062c6d781c3086e016c0208449187a46ac054811b19da3ae41bb837f1b5a34cc1408dbb1da616ac768820c80cf010402e8d5b02ea33b40638117039e36cc02d804100ba356c0ba8ced00ce343403e8db1071605ac69a807720920fa405a803b02f20564917818b1b7236bc24480990e061c1c34086990c62074c7ff81491eea42c41d48523056e3d7c26981cb05da174a0e7c041022e073c2059048839f010402e8d5b03aa33b475c824f187a073c6d88031015201540c68db90872061c0c58d351b5e01dc1318dad0502199a131c263050e1cb20eac05d1ab6031e0638c3c839f01746ad8481038f33b4063c11b04cd01060208db100ce34342d780411b62) (ReplayFast.packedGroup 6 0x36c401d80051b6a01040318d0d00ce30f403e807f1b6640d409b407f893a0fec0fe407d801a33b401f8db1007600146da802b087e01041f480650c921c047b884071b65019e20980631a1a0034676807f00c634340358dad00fa36ec147806680fb00146da802b087e00346768017031e141c69a815b0e5d01ae1408067832a36ba031c0051b6a00fc6d8838d001a33b4015843f240e19cc3888005083236d201fc06b189a00fc0a54045893a4c4a01fcc3d001a33b40028db500c600ae6dc802b1b6600fc02283f11b6d011601f8db9005636cc02283ed1b6101166dc803f005636cc2148cb7008a044c03e404587ea30f201fc041001a33b46dc803f187a00b405280650c9219fc33880051b6a00ac6d9843d00b601ec0228d0d016603f43878193033234d46d7835b1ea901160cb8db8807f0034676803f02b6011201fc099006632dc6db80ad007e019c0158db3033a011403e8131001a33b468680b3000a36d421e805b014606646d788b31c9a4d546d540a3828600340bf8343033236bc1828c4680670034676816300650266033807d026201ae214815d196d019e01f80051b6a00ac6d9838f087a02641e980a3015e019c05280ab1b5a005c1ba4067800a36d40158db3087a0e3c03380a300d61a3c339800d19da016c03d80411d62065c68680b301fa06640c98daf1a6a0d5476f40af800a36d40158db3087a0e3c03380a300d61c6404c83d300b601ec6db80ad25f23ac42d685490b3616ac6dd40a3800a144c215409980ce00146da802b1b660e3c21e87031da21c6c03585070a26445c6db406b8e2200146da80dd082d019e0158db3000a36d4006806b19d900fe033803e80d7121424c92d7017a3432033c3e9000a36d40158db3087a016c03d800d19da010420684111b6e30f4056802d00ca029c32486830ce206646d78d111a16064c0cb8d351a1a02d40ad8f5503563bc407e403f87d200146da802b1b6610f403d800d19da36c401f8413187a064c0cb8d351a1a056c0bb403f805636c41f48db3082a00fc022c1931a6900fe0028db51b6e0034676803b087a0104022803f1b0e14ec781404582b602b438e86930a1e06b201fc0051b6a1c241178dac805700146da800d008243246d8838d002a36dc21a802b081630f469486490dee1062017c92f0a0900ae24b83df073600348648482802b125c20385a6800b00fc0178cb7002a356c0068ced02c600cc0028db1007601040ab802b187900fe00a8d5b005e32dc0068ced02c600cc31b80090ce6195c08d402f884a36dc00a8d5b005e36e42868439015e02b40028db10082028c0ac81b106ce011403386490e2e34a42278453187a0fa42d6803f0c7e4124255830f096a3d42022c4251b6e00546ad802f1b72143421c80991b6602b40228f57089e102c0358c3c805f02646d980151ab610946db80ad001a33b499e849703260fa42058d35187a31f42668f15005d028e00a8d5b015a01046dc80af0a1a06b204cc00d19da00546ad80c71a6a056c03b8099084a36dc02081610332028c6d74161886e016c056850f1d59031e0c98099884a36dc0028db107d610dc00a8d5b015a003467680411b7202bc28681ad089e056c38d8d351da2027c04c40bd9ca2481a057c0051b620104348868d0c9a019c6948c3d015e36cc2058f56815f1a340338045008200146d886910c9a34a461e8ed11b7200546ad800d0132027c01881f900ab02f46864045800a36c41f483eb1eae36ca00ac015196e10940028db1008236dc0228c3d00aa02a46948649031a061c0c58db91a6a36bc21c8f2301470a3c14385891b75011600a8cb7000a36c401f813b00e60fa42058db3071610dc0e5804507a6028c33880410312063468690a31b71028e1c5800d19da00ec37c871721620ea46c38571045e08d40578dac80cf12140028db10e0219c404c80091b650056002800d21220052015d03503890056002800d19da061c69a81610066001c00a83e91eae40d200ac00d000a33b40c38d3502c200cc0038c3d1b6200ec01540078a3204ec20980c7099500160068ced0082109c65b8005002a36cc2118db70066028c0b18d5b1c9e30f48d580070c9206240338d0c805f00346768f5707d200bc0c9818d03321a3c34686951a6a356c6d786570e3e056c08d8f771b6e36ac2c4844f087636ea09cc00d19da06240c788931ab504de9a78064822704c40ae404384ae0a0c2d88ddc806700346768043006501fe05a814a806736dc051800d19da00cc0208ffc808b00346768043816602d40a58d0c805701040e2401588063d5a004c00d19da0104242849d24ee3432002c485008200241f48403082210346d98c3d1b6e3acc21b86490e020f4400a80051a1a04dc0214009890a00346768041001201fc24e8d0d24ee19cc0e986570c9e3acc61e8e4f022500260158009008a30f2004c20d026e00246ad4137801a33b40b18136801312146d9820d014601040068ced0066019421b86490e020f4400a8267000b010400481d3000a428c0408d5a808b109c65b820d1b6610dc242804500e6003467680411c9e04c46ad8d0d213604e432a420d889212140068ced2356109c727807d196e356c098909b1a1a196433a920680ff0fa47ab820d00fe011479e420d87d23d5c2428427196e071c0e7c49d1a19071e0068ced0082))) (q (q (ReplayFast.packedGroup 6 0x2a426091d1017d02a605480ad815e2bf40568afe815f129c05780fc81532bfc5808f9f0af202a458140fd8982226a063c145160502fe253889b14c22b9407d8ac914c22c141a290ff1fde24cc32286d10eea1bc405f910906d616c458040bf95922984582876503d236744d540bd897a2b5c2bc8afe815f2b9425e8ad70c42453475d8a611aca2bfc1e7801113fe02bc3609027253e24ca057c01113fe2b9453086c50e420dc41a680af065e0d12057cae514c203ec08b80bd032e346405f8345018e24cc0c680d51a060e04057834103263a6418640c7817a298457280fb032e34641a280bf0686278205fc625068902f65728a6101f6045c58280bd0c221894564834521fe34640228932817b2b9453080fb022e0b1425e8ad7017a24cc81380d50cf61b24057819d0c864bf424086bb02460f7c12240bd960a2b9405e8af109ee37c469083450686011205ec685216e34641a283431dd502be44d8a6115ca03ec66e8197031e33dc85b8b0509ee2bc2056c575015312f456b40a7980e0d4c5ae40a381464c2c4c040a38aea15e44c1409f95da228c07d8a68813b07840f4854717a1026651d8973204e2a8201dc4bf097a12dc1db80110076239c01e91a2807712fc01d8099077a0f1447640998132129425f8019077a0274045809e813b0ef400c84bf013a34b41e28241111622749bd8311115d02761de80190132129425e84bf208617940d483c5013a181a04fc88b119638cc04ece37113a3be44784099896e12fc1de83c511c100ee25f84b700760ef42be88e081030044019407d89ca213201dc4bf0afa0ef463c912c806700cc43e803b10ea01f443d918d0afe21e203ec03b10ea00cc2bc887c807700cc43e84bd00fa21fa019c03b006612f40408874806721fc01992a310f100ee423803b1e1502462d4862e8103020443f929f006621e2040c3e91b3a2efc94f887910ea15d443d403ba54621e401d80338c0a00ca01ed03d08da401401e8fe4806721fc019887300ff00640fb403390fe0d9c2be857310fa00cc43d407d8b0615dc2be887510f6440443c406b985a046460c406789c62572032c011144101061b281fd14ba0102031c5eb20ad017624792d080ab26c44f683531371011697e91bf217901060eb8e1107ea318a01fc03f14b239f43ac90091c6a11b40208ff11495010688c8a43094612ec43e8a2d122214dc0458a051ab20554509403f80324a7c0a28a4a807b011c05f816f01ed00ee25c887e806721cc108886f1a5a09049bd8870806313dc59d402b869202243a79220803f4d442a040158522165c82b400d86ae415a004d13f0d861bbc2f782ad0d8218e436291ff1082456c3b291cb1cbe40dc1468297090e111c28591da800f37042a88e22800b00240038c3d005600146da8041080e100c6db8db11a52192437b8d3c8013001c61e80151b620fec00f800d19da001c61e802d0056010401e8008803f00ac1ef839b002a0034241401580560e4400a848507bd005601580051b6a0034676801f1b6e4c4c0188d0d085232dc00a8db90012071c3398d350d020172018c0450055007e0038c3d00560ff40fe81cf0082001c61e83fd001a33b401680a900ca19243389276800f001c015801f1ab60014205813b1c9e41242164007803e356c0068e4f2122001a015c01f1ab606246d9801f1ab6343401880051b6a36cc01986730e2239640158db909aa34d400f81871ab500ce686800d19da010493b403189120202015c01f031a356a00fc03f1b6200ec02a8d0d00563cfc01d801f006632dc6d98031235604c48244031800a36d41c7864d1da2007c6db80ad001a33b402091b90062497c61e402b803e00ac6db850d015a003467680410d2206b40ad814a80ab007c0158db70a1a02b40068ced0082015433a8691215101560068ced016600fc6d8803b0056010490390a3090a3c5c6d9403f803e00141d2842a807700ac00f8db70a1a02b40028db5087e003467683e9007e36c401d838d1fa100fe1f4801f006632dc0158db70a1a02b420880a70e36075200fc0051b6a00346768041007e36c401d801f00aa0fa42098407187a36cc05280650c9a117202ac00d19da00fc6d8803b005600146da804100c634d405a815b09aa015406c4063801a33b402080630a0e425c65b806b014a02ac61e8dad0a2e09bc033406b813a018c283801f001a33b401f8db1007600146da802b087e01ec02080b3125a1c140ac8485091236cc1ef80230259018e22f800d19da01040c78d0d016641d465b8063014a02ac61e8dad0b7a0a8c033c1730c7d018e0068ced0166007c0028db5005610fc03d80410e0a1214244807c80ab4264753401f80ce30f40318413090a00c46d983df003e01cc012813100aa34d40ae8191196e36bc1408287051e36b49aa8ddf1b76145c00b405580ce30f40158063082612140188db307be007c03981311a1a02440028db5007e36c41c6800d19da01040ad8f910e2a310a018c02b001a027c244803100a9019e048800d19da00fc6d8803b0056010403583e900ca19242038db303f2019c686406b807e36c41fd803f00c612140068db1005601ac03ec5a71b6501ae020800d19da00ec04880650c9200146da843f07923e940fc85491a1a01ac6d68c410b7616aa033c0051b6a063c96d813880c702440068ced007e) (ReplayFast.packedGroup 6 0x15f406440919dda02b202ec1f90122227425e8009015e227c2bc88a1002200cc8a6805d110102be048918d113902460fc8091114215fc25e8008812307e425380af01220022057c4bd03f102460fc83e90aea024444f405d9f7a07840fc8621015e017445290ed112907e645181f9114215f42c1889d077a0022100c011066507e60fc8899114a228c00c92a3113a15cc2c081f7113e002417d85690b9e02b20fcc1f9254622720fcc8a30ae616042be889f00120b8c45041d79cce07561ee9044839f453444341cb8b2e07120e4c3210022129c25e80b081ff002402480ff0aea219a07fc049095a21842fb886d0bda0f6c3a682910b2e40fc8a6885d001a216a004c009026102be18e8f7f0c660a9c197902b081e1aaa004c1c901fe217c00488a701de00cc46280af052a0c749c28885227e1b0476c88110686225c4248ee909c6050c99b40ff81fe07261e288c281ff002445380af0cca0a52004c01101fe0f1446188c5015e0a543c0877f0066072442f814b117e148400481ca839303fc462824f0392225a0e5d14d1109072601980af052a1e043bf82af06a60bf4776922b0c821b04120827d015638d469688bf059e405207fc3c511860d9c46280af052a1dfc008803303d2079442f8c7b229a225c17d8597110a0abc2f791f901fe415c0558ebd246902be05788c3254615f400a40af815e18940e48e971109072646280af23a222fc07780330ae200547de81e1208a1b0471a90e3112d02be45380af118a004401981c9002a072c2b888be839715244538011006602bc4628357039200547b281cb0bde0ab43bf88970b62210407f9235188a1d520e5c3570bde204c006836b117e165c377852d0b1e1b6c88a889683934b4c42f83b51f7902be45380af10be0a640088033112e231442f88a7038f0bf40f48130815f221400892a3064202bc18784b9016102be190910b015d04b6292812c838b0d748d441b1834e17320a5c5a9029506ae2f491b081070d2404140718a6201c201fc03f14ad06a6354898e82ef17bc16840cb8326032a0b1d38d0ba247ba022c0451a31058635a92d1048238a20aec3dd22b5055e5938299138505265c08b9715be257459381a30b9904c6951801595b2055c5c5814916420d4c098914d150617bc0ae86211022116c00a415d82624534541815d16f500567eb80150b8d05260a4815797120064204414982922a0c5c58591247a4c820a4d14d0263055c54181310291057e25d81548263055c5418131063a2c820adcd9503f9055e174815f1712055c5c58ad906ba0ba40af8b8902622c840778a1b055a056c5c5415d8022286c1568b8b06ae056e25381fd271a0572098c13115b22a0c204815b16f6058c0b081fc82c72dec1b38b8b095222f4210867682c3413c0aec4c11179056e25c840882af12e45bd414980322e22098c13100220522098c019026105265bd8a1b17160a5456c835309ca255c2708b7308da0c6488f89c1053214a40fe847b02771a7c80b413185ba2e2208dc6db1fa903f607e8109826e042452186650261042608480fd826e291407e81f7147e149c86c81308213042409881fb02362902084c5ad026e04248e88a40826f04e45218137148204c40fd813b147d04e609b8a41027203f42ff93290b5214b49c4862121f6379c30782f9092504e609b8a410b5204c40fd8a3f028a31ec5224137826e00645228131229a290c08485790772286209bca47141a04c40568137027229142b992d3147d04e64f99125026205249698138829344243b886d10ede1b6c7b0814306ae17cc09880331f5e47e4513819d20e60c3c7b44139947e15d42648a1881ff44243b786db1ec238b43b886d106ae003495991f905e602ac12380b903921ab435784fb09f219d475a8149033e03fa09bc0ad224a28344f98a470be604c43df87c10b3216842d1854f06ae093c95986cd0da21bc427a8efe826304e40898a43026229042bc8a188227056c50681570a4e04dc50c81311482044c5228a470c4245344f9815d02c20a4484f8e7f0bf2289c1e79359098221da0b0cf7f0846171a0aec15724d23ef20adc20102af04c45208137143215d451f41378226291431084b10262453409b82a7065e171c2098d6a826f044c52284c9006645344f98a27148e28341ab813714664de489280ac826f044c5228a47229a132451389f300664ddc05641318226291409b8131029717dc3109137271104c60988a0d148e04dc2968113148a4bb44f983570bde17dc2b382070ca241641b586f10da20bc483882ab23d6289209bc137147e16a4521813b827215fc50c4139822612f452241378226291409b8a430b5219e209bc113148a3ef40988a0d148e14b44cc8299026e1f144f985ef0272165c00641398a5a17dc16692d0826f17dc11183210ace27cc2cb918e8263044c8e88a44825b17dc3a3854282470c843e2411b822629142bc84bd1431044e0898a41254615cc51f4113a31a0f1451f40fd80322912063c51908bd02b605e80a9077a2bf405680c6817b006458180ad897a02a60568b0301522b5c05e8a6101fa15ec57f40fd80221f6c4ff40bd815a006458140ad8152463405680bd160102b60548621094e3aec6b280ac81532bf40548b030b022b5a05fcebf029a059a054c4c115fa00444ff80a9064202be25380b08153)) (q (ReplayFast.packedGroup 6 0x1ca42cc80de804b020c03a814b0e5238fc126802508b20f842a7854d197107462c4913d012a001c041800f0552020c134819103a2143403a8151030e094c2d98cae83a301d46638ccf0c2a097c40282990f690256041800f02e610943098589227a0aa471f80950c1a18241af87291f6a310204ac4b50129025e3bc877d05321e1204ac4b10c1a412411e4007810616240078265000e05cc0b58425227a184c15480950a1a183470340959ada05441294007801e020c132858900ea001c66d850d030e32d2003c00f000e01d40418265012a12c422f814b0e522094107400780ea020c1328589000e025c2858cb4812f020c003858b0b1238fc03a816d250e334c8388e71031e3ed41314007810609942c48e3f02e605ac212913d0c260aa404b8d6d0a1a18241af87291f6a001a04bc84309e2207204ac5891c7e32ec0b584251abe14346e0400f84ce1624041807700ea01e40078cab1aaa09ac2128d51227a0aa46a385b31086094c40087ef0f3249342f6881c801f099c0418e3f00ee01d40e8800f0552052c3948425193e153c656400f884a003c04b809500ee01d464f8cad19463dac2a785b683a3020c03b81d11aa609ac89e826f055216c46a2426b810609a4310826a83a3099c2c5808304e20744134826b8cf209aa0e8c1d10b7e09ba138c62104d20744137c84304a613c43cc881c83a3143413781d1100a13bc83887f684df1ed483884ef0f59074603a807903a109a603b807500f209c2133c07700f232846a08267084a34fc134826e84e31fe441c80ad0f5e20cc8018fbf04b509be96880830a1209ae03b807500f21fe441c80ad0f5e20bc80186df0d6e096c8638833251a044a134c07700f2183469c426780ee01e46a08ca10106099c2128d3f0c42165c03b807904ca0aa42868d371a56062c69d85b504bd099e2cb8ca1010601dc03c909d1a56099428684251a7d099603b807500f21fe441c80ad0f5e434480185eb0dbe1ca435b814b04b620ca130c07900ee07be1908d3883030c8465e408380f6020c03a80891952063c64d818119b20d24217904d250e3334253825d2626122466a40838112020c6509221029e10740f740df89c220aa041c1810b1202241a4807700ea423c8579287010632ac6568183194e185406780df04c1020e857908f029e020c013426384ba01d41318cd709123272131c61504ba20e4275882a830302241a48193031a060212ac34904a909863f982470f95097e400884306a61fba12ec7f510420d4c3f042558302063485b425389c2209a125c6e30e1508ee3d282378bde49320e8c25b23c64282034c237097201a20ddc4e3105101a60e8823b0f6601d403c87f121961b7c35b90c7107a06ec12e806884773d2c11bc23718f208ec27088288477138411d42479fc2432a11dc4e5247a1e5211bcc79106e004441184a7103201dc03d8109015a432c370872b09ae20e2111c4c10f05083e03a854f0aa2335c2c48cc083a300443e441bb80ea01e486383c1107902162158433010a0eba079c2a701e6116c31481bb06fa066428f40f3854e18a408b80f30446036c683911b0b8e132c107860108d608fc0e887308447045c0798633054e18a42e38d6b041f103c2098e9b212503ce31982a70c52453473f80f30bae171c6b592ad081e120a079d033229a35ac15386290826171a075c4e50f19032e11180fc809b0c3c026865d008e03ac065836481d703cc065c4a5094603ac24080ca81e7120418784a509520134235847700e6129c0238201253e10242a28de907f63142026c4a70099032e22f906e809b032c11b80f302de0384078830f0c26128c316823b06f2083c026423b861e184c065862d046e05a40c890d681970a8c11b80e102de03c4187820f075e08dc0b7830f041e032c02386130c42129425482012652087c90540cb8c520a94065412988ea04a211bc30f2419083e784827a8197061c14d40478022032c15f82c1041e011c0264111964e080c5108b81034e1902027c231022101361d7802709521aec1d9904c808f083c027804d008e128c252825f0865083e235876701960afc16083828197129410791eb0c020c3c235823704aa07c42819271019508de107846b0ecd083e820820f090214cc29a8027009a011c13c858b0861083e07084a3094e31e4501412f85be04ba0e0c30f0c25043616b8008820303ec0044087802228aa00dc6111c860c3c9558087046e006a043c10107bd006e3088e430682070c00d80872656116c1e18481085e09a40c385930abe06240e040878036091c9ba8269085d006e96983410c22390c0e1810d0186006c10083130811006e00d86111c860d040e1808707b6083a043c18b0312126c043410d8036176c1a086111c86070c04383db2252092c1348e2f07861464219408784c20a8c894401b8682184472181c30a5a062c129808704d6006c2eb8471110615ac1ca8229081215141e183868037006c944820104764b64257408784a616241a086111c86062c29681c3021a086400d846f08e238bc0438274821b4a24100920a8037086c16182010812006c28c8f9d0219094e29683410b1e159413282610bae17fc100823f018704d4061410d8a8a0432123c6111c860d047a342458ae215d414a42378682184472182358972070a111ce570159083600880fc815f) (ReplayFast.packedGroup 6 0x3ac07e407580f6067c04b800700ee01d406a81670d16399c81384e5106645343eb4079812e01ec03a807904b61adc37984e526761e0a041ce791dfd01ee00180e7000601a43c8800f0f16001c03a80790f4201ec310879b04b61acc76c808c80f7000c03482c52682003e007800300f620ac27187a080f7020c007807b012e138c411407b8006020c3cb807b0e56037a03dc0070c46003c001879500ee01ec26b81c10f25037e370808c8107003c00184e509c21e52007c003001e1e84007800709ca12e441c400f800601a4041800f0106139406f40e780221e3206fc00301061e3c04686e30eea320c3c980070db61bbc1a98e75096a1dda041c00700d2020c04ac4b90ff1020e0038083097202b2041c00700060d4c0418095012e1e5c8338222812f12e4003409580ee01e480186e30eea48943948007012a188c25692ab0f7a17b42cf90d0812b001c00881088107001c0348083012a025c02580110271025e95587c6812b001c04a84b910650256001809500961e5a04ad06725a60254025882e812b001c111824f000e130c26080fe811b000c034807700f21e3c8018790810718843118832801f13943c84007800e000c3cf84e5106e2114251881f0bda11b4034880300ee01e47ec87f109d24932003c00303761e7a001c0030fe201a4001880300221f2400387b300ee01e4865824721de1b6c06781e10dde4522003c00300ee01e400887c90fe243bc0f081e91f7a20f2001c0690972000c190800f0006001c03b807b00ea33246a5817302de306c04b400f8006001c041800f064201dc03d80751992352c0c88ded06a60742007c0030bf6001c041807b00f202b4007834d0642371c71f8181060d003e03b807b011a353c6a5818b0646003c698408d832201ec03a8ccd1bda05ac1918d7b001f069c02e4003800e020c03b807b00ea0d9400780030f4e1fcc3e683571a9e33340b988110fde0a641548dda8007020c003800f06ca01dc03d807500f2000c3da87dd069e0ce46a78ccd0dbe05cc35b825b1022210a001c007001e0d9403b807b00ea0d4c6a78ccd02de05ac67d8d7b0006064c70a400380ee01e480186e30eea13a400187d709c2320c3e98fa10fa1000e03b807920061b74368835302b217bc15a808d0006142c2c3400f80ee1f7c40287f90f9e0d7477486e30eea138473b8ef90fee13a47d087f4800f01dc00384e9012a003c06f87df0f9e3ba477e8ee481bf00440078095000e13a403b807901be1ee411b87b681bf020c00384e9012a003c06f8365032601dc07380ad0f9a0d5c98d8d49034e0cc43bd40e780ee01e492690ef0bd617bc0f081e90e5242043ec40df80ee01e411d87a6801f025400384e9010601dc0088097001e1e9c3d180df26ad025e04187a90fbe1eec03b8079048e43bc0f480cf03c242543fe400f8106003c8a68268801f0254041800f1c7e039c377876f229a025c3f7829906d646b41a6877b0d4206060ed824c812f0d4c641809681cf01dc03a80790d6a1b6c12d9003229a1fba04ac083001e001c0c98839100a1ed43f9809501ce1bbc36d90cb0f9640441a3831681cf20e403a8079229a210c14c825b235a1acc3c48ed901ce432c3e540958fe61ed4402807700ea01e41b287dd069e0ce465386df0d6e096c4218621213a34bc0d3878900ee0cc46a4400f800e064c03b8079001e20143f9826106ca1f741a78d3a801f001c0c9807700f2003c0f787df00ee01e41b287cf06ba34ea007c007032601dc03c800f04c20d943e683571a75003e03b807906a6066469d4007810601d403c800f000e0254661817303022044134418180f2001c04a800f00ea330c0b58d670106060440281d1034e37443c4820f06c9060603c8007012a003c03a8cc302d6359c0c087df034e1dec10783650f9a0d5c6e8420f8646372a0c0c09500f2001c03b81810bda493410783211b95083e03c820e8303060425387f4841f0d943e7835d1ba106060418095001e01d403c8007198605ac6b380df00ee49341a985eb0e5234b404b40df80ee01e43d787a90f4e1ed40d3924d0ef217b425a87aa812b037c0c08095015a13c425387e0812b025439480070106083c6968268841f037c0c0807700f20cec36d86ef041d025e03b807906761b6c37786df0d6e01d412d926b06d6069c40e84b5012d083e277850b06da107c3fb418180ee01e441c88050fe60cec36d86ef22d9037e003800f0106129c12e818101be07460b9816f03a10606278861504c90256253809481bf1fcc402807500f2064465f834f03021f7204ac549000e003c041807500f23ed404a8265041e2084275882b09b2094c06f8cc084a713ac415880502e605bc0b581d1064a01e46b18dcd034e0f3c3c484c9102d083e03b807909e217ac3f090d10fe9074603a8079100a1ed43f9834f04be1f7204ac5491f6a001c007808300ea01e40e8817302de05ac10782530c2a025440287b50fe6097e60d87cb21961b7c35b825b1022097a129c59700f2358c2128dcf0a1a09aa107c191001d074603a8079198207440c88cbe83a301d403c825d01bf12240c78c96812b185440287f3069e1f72012c48914b9001e04185891c7e162c00380251ce21ca46df84b11f69009690e8729104a36fa003c58b0106162471f800f000e02540e88025010609a40a882531ce2)))) (q (q (q (ReplayFast.packedGroup 6 0x9140ab81fd002213044ca800918f603ec2cb82f3246640520abc4a700950126088804b02ae012495180150982002430f852106ba0ab42f58d9526f21b3c32286c30db632443ba9045204e3d9c233901503ca0a2422540498222269c02481568407130400440498096012425c93248093080c02584c10cca31ec0048ac30b2e0e5c0248c4882af012c0ab829524a604440ab8295046e012c2f5914d0982199463d800914d6311c2cb91f9202a419c0ce876f12360d241eb4237a4b6012a101c1f5038f091400a41118222057e14a81578ae204c20a4c2992541044e02582dd253e241a088c111009600448a689ef02260abc52d41138096453400884c1001203cc535824f254600542b189ef058e1b0471a84a7097207f454092631ddd044608892a3002a091400882e90bd6012c260800901e6282489f82ad0d8238d436284a703fa486c25c82f5163e153c7604111a5460054008824f00960d5c2b88295098200240889109072e1dbc3b881a70d861b4489f8113095a056c4fd41118022012c95180150ae20a5431083570bd6165c2a785c105220dac37786f10d861b4489f92b313f5042e260804a81b74894295877480df12e45c1404ba546005402581450032012a032c3530215012e0328adf172e036c4ae804b00de2c9c14a83530632270c0ab81c681b74ccc56f806f164e080c83384bb000d01be0a4806f12ba138c5bb846d00960a5406d8015081215c406485ff0a5a128206dc0db1e962e0206dd28f00df2b7c29c806f02222e0406d8a89172e13842c88b768223012c14a8b81002a10242b880c909c22ddc236911f1c4e11ec194406f8a7203bc02681f526ba01bc2044067809a07f2025c04b16ee4a6456f8011144204444e1804b16ee057c59382030632019a0afc111101a270a088c11100962ddc27084e3170225741a18ff2822300445108adf00962ddc5938111029200545cb81e921ba0bf477682910d82138426882111c6a2e0474886270b2e17120a4c5370261044695184088097019402589c302be00540f48b9702920b1456f82af1dda1b0471a823717020c44593811119061d7c00342378a0205220afd29f02934a8c4ae82c5009605242728b810c4e4d020a4c95d08120b142728b810946057a025ce55164e012c56f8b970a0607f400881490c56288207fc48901fd08161ea820481eb4dec8cc80f52565088e05581ba8443139407e409198e2349c08e8d8280eb01d40024087812203f2029c22100a6021c00c80c8810f014c8a684bd176e15fc0fe405397762a4c1118b31002228ac0438053174e05140648ae90d72259487f84c71199083e8848743088e0d5c15686f50d9619141b5836d208a07bc72f405395260044515805304462cc4043876f0eea1b0c37a930722c22592029c22316620d5c02992a51739021e04392a3175e272c0f482231662083c5db829917760bf4574420fa5462ebc10780111456272c0f4914d152618841118b31106a2eea111c23704462e9a11bc4b9041d088e107862509ca39044b2420f841e08869518bae841f0f1406440f3865e03ca0fdd199208907e610d818f2685000e0018eac83df000c83641dd80063c420edc00323b5074600182da8383000c31d41bb80063aba0d1c0032369066600190a48327000c334418180061c120b9c0030cd5026e001809a82df000c387416b80063b4a086c0030c6903fe0018edc81d7000c74e40e7878638ba018c03116a9037e1258f6681a726d48e089d0817f02fc0d0819f167102fe45581a311a9025e2728960805700ac73c9148812b13945e1407b811a2f7c03d84bd16f1023603d8b79078a0ef45e9407b811a2f7c260807a811b004451e80190af616045518bd90fb62f4a03dc08d168601ec5ef85830af62f743198bd8811b01ec5ef8011147a02344bf809503c23a1c00c8aa2812b43dc2c08bd2811b004451e807b17be237c3a286070eb61d8c34486c30dea02344ba9027033e035406992a91e0e0db42b6828106c21b943408657017d023603d8bdf00221d14303875b0d8628f40468bd321ee07847768afa811b3b1403dc08d00f62d0a046c01111be0cbc8e880f317b215e45ee407b8972129c5d188df06ce02345ee914d154601ec5e5408d894e023425c81c9024615e45ec408d89722f2c5a188df17462a8c03dd04f15f501e624a91be80ef17448a940758aa237fa003c00710ae138c03a4007800e22d429c88e709c201d663c88dc80d3077402e400780ba001c47c88fd002200cc1a98075063201a2003d2a311fa001c46e8fdb000601741a9801100660abc00388dd0f0e056418c886b04424374776922b0c820bf426886c10482090c05584e11c6a34b4756861d0b42032203acfdf000f001c47e400f819e00aa003c1f9002200cc003800f253e088486e82e5245501a6435801100660a6417e81e11f7a0882007c857000e0d4c0088033055e4a8c1108f4c800f0044019862b000e0a8c42b84e507b6239a003c011006623e400388570a561dd491280c903f63b3c25b810c800f0d4c00883190065000e0018019001e001c3ad80031cfa1f72007c0070eb638c40014007a546004436d8007078a000a003d0cd0f85000e001806900f6001c27280948007000c007807b012e13943d74003800e130404b807b00f2000c27287828007025c008800300ea) (ReplayFast.packedGroup 6 0x1dbc024857f0022002451d808d13ae027457c809516820a6417e409580be14b429c8bc9012a2e847ad913103962a8204acec11df2165c9768aa0811b004451d807b00be0d24044808d04ee488414882a103c22d0417e8af8811b15fc00480490ede2be403d85ad00be02342cb8589038a49148268aa1080217fc10d8f52811b01ec02f82d525da2e845508ef906162f22045c0111475005600a833c80bf026425d805f0116026425c800680bf026402f809480fb4a8c54e405f818202fc03e805f1682067c04680d515f2471403d405f8182023406a80990a0e1d2c2c080db033e15b47d88f070c0e156495492a705021d6c3ac876105620acc34487210c86049409381212156017c0308167029a1a0c3438eb50cea04341c2809b02060f2c1b084fb0b95036e03e92a31675023600889fd0022030403e8a0b0132141c05f8a3b0e96181c3b186f51b1a0232060c0c1017e25cc04c85810b0625b44b881ff1f79030605f89730af625ba05fc4b9013300448b980db013245340a880ed01b601ec05f896b123a21341568357271a046a05fc0c102a201f405f807b01da036c87f931b094e231a0a8c4c101b503b603e935e81b7036c5e4808ba546022a06dd3650022242c06d81e122f6321c03d40dba2f63ef4045c01900fa007c0458a9c813303b403e935f01b601f4272893100f605444b9809906ca2474253835312c20a14282904f1be20cc4426409981b613940a88973126201ec0ab8961050a14142e681a7013221342648009089a416a0abc0db09ca0544253897282a3036c2728931191601ea06dc07d00222ce407e896b015a036c0a880191791054603d835302a1036e00880fd00fa02b44b580db17862ce454d808b069e2f240a8d06702a1036e00880fd00fa02b459c896b00f62f1c06d8a9b06a6419c00c88d509822f2206dc34f00f614ac06d8775178a442429285970b1e05dc12081650ed9054626088d48237129c4b040a98afe12f40044099864225ca03ec0a90132006403e40a9863a01f204cd17b002220c403e4095896e002203ec07d012a02641698008813302a404a807d013215fc5e840998152025403e80111542046c00380990d8238d48c680c900f6438c57c411b812a01f408d84bb1791046e04a807d22f1025604a80a90213160c1de80088183139454d40958152022c04a8583001102564b684b7012902a603e92a301522f6c0458bce81534a8c054808b01823d645e140c181524a8c04584b70c6600242bd8bcc81533aac03e917a812f4a8c51a407d89721304253809700fa01ea04bc097173101f600880a900fa27c401980fb1b3e27f203ec0a90a0a01f406080d5123a368c49840c1897a13c4004801123a20cbc46c83cf018237fa03ec07d09e217b425e800909ca247407d8e6d0d821c8424883cf023502a625e8011021225ac54d88d5055a409c36086c5005602a2098d2a31735046e8e8896e803f0044174808b003e251c4ac82e9003e022c4a38a0f0ab212ec457401f803e0ba40458c791875007e00f81312405007e00f83571c62403c3b591130eb216c4141844701561b1408d85a482631bc43ae8e3082371bac399817303260164177401f85d2046c2a483570bd218140088131001a480c2cb86f10da215ec2a78009234e1b5c00f4131826215ec0044131852200442bb82e9011618147668983007e43fc26288ec8237022c2bd80090aee444c86983d882271384552410b8d821b0c71a86ef20421862080c2fd0b623392057c5770bc602bc5a781010e820dbc7b34101a34e29b43678597023502be2bb80af0e82469c53686d10b623a12057cf671de21b8c2d88775101d0196031836b0a9e0192033c0ab01d5019637886d1234d012e05281dc809315c4057402b8bda0d743a94009809612e4004804b026214dc26081c8802b033c0154009809601248e88065163e24fc004929f002900260328011141229ac58f8b2915864c4402592bb09821b04004913f26ee019c4d94065802201945118a8b1706012c08090450d861bbc2608009203239d2080c0651706288c272895f0202005454586470d722b82080d18d009101960258113021601944aa8011021243fc10140658096129c089804b0216004408482ad02020564405804903fa04b43618065208a44e400a412d86ae1b3c377876f1cbe3ebc1b5874322120a3405584fb00050196089804b021600440848101033a1b0c36d913f137e0d2403280ac8203042c08983570092012c1b686ef0de21b0c368801102120ab48228fef1cbe07841038101094e04b400a4101809644fc4df804d098204040fe410b8226042c00481a7263613c40ab81fc8227042c5408009034e044c5409331009a07f42e68a5a8227044c14a899d0532004409889ef0ac60bf452d41138096052c0244111834e4c6a024c04916fa2a145c8804b02ae07f426080091b462b6a037c48703310126024806f00961894720811080df0124025811302a201ec270806e82a3012c25c8b8309ca257c044815104a9044e089804b229a057a089c04900962a2c59489c502262e0c2608ae10012413c30f4113809200445118131009644fc36084c10d8a12b40048c4702b62b82088c95f09ca01ba024c1110092012c00889ef229a044c0e341118222012400889fa82234a8c1ae82b5009204442f5804b002a)) (q (ReplayFast.packedGroup 6 0x441db84bf007a12f41de801f001900c60f084e1175603f45a58bf3015a2fbc2f68100805700441db84bf096e00f425e917a803f45fc02487b080274a8c0a28013003e29cc2f48031168a181c3ac802b05fe29ca018c013003e29cc60f8acb0062128c597403196aa38cc3b58759257600c2034d15f05b1007e008807b003e293c2f480651d0e420c3ad87590ec600e436d86c50dea03d4586401f80f6004c0088357003e01b415680652226420c67387590ec6046471a86c500d101b61ab81370b9e444c51484a90fc5007e03d8013003e0564008806d097601fc03e8a01006611042518a2880fb141c718831f0fce01f203fc99b135a21941568441232e13b4611407d855a0d5c3ad87590ec61b0c71a86c50dea083c88481ab24060db42d085a31de60a5c001407b802201b455a89a313ea0c7c531406d80260044036801f124227d455a8a6309fe39f2036c0130012013403287591c6a01b455a8a9100f62a948568583156101ee60f8eee80db00242bd801100da01942ad87590ec6280471a820e80db00242c18b0d073e01b45fe4069a1063a1c01c82ad0bd24c0c37a9113201e0d5c3b59025041e480c72f84470506154c10480ab02d607447e74013802607dc63c917103ee31e400680650eb6138436d8be7015a4da477440659cfa304a009c4a303ee002400985831d562ec2009c4bb03ee019408b8013130e139497f401389523b8c0fb8065002601a4303875925763c12034c1f71289004e25d81f70026019608b806503ee0d9c0ac8343037a12a425d80e902fe063c1968069001a1fb4282807b1a4235e47439083007202cc06c8ea50d1e13840d7407b83ee044a034cc3901d2401421382bb1f8901960fb80ef001201942c18a4a80cb03bc0fb80090c6615ec524402b89c2003603284c100f602bc046800d005629bc4558b2b0022282c156806509720234006802b14de2ce436c8ac6805701fc015405f98a60022015c06500be4a7c9378065094e130403d802b01820024739806480572f0c0468af3153a235c6d18b9a801b00340158011012d0036008802b001a27c4032914d017a28e2006c00d00ca00ac00880a914710036034811700fa01ec2f7874d07b6165c148800c80fb01940158367002204e4253807c80d300ac034808080fb141c03d802b002200cc5128110805700ac034c4c100c900ae045806900fa00ac0d3807b03d24a5c05f809d15ee01948a68a5e817f01f405ec0a900c901f6034802b00f6019403e82ad06ae4e34253813080fb023403e402b805601fc9518bc2805701fc04581e900f600ac5e383a105322a6c17e80bc8057022c034807b03d20b14032805f02b202b404382af0d8238d43628ed9229a00ac54d408b817e017c026808d0115030625e8064813b0ab41ab86408117017c04580bf069201ec034809d151a1cf4067920c813b022c03481a700f613c42e6931b14bd022e05f807f00d20d9c02f8b9901162a6c17382ad1f5e1b3c36886c30de24c1a045c09d00fe022a05fc07f00f60d9c4e880d3015e271c2e689a8815f129c032409d80fe01a4046807b00ca02744cf89d1055a0d5c9c684a7138d01a603d806910c60194057910b00ba02fc0f482fd05220a6446d845b253902be46a80af017f4a8c46b40af80d2218c03281e900ba0d4c15782fd0c820a6428588db2396073a034c05f069201a403d40998af20022046c07f011a0194260808b8392019203fc4b900cb01ec04c807f0116017c05780bf253e2cec54e835701b62f342bd8009002228d4060806517860a4476640db811602fc03f80af00be026494f8a9d15e60ad459d83571a5a090488e83368183017c045807f015e4a7c05f8b3b22c62a7205fc3c5011502be00c808a813b07d402f400f8db61b0c7768e5703c2003a04cc08b0032027404c8bcf028a022a04ec08b013201fc00c857d16762a7403d85e906ae02744e9919d1f6e1bc204ec08b003202642be8a9d002228d403f8b3b00f60d5c156824f015e2bca04cc07f011602640848b3e8133022c04c809d00322a7a04ec1090115026603d8011013228e40eb86dd0ee244242cb92d104824a0457b409986ae022c2f4805f03ea00442bb809902ba265c51b919d001a4204377859703c2058204cc05f03ea004414c899703ae1dc42d8910880ff023403f8af3011601ec02f834301322f0c7e68bcf0032160c54e800906ba173c2528b9a813314e402f407f80fe022a046d29f00bd00ae2f7835d1dca00ac7748619034a0bca045c05f01164a7c5e8408b95f2017c04e8aa1017e2d0404689d70d72022a046c0bf168201ec04e8aa1011a2f6c0088a3b03d221043f58098817f02345ed831100bd02760468bdb00be0c4457c808d17b601ec5a08353013a189c05f89d7002228ec15781e90c820bf4776819d05221b0468b85c5205238d4274848a817f2be403d8353017e017a04ecaf900f62d041a9805f013a275c05fc319011502765e4808b15f201ec5a08353011a2f6c15781e90c823bb428581a70d82001c71a8211095211e204cca3b16822f245509183055a472c2858640811b02345e883c100be02345e88dc5011a14fc5e8408d95f2023404ac57f0011023604686db0d8602544eb801114760abc3ce805f011201ec91090eb048248fc5a04095811a1b0c0088a3b055e0274163408d80f6) (ReplayFast.packedGroup 6 0x447c8f89016829f061426540c1829e380a053c0c1014e004409b8319007d077e03c80a283b30764678920f19e606e48618c0a83b306bc1f28cf280ef01dc73441b5836a36040dc8c2e836b072c0de8c2c836714e40d9406b837a072c03541b38972049a0b3cccb1bb2095c6cc41639a3e04646bb414f9c0a13546a6410f98ca06e47094009803e0022046c4c1081d002600b84b90012117a032c977012a0c6a004c0170296002200bc3c30782108c0098065003e005c008803f0026043c004808d024205cc25d840f029e14b492c414f802614c410c816100223bb436386b70b260af412082590471023608784bb021e005c0088f4b011a059a087c1fd002f049c1e1840d0012005c10c810f0bfa0ecc0b1410f8012005c10c821b002206cc2548429000e103c9878027021e03840a7821502fa06d4100815d0a5d06ce00480170432086c2068011261e058e013845b085249242654017881a002400b85d70bb611ac8fa4017a53e1034004816307224c4c729804d0952116c20780690472005c8d28969036614c46e9810f029e0caa0b1d0a70013002400f81de801307fc22c8008825b13c41ab8162801307fc31084a72546080c17481f308920e9400884c1081e08c40ec820f0012232c4788e8f006622bc47082ad09e21d548e59059040e337a004c009141e293c07e8a2906ae461c0d280fb20fe1dc2004c5f3055a002400c8ba5176a0d5c0d386cd0a9e0e5a004c1a500122d545f3904f1619002607d82ad04222d14416835721fe3fbc096907f0da61b0c378870d01960db408f8008842303ec15682e9183e4b1a107c05317f22f8452488eb169e13c415680fb24750766054805303b22d6c47b8bed03ef413c58941d983b22d1c07e88e321fe03ec4bc87651c86179a0ecc4f103b2035c28887390e6e1b0c71a8743116207dc813894883b313c41748e43183a3bbc3b787730d861cec28881d9055a4e3489f88668407080c10b820f07822ac401d8210842f453410b84c1081e08c61978d6a842f07cc10884c10462129c951821714e62ad4548888b034e17345314217842e0842118d2a3154a085e22c80a88423080c0f9820f154e2adc55d8621094e014c2788449098222340798a7523361cdc39f8e350dea3b0423991ac841f07cc26083c10391080e2d681ff83e607f600f845e83ef004450841f3803e07ca0fac88b015222320f9c4b903bd042e73683570215077e1e081dd819202a4009415b82b6038c27580ec83af022c03e400987fe00220e7c3cb001107361e6800883970fc400441c787de00220e2c3f3001101860308008837b0ff400441b987ea00220dbc3f7001106be1f6800883570fec00441a9889a00220d2c3cf0011003620f800c81ff106c00640c3888603fa021c01f018500d601a804281e70044079419f8a2e41ba0abc1a5007d01b600f806d001104b61ab86ef025a0db2093c19f034a049c0ab80110355069695180650025067e0cf81a90022055c0d281ab9fe63aac1ed82a306950696271800d0356001c0d28065018205540809377017a00440dc8166835712ec0ab41a9a31a004a0d2c4a302ad067e00f800901924a8c2ba801282af31e40ab419b89ca049a0ccc1f30011064e5c38482807b004401e403b8aea00ea0afc15f1fe5054e0a9800c80db15fc94f8013802601b20bfc01324c1001e0098006814f004c053409f8026027a097c013025d015600980548193004c064417780260a4a0b9c01324010506009814082d7004c8a04167802606a20b0c0131989057e009859c82bb004c60a415b802645f20abc01322f505560098bbc82a3004c576414d802628ba0a2c01315a104e60098b4a826f004c5ae4131802625f2093c013131d04960098a788243004c4f4411b8026276a089c0131371044600989ec821b004c5f7410980262d82080c013180d03d60098b1881db004c5e040e380262fca06dc0131581034e00989b08183004c58a40bf802629a205ec013157902be00989ce815315d400440a389ba003204bd2230019023672184810a36206a045c46d001902162dc800c81074014006408187c63d5c994407d89b6003203dd0b7001901b603e808100f601b416280831616261400380d51cae1b040408b5300fa2ffc271800d09464aec0aa8ab2810712ec03e408180da31e41b38bff1616127c1578081176645d42f68d930c360a443b787750d861b6c2958eed247e26140f0824104a209cc4ef408198f2128c8bf407f9f023eba03ecc7922fd01ee29c8b5280eb020c789406d80222932024c0a3001100660368b3300922cbc00c801f001215d40a5805280db01245978065803e0252024c019009212e45964049a53e073200ccb350027007c00c80128077002400fc4bd003d00c62fa8c98803f0ef400f84b7007605140188a16807b138407e403b806212dc3764031896e4a7c01d801f094a31e4006803109c202b45558bab0daa2fca018c14500ca1d6439084e1174a2a947238be6805734946be811d18c9007e00c84b7002212941db802b097e06e401e84bd003e10ac1dd81b715d600c406483e7082a141419380490bb6461470f40498092120c0708085042e36fc2c481df046201d2024c5d71c5e085c0cd8dbf046216240ef4031801a12f4008852d0bfe084410d835f0062038a00fc407003e14b4899401f88b2))) (q (q (ReplayFast.packedGroup 6 0x72c022402f98e231b426a8c20803b001c197801d001200741e08081000e03cc25e80ef23a20074240802f098212e400b81d9009203541104081a056001c00e83c1098212f48e8808111da02a44794081812a1f52038c0210ade0b8200ec007207e175c25e84c1003a4ab4241401d800e01c481f85d50bae4744197831d005e12f407784c1090614fc00e866105c101c6003832f0c4a1ffc0c58fb880db005c095907680ab06ac0d78c6e808f06f40db81cb18cd011607b8c24807b00f40de81b718d500f663b81ab1c3500be91e8006804f28b45098a59025a27e200ac8e311ee13c4029400f801e234c474400f89ee003a009c1af03563152007c4ef1191003605680fd12c63eb45d64007824e4a7c093801f000e003400880bd02ad0036006803d000f007c00b8007002600340078f17008d003e00b800e8027001c006801f002e004c34f8081000e003e00780dd02b637fc0ac80170996045c0748cff027e04f40998c711b06349c01680a5016619b2009c007003e005c1a48089029d001e00f800703ba084c00a4007805e009c0038017002602bc03a829107b601b4090401386a6007c009801703d20bf486e8eed0532050c3608e3503ba016c1098154805f043400f81610025009e0098027215a007c0b04027a15a001c315801580da0402003c159005e0054003815f00da029a003c015005e05141578109002e006400f800f0026044c25d81e9000e0b1c36086c50e423c6c77d81250116447c01383a5090603840ee8e270651009e0178145055e044c0f482c70d8e1cd41df8084802b00bc0a282af0212005c00c801f001e004c09c84f1002a044c0f482c70d8e1b0427087350e42022c2e4853d1461005601780150289003e093814d00aa027c0078015802a18ac0b580e2802b00bc0b58138801f049c02a81bf013e0d240a6802f002e003c0848097002a12dc0bb802701120c6488f91f103060d3492a81f8804f00bc00b815d06ca05041008044802b049c02a81bf001e027c0178109002e03b4003814d019e395c36086c51b52036c07880e10792007c00a817700e208740134097802e049c02a81bf001e03b40178109000e053404f82af0792004c2308097019e202472b86c10d961b142f88da9019201c406d4097824e01541a4847d10361474837400f816a027c0938055069205341e4802f002e007c00781bf0c561b3c391876f000e006478d85ed034a049430b861b0192165c1a68071012e118c24680f9017e039c0cf40bf824e0f24038911f017e42bc01340bf824e038416081f90199025e1a4808b1c86145c88f8515012e0e4a05ac09f00aa00bc093814d0792005c274801f037e001c05a800f0c56447c36780191e3613dc0d28125012e032485a80de816b00bc00b808b09ee18ac00c409f8026049c00f805502b2027c0af8160813f05ac0564055829a0f24009801700aa07a405a80f502a2007c0d280c901a212ec04f80bf0bb644ca05fc127016a0534009805503d203d406884bb013e005c0a8801f034a03241e4911f0596034c3b880d901bd027e0178145002e02fc04f876481bf17fc92885e1076603fc60440d9805e051400b815103d213dc86291cb0b2e0dec05f40d3816a007c00b8151034a14b406440d18026049c0a6802f00aa07a405a814501ea007c00b8151034a0324056817f239602fc270808b1462447c71383b302d2009c6e984cb02a6041a05ac01f016a034400980950201034600b80b5177e05da05ac14d002601540f48eed0d861bbc3608e35002e007c05a835321ba3cbc0a1805b02aa2efc0ee40b5803e004c017801700320694042c0c9005e02545df813680b717b430d84e909ee01ea02ac02f024e05340ac8013002e015408980d3015e044405a811b0976001c00f80750bda016c0e681cf01a2186c30c84e909ee0a0c03d814321ba400418181e503d602ac04240759b2601d427484f7028601ea068c76f0eea1b0c36d86f51dda395c7b3926b03ca00e4068827d044502d602d85cd0a52320c06f81b101561dbc36186db1dda395c9608039016a007c06c81cd0cde3a020a6c01102e6005c0a6801f02ae069410980c882e703f40b5c4e10019043600f80bd84260772017c1b3001a00bc270810d00da02f20b4c08b24a104c606e8e04805f0c44093400d802e022c006802f001a075a097c00d085d02f62718130810b03440dd407d89c2020a034c47f02d2030403e404d838a473467940479eae117c215403f8372072c62b4017807e129c25484a3008e005c0268e55038604bc100836502ba35c200bc03f094e071c00f81dd0c66129c25481c7003e07742fe8013008e11ac100836502ba01a46cb853b1bd2005c0c281bd039631442028dea807f129c0e3819b08d6004c00f8095002205cc01f82cb0ee2128c0b58047017a040427081611dca13a4042419b8946129c0e38013003e05ac04a804d0335061602384a7040206120e3d29f03e106161b2815d1bdd03de63a84d518ed011e25380f7008e03c4093404781ee011c1e3909081ef011c7fd80f701c2049a07bc4a9008e004494f80f6827737dc62b81c71bf9011e2538185024e03840788047027506162538185094a011c37481dc83e3129c0934185830a004c2528094830b11ac0c281f1094a049c88f83831c4e07720c2c4a3021a1384235812702a6) (ReplayFast.packedGroup 6 0x6c0f281eb015600840f48357055a17bc0118059260629b436785990ea20a7435f850b099e139a011c0ab00360ab4075809b21121a4c285876f0ee206b436186d121a9008615685ef088e13cc884876f0ee21b0c3a886d11cda3fbc08c81d10d2206b200dc52106ae0ab42f791cb0e861d54734901f263607940f481eb0ede082c05586c31cda3bcc0e886bd0d49004e0238026800b012400b80812546007c00280110161001600f8081000a045c95180130022042407090e9022a01c415186aa800b005c0408004802b06f401740058026045406280790036038c2f0852d00260454010801b01c60654062818925fa005410f85ab2386001200dc013022a008c0108189032a4bf400a80b301be087c2d583e7000b001462080f71be631446778deb1ae21114146802d023e012a00ac0170026007c8744013a546004404080130066005c0448049002a232c44580c111c213c40394015802202040098033003e005c0448037009207d405480b5002a01ca009c01f002e022401b801303160f9400d8025090204d402f4025804a005c00f83e5031a013401f85ab0086393c0db8dfa8087370c297861518b500fe00b801f07ca020408485d709060e94861803f0119006e040804903160634008801f08be036c08481870c26175c051801b0226010c2978dc309de0432009c081003e005c01b801307ca026474d840f0126041c00b80370102007c00983e501323a6c049840f014206bc68d40a1802e020400980991d3600dc00f811903b1024e68e80931ae9026600b8037003e0f9401280a1036e0262050c01f0395026668e8df51aea1204049c11919e5004e00f8c170902092400981b70049004e00f8c170902092400b80371f2a004a044c01f012600dc0508099011202a455a4099803e029401b80990125029600f8093021203840548bb48143007c0498081015223c204cc099221d022624281a501f60222049c01f012600dc04088f68127024c01b80491576028400b8052814307dc04b40938126025600b80188127024c04080bc8127028401b80fb090a024c00f81a501130f9468e4037803e00da039c2ad06ae472c82c88070ea900de06f80b30c22012401b80730112025483784811e010256024809480e7045c22f8081022e45dc03980c9002208f411f8219040900de01b81170092029422f802481e303cc0784107835e35ca052c1a9002e02040618107039606f46ba829f1851025608b845e806f0204024801f012e004407e80a50242048c04a80370199048e00f804902450486024801f012e02940908123812a2a92090c049003e025c0528121012a2382090c049003e025c052801101fa005c09080dd024603ec02a8d20824702545d241218bde0ab406780170106027c09080fb0232006404e835703c21b3410392d88243347400481cb0049029600b8049022e2aa44728ba9014a03ec0698d18814b02941ab8aa8811b37d48618c5480ab13ac27b8096804f015463481b91c31007600e8026800f0234003411b8296001a08bc17b000d010600e8040822700742aa41118b2a001a086c01d0689042e00e8a5c821339fc0034107803a0c6a081c01d1b09040663d800681ff4e1400340f9803a307a07bc01d183903d600e82fa81e7007445440f1803a2162077c4b1000d03b66f3800681d3188c00340e78c16001a071c609000d03862fc800681bf17dc00340db8c42001a06cc01d1231035e00e894e8033007400c40d5803a1fea069c01d06c9034600e8b50819b00745a240c9803a0aa2061c01d0385030600e88ae817f007445640bd803a22da05cc01d142502d600e88b08167183c00340af803a26da053c01d14e1029600e8b488143007453d4093803a2d6a034c01d169901963068006809f007449540378bde042a01ac00706420cc40c7819703bd009600384bd000e13040124029a09210ca012c0070052005c25c8025006e00d46fe90c3007d00de003801d097200a42fb817b006e183c1e0809f1bfa00fc8248e4f06c601946bb4037800e12e400b8029004b020c012800f026100a6014801702e900d600380171eae12e40128f41137a3812014cdfd035e12046fb4025804a007c01a86a7002e00a47ab8481027500a600384b9003a00a46bb8035004a1a9c08b81c3031a01a201ac029031235da014c01f004a315c08f883b19ea120402f8197093a3d5c0c780c100f5009600384bd022e00940148163255a33d2014c007094e001c00e8117031e00a40128d77097212f48249305039205f48a681230636026406b4029800e12f49564025800e00942fd8117005206240c58309009e4bd40e44029800e0cfc012c0070972001c00e8117031206340c58d1f1c0a37bc01490490962102c0128dfc8053045c6658035005200dc03984111bed00d600e8ccb0312347c02b8117031637bc0c68e05030e35340e181590126001411282291b32376405081671e8600d414081471bba19547038dc90b5a05bc2d585610b123872049c1891a3e045c0c58def05d60a2c0c38d4d017206347028e4f1bee024c6cc822f1f86028420580c31bf9024e17581c101260e241c586a31bfa074c20583df090a040a04fc0171e2d025e003809725462f9c054814b17d9025e5f892a3012a2f9a042c007003a08d2040c4c1000d012625c8006808b0c84003402f805e)) (q (ReplayFast.packedGroup 6 0x634002802701a601041f28007001213ac03d816d0c2500260878e131c9e06bc70740078002000c00b818d033a006454c8aef12a6050c270807a800b00042838003000a03e4040929f018500160018027003e02a407b4003803e00040018005000e2e1c03e40058006002400580810096034c00b8011000a03d4006801b021d00360008507002e003c00680f0800b005c008800b0102000406981a7034200640098015001a0014275802a802b013c06b8da301b1004e00981028023012c00883b10331004e00b804b0036002c00b810b000200342758081000a03d404881b9035e31aa006c04100f6020c0b886128017005c0008507265d000e04080010a0e005c00680dd0116008400b804b001a000428380dd003602040cb80d3002606d4240800301ea143c00540038116120c04f90c30005003600b804b0002034c00685db0bbe11f4045846f002a042c275803d0102003423e8028802b00bc026919117f600da006c0170102000400e800d021603d401281b5002606842408103000600d40c784eb02fa109c00a4003800600fc0944025810200868618192801b020400080d3001a430c01b400d801a06d200ec04b002e006e00883b0801b002c286802d1c25002e70881b918c5000e0da806b08e90006000804902190006000804900150006951811b002e000c0298049002200640568a8f175a03f48928ba523ba0004031901523f2339401087750a56006a005c017000600645d68a8f23ba007c00880fd015a01045d4801d0016003403286190b2e04447218ba51eca272200ecba9175a2a3c00c8053244a020403288c88007007c0018049015a034c00b8011012e03f40258009003a033c04180dd00aa383c0d783b11c2500761818e5702861b0471a805a8007012400e8011031a000c07e401d80920834024801d000748a405680d30102007c04b85ed006201d400185ed08c6015480f8e170c36072c392877080070a4400f8097058a02b403d8143004a400496086dd0dc61b443ba86190c36165c22380030b8607bc95985b1155100c605380bf26f23ebc03d826d0d9d00762749229003a01a40538e6901f6020405f401d802e037404580ad245213a416280d3003a17b403a861b0ede1dd436186f50a56021c065836d0072033c055892d090639a4040801f032e4324861888900d6348a00ec01f012d002e1ab811b002e0204467800b10c20e847b281e11f7a232a005c017009223242728e431095000e00f80230002166400192a301522ac2001c0010046165c95180db0102152407f85c10006011c0228c3f1b7e18546d281950316153c2a681f51a1e04746ae40018022007400085990b2e02e4076801d0002166405c80db0a92165c07f85c1000601146df86151b4a0644024800a803b005c0008011010200cc00f835705d216642a485970062007451680fd01f60694074807720fe13a427b86f106da067428f80351f2a017c17b40318002004400f83570a92165c06d80ff0b820f940228da51b7e06443a6800b81fa13bc03d40018076153c0004003904a0f841ce858c80034a8c00185970002166406880810182036c2e08045008e010c2df800b0b42168c2a4854d0a9601440f381e300ae025415685eb0a92121401883e50d9e30fc3a8806108ca119c0dd40578102030406882ad05d21b5c07780cd003203e49c64051855a0b1c6188d8b0d8239243628d89006206ac0778018800701440ea82ad0d82399c3628e5f0bd6168c2d0800100b2154c10480571fde0d5c378877106da0dac3a18297055a142c0018e6d0d8218e424384cf03b5000e08c81650005015e1ab82ad0d9e191436886c30ea21dd437890451cda02dc3a1836d06d6079c14b81a303761bec23284690a1613f2028c35700020ab42cc859700ae397c36880510de22c241b580db1029015e1ab82ad0b42168c2f5855300ba1b7436d8e670da21bbc7f7836d1de6015a02ec5eb0b46168400080590aa6019c040806d00ba4a04037825120b101b62f585a30b42000402c855300ce081c17480d306ae093c15685990b2e01943a1806f161201b406d881500fd01be2748357055a3ba48cc81430dde1d449398461014501b62a48ae701de04146d24067855a0b1c04e87652396456c36082971db218e405d84870302069c0ed84d31dd2005c573405786ae0ab436e86e30db6399c33e87750dde39b405b874306da01bc1b540518d9e1b4436186db0de207ea000c5990b2e000495180d1020202ba005d2a301a9000615685990b4617ac1ab806700ae0004005808f26061d9436881ed0de21a6c028836a80cf16641ab82ad0b42168c033854f1cbd019e36886f106da019c1b54065855a1dbc3b887750d861b4437a82c925723fba002c06d000900d601a800480bf0394002404d84560012025c0e70009011e1198004808b089c0024043845a0012020c0650009009e002813d004e021201fc1cb037a303201bc037036e06bc70840379c1a072c705402f805e06dc0d58c62805f38340de8c5c804f0124013402d839606e463b4015805e00540dc8e20804f001400f8065023614b40638e430c2605e4097801709c20014008809701fa011406f83b1015a043491485651ea6165c103822b14da01044d08aa9014e17b40a4402581fa043476d80ac80470114002402184160a0c536401b8a42) (ReplayFast.packedGroup 1 0x23002e034c0008003004e00140c6801f07ca001c00484ef030e01ea003c0030002141c04080c3002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29224 : (runProg 6 (evenMask 217) (s29224,get4 s29224 0) p29224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h93 h102 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4459,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z906 84),(R Z5334 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1845,Z5866,Z1845,Z1845⟩,⟨(R u121 Z3060 121),(R Z7753 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4799 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1137 7),Z5447,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6888,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3443⟩,⟨⟨(R Z518 u15 15),Z4937,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1379,(R Z5569 u93 93),Z1379,Z1379⟩,⟨(R u79 Z2431 79),(R Z7178 u28 28),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3642⟩,⟨⟨(R Z702 u110 110),Z5042,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1655,Z5691,Z1655,Z1655⟩,⟨(R u52 Z2680 52),Z7469,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z4003⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4619 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),Z5361,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1914 117),Z6772,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z3301 126),Z7824,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4823 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),Z5486,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2241,Z6920,Z2241,Z2241⟩,Z3501⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4960,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1429 84),Z5592,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2509 57),(R Z7254 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨Z771,Z5215,Z771,Z771⟩,⟨(R u65 Z1704 65),Z5794,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2842,Z7540,Z2842,Z2842⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4707 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5398,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6817,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3333⟩,⟨⟨(R u65 Z421 65),Z4846,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5508 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6975,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3563⟩,⟨⟨Z593,Z4982,Z593,Z593⟩,⟨(R u126 Z1541 126),Z5630,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7340,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3778⟩,⟨⟨Z800,Z5252,Z800,Z800⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5816 u127 127),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2926 u116 116) u118 118),Z7626,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩,Z4287⟩⟩,⟨⟨⟨Z159,Z4775,Z159,Z159⟩,⟨Z1104,(R Z5424 u93 93),Z1104,Z1104⟩,⟨Z2083,Z6850,Z2083,Z2083⟩,Z3382⟩,⟨⟨(R u106 Z473 106),Z4883,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1337 u122 122),(R (R Z5531 u93 93) u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7058 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3595⟩,⟨⟨Z657,Z5021,Z657,Z657⟩,⟨(R Z1579 u15 15),(R Z5652 u127 127),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2658,(R Z7424 u28 28),Z2658,Z2658⟩,Z3863⟩,⟨⟨Z864,(R Z5302 u127 127),Z864,Z864⟩,⟨(R (R Z1814 u67 67) u103 103),Z5838,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7707,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4387 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4479,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z932,Z5340,Z932,Z932⟩,⟨Z1851,Z6713,Z1851,Z1851⟩,⟨(R u108 Z3103 108),(R Z7767 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u102 Z293 102),Z4806,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1145 7),Z5452,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z6892,Z2207,Z2207⟩,Z3452⟩,⟨⟨(R u79 Z525 79),Z4943,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1390,(R Z5574 u93 93),Z1390,Z1390⟩,⟨(R u46 Z2456 46),Z7206,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3649⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5048,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1659,Z5696,Z1659,Z1659⟩,⟨(R u117 Z2761 117),Z7493,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4047 u127 127)⟩⟩,⟨⟨⟨Z35,Z4643,Z35,Z35⟩,⟨(R u84 Z1002 84),Z5384,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1963 102),(R Z6783 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z341 7),Z4829,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5491,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6926,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3517⟩,⟨⟨Z574,(R Z4965 u127 127),Z574,Z574⟩,⟨(R u84 Z1434 84),(R Z5597 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2541 121),Z7277,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735⟩,⟨⟨Z778,(R Z5227 u93 93),Z778,Z778⟩,⟨(R Z1735 u38 38),Z5799,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2852 117),Z7558,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1049 u53 53),Z5403,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2030,Z6830,Z2030,Z2030⟩,Z3351⟩,⟨⟨(R u65 Z430 65),Z4869,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5514 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2288 108),(R Z6995 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3569⟩,⟨⟨(R Z621 u15 15),Z4986,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u126 Z1546 126),Z5635,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2613,(R Z7353 u28 28),Z2613,Z2613⟩,Z3824⟩,⟨⟨(R u1 Z823 1),Z5278,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5821,Z1765,Z1765⟩,⟨(R u57 Z2939 57),(R Z7647 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4307⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4781,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1110,(R Z5429 u93 93),Z1110,Z1110⟩,⟨(R u57 Z2100 57),Z6858,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3388⟩,⟨⟨(R u106 Z479 106),(R Z4888 u127 127),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1341,(R Z5554 u93 93),Z1341,Z1341⟩,⟨Z2401,Z7077,Z2401,Z2401⟩,Z3611⟩,⟨⟨Z679,Z5027,Z679,Z679⟩,⟨Z1614,Z5675,Z1614,Z1614⟩,⟨(R Z2662 u116 116),(R Z7434 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3875⟩,⟨⟨Z882,Z5310,Z882,Z882⟩,⟨Z1818,Z5844,Z1818,Z1818⟩,⟨(R u57 Z3022 57),(R Z7733 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4495,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u20 20),Z5347,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1859 108),Z6750,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z3203 126),Z7777,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4811,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,Z5475,Z1182,Z1182⟩,⟨(R Z2214 u44 44),Z6896,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3471⟩,⟨⟨Z535,Z4949,Z535,Z535⟩,⟨Z1421,(R Z5579 u93 93),Z1421,Z1421⟩,⟨(R (R Z2479 u44 44) u64 64),Z7232,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3663⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5055 u127 127),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1689 65),(R Z5701 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7506,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4655,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),(R Z5389 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6793,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3319⟩,⟨⟨Z387,Z4833,Z387,Z387⟩,⟨(R u57 Z1244 57),Z5496,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2276 108),(R Z6936 u28 28),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3524⟩,⟨⟨(R u108 Z581 108),(R Z4971 u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1440 84),Z5620,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2548 121),Z7301,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3753⟩,⟨⟨(R Z783 u15 15),(R Z5233 u93 93),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u106 Z1740 106),Z5804,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2885 52),(R Z7589 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4745,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z5409,Z1077,Z1077⟩,⟨(R Z2053 u38 38),(R Z6839 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3357⟩,⟨⟨Z443,Z4874,Z443,Z443⟩,⟨Z1317,(R Z5519 u93 93),Z1317,Z1317⟩,⟨(R u46 Z2299 46),Z7006,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3575⟩,⟨⟨(R u79 Z629 79),Z4993,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1555,Z5640,Z1555,Z1555⟩,⟨(R u52 Z2623 52),Z7389,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3835⟩,⟨⟨(R u65 Z845 65),Z5285,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z5826,Z1787,Z1787⟩,⟨(R u57 Z2947 57),Z7657,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4335⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4785 u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1119,Z5436,Z1119,Z1119⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6866,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3422⟩,⟨⟨(R u106 Z484 106),(R Z4893 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1363 u28 28),(R Z5559 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2407,(R Z7129 u28 28),Z2407,Z2407⟩,Z3616⟩,⟨⟨Z684,Z5033,Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5680,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2667 52),(R Z7444 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3883⟩,⟨⟨(R u84 Z892 84),Z5319,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1824 52),(R Z5851 u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u57 Z3032 57),(R Z7738 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),Z5356,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6757,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7798,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4817 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,(R Z5480 u127 127),Z1197,Z1197⟩,⟨(R u108 Z2222 108),(R Z6907 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3489⟩,⟨⟨Z547,Z4953,Z547,Z547⟩,⟨(R u84 Z1425 84),(R (R Z5586 u93 93) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2498 108),(R Z7248 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3690⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5201,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1698 65),Z5789,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2830,(R Z7526 u28 28),Z2830,Z2830⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4671 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5394,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6801,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3323⟩,⟨⟨(R u1 Z398 1),Z4841,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5501,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6964,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3545⟩,⟨⟨(R u108 Z587 108),(R Z4976 u93 93),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5625,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u52 Z2564 52),(R Z7333 u28 28),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3759⟩,⟨⟨(R u79 Z790 79),Z5245,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1750 102),Z5809,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2913,(R Z7594 u28 28),Z2913,Z2913⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4750 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5416 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z2068 102),(R Z6845 u28 28),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3375⟩,⟨⟨(R Z462 u42 42),Z4878,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1325,(R Z5526 u93 93),Z1325,Z1325⟩,⟨Z2339,Z7024,Z2339,Z2339⟩,Z3589⟩,⟨⟨Z652,Z4997,Z652,Z652⟩,⟨Z1562,Z5645,Z1562,Z1562⟩,⟨Z2652,Z7405,Z2652,Z2652⟩,Z3858⟩,⟨⟨(R u65 Z853 65),Z5293,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1794,(R Z5831 u127 127),Z1794,Z1794⟩,⟨(R u121 Z2957 121),(R Z7692 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4793,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),Z5441,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),Z6884,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3428⟩,⟨⟨Z493,Z4901,Z493,Z493⟩,⟨Z1369,(R Z5564 u93 93),Z1369,Z1369⟩,⟨Z2415,Z7138,Z2415,Z2415⟩,Z3632⟩,⟨⟨Z692,Z5037,Z692,Z692⟩,⟨Z1650,(R Z5686 u127 127),Z1650,Z1650⟩,⟨(R u52 Z2672 52),(R Z7450 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3983⟩,⟨⟨(R u84 Z902 84),Z5324,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,(R Z5856 u127 127),Z1831,Z1831⟩,⟨(R u121 Z3047 121),(R Z7745 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4463,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R Z5335 u93 93),Z909,Z909⟩,⟨(R u108 Z1846 108),(R Z5867 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z3069 u127 127),(R Z7754 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z290,Z4800,Z290,Z290⟩,⟨(R u7 Z1139 7),Z5448,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6889,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3445⟩,⟨⟨(R Z519 u15 15),(R Z4938 u93 93),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1385,(R Z5570 u93 93),Z1385,Z1385⟩,⟨(R u79 Z2440 79),(R Z7192 u28 28),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3644⟩,⟨⟨(R Z703 u110 110),Z5044,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1656,(R Z5692 u127 127),Z1656,Z1656⟩,⟨(R u52 Z2683 52),Z7471,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z4023⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4623,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),(R Z5362 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1951 102),Z6773,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 Z3302 126),Z7826,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4824 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1221 84),(R Z5487 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6921,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3503⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4961,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1430,Z5593,Z1430,Z1430⟩,⟨(R u57 Z2516 57),Z7260,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3718⟩,⟨⟨Z774,Z5216,Z774,Z774⟩,⟨Z1706,(R Z5795 u127 127),Z1706,Z1706⟩,⟨Z2843,Z7541,Z2843,Z2843⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4727 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5400,Z1025,Z1025⟩,⟨(R u7 Z1995 7),Z6821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3337⟩,⟨⟨(R u65 Z422 65),Z4847,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u93 93),(R Z5509 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2285 108),Z6979,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3564⟩,⟨⟨Z599,Z4983,Z599,Z599⟩,⟨(R u126 Z1542 126),(R Z5631 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7347,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3780⟩,⟨⟨(R Z810 u72 72),Z5256,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5817,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7631,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,Z4291⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4776,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1105,(R Z5425 u93 93),Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z6851,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384⟩,⟨⟨(R u106 Z476 106),Z4884,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1338 u122 122),(R Z5551 u93 93),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7059,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3596⟩,⟨⟨Z663,Z5022,Z663,Z663⟩,⟨(R u79 Z1585 79),Z5672,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2659,Z7425,Z2659,Z2659⟩,Z3864⟩,⟨⟨Z869,Z5304,Z869,Z869⟩,⟨(R Z1815 u67 67),Z5840,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 Z3019 57),Z7718,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4393 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4485,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,Z5344,Z935,Z935⟩,⟨(R u108 Z1853 108),(R Z6738 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u108 Z3107 108),Z7769,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4807,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1146 7),(R Z5453 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2210 u44 44),Z6893,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3454⟩,⟨⟨Z529,Z4944,Z529,Z529⟩,⟨Z1391,(R Z5575 u93 93),Z1391,Z1391⟩,⟨(R u46 Z2458 46),Z7209,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3651⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5049,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u1 Z1663 1),(R Z5697 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2764 117),Z7494,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4647 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),Z5385,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6785,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z342 7),Z4830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5492,Z1235,Z1235⟩,⟨(R u108 Z2273 108),Z6929,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3519⟩,⟨⟨Z575,(R Z4966 u93 93),Z575,Z575⟩,⟨(R u84 Z1435 84),Z5617,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2542 121),Z7295,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨(R Z779 u15 15),(R Z5228 u93 93),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R Z1736 u42 42),Z5800,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7568 u28 28),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4219⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1056 117),Z5405,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2035,Z6831,Z2035,Z2035⟩,Z3352⟩,⟨⟨(R u65 Z431 65),Z4870,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5515 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2293 108),(R Z6996 u28 28),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3570⟩,⟨⟨(R Z623 u15 15),Z4988,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1547 u93 93),Z5636,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u52 Z2614 52),(R Z7356 u28 28),(R u52 Z2614 52),(R u52 Z2614 52)⟩,Z3825⟩,⟨⟨Z833,Z5280,Z833,Z833⟩,⟨Z1767,(R Z5822 u127 127),Z1767,Z1767⟩,⟨(R u57 Z2941 57),(R Z7649 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4782,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1113,Z5431,Z1113,Z1113⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6860,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3390⟩,⟨⟨(R u106 Z481 106),Z4889,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1358,(R Z5556 u93 93),Z1358,Z1358⟩,⟨Z2402,Z7086,Z2402,Z2402⟩,Z3613⟩,⟨⟨Z680,Z5029,Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5677,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),Z7438,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3880⟩,⟨⟨Z884,(R Z5311 u127 127),Z884,Z884⟩,⟨Z1819,Z5845,Z1819,Z1819⟩,⟨(R u57 Z3029 57),(R Z7734 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4401 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4501,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),Z5349,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 Z1862 108),Z6752,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z7779,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4812 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1184,Z5476,Z1184,Z1184⟩,⟨(R u108 Z2217 108),Z6898,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3472⟩,⟨⟨(R u79 Z538 79),Z4950,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u84 Z1422 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2485 108),Z7233,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3665⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5056 u127 127),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1692 65),Z5705,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7513,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4087⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),Z5390,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6794,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3320⟩,⟨⟨(R u1 Z389 1),Z4835,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),Z5497,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2277 108),Z6937,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3527⟩,⟨⟨(R u108 Z582 108),(R Z4972 u93 93),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1443,Z5622,Z1443,Z1443⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7314,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3754⟩,⟨⟨(R u79 Z785 79),Z5235,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5805,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2888,(R Z7590 u28 28),Z2888,Z2888⟩,Z4247⟩⟩,⟨⟨⟨Z87,Z4746,Z87,Z87⟩,⟨Z1079,Z5410,Z1079,Z1079⟩,⟨(R Z2054 u38 38),(R Z6840 u28 28),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3359⟩,⟨⟨Z446,(R Z4875 u127 127),Z446,Z446⟩,⟨Z1319,(R (R Z5520 u93 93) u127 127),Z1319,Z1319⟩,⟨Z2308,Z7008,Z2308,Z2308⟩,Z3577⟩,⟨⟨Z632,Z4994,Z632,Z632⟩,⟨Z1557,Z5641,Z1557,Z1557⟩,⟨Z2626,Z7391,Z2626,Z2626⟩,Z3837⟩,⟨⟨(R u65 Z847 65),Z5286,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R Z5827 u127 127),Z1788,Z1788⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7661,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4339⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4786,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1124 u118 118),Z5437,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2121 121),Z6868,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3424⟩,⟨⟨(R u106 Z485 106),Z4895,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1364 u28 28),(R Z5560 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2409,(R Z7130 u28 28),Z2409,Z2409⟩,Z3617⟩,⟨⟨Z686,Z5034,Z686,Z686⟩,⟨Z1640,Z5681,Z1640,Z1640⟩,⟨(R u52 Z2668 52),(R Z7445 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3885⟩,⟨⟨(R u84 Z894 84),Z5320,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1825,(R Z5852 u127 127),Z1825,Z1825⟩,⟨(R u57 Z3033 57),(R Z7740 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),Z5357,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1902 102),Z6758,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7809,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4819 u93 93),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1203 u20 20),Z5481,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2223 108),Z6911,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3491⟩,⟨⟨Z548,Z4954,Z548,Z548⟩,⟨Z1426,Z5589,Z1426,Z1426⟩,⟨(R u108 Z2499 108),(R Z7249 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3691⟩,⟨⟨(R u79 Z754 79),Z5202,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1700 65),Z5790,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2832,(R Z7528 u28 28),Z2832,Z2832⟩,Z4111⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5395,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6803,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3325⟩,⟨⟨(R u1 Z402 1),Z4842,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),(R Z5502 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6970,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3546⟩,⟨⟨(R u108 Z590 108),(R Z4977 u93 93),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5626,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u52 Z2576 52),Z7334,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3762⟩,⟨⟨(R u79 Z794 79),Z5249,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1751 102),(R Z5810 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2914,(R Z7596 u28 28),Z2914,Z2914⟩,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4769,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5419 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z2070 102),(R Z6847 u28 28),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3376⟩,⟨⟨Z467,Z4880,Z467,Z467⟩,⟨Z1326,(R Z5527 u93 93),Z1326,Z1326⟩,⟨(R (R Z2342 u110 110) u125 125),Z7030,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3591⟩,⟨⟨Z653,Z4999,Z653,Z653⟩,⟨Z1564,(R Z5646 u127 127),Z1564,Z1564⟩,⟨Z2655,(R Z7413 u28 28),Z2655,Z2655⟩,Z3859⟩,⟨⟨(R u65 Z854 65),Z5296,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,Z5835,Z1799,Z1799⟩,⟨(R u121 Z2961 121),Z7699,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4351⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4794,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5442 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),Z6885,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3433⟩,⟨⟨Z503,(R Z4902 u127 127),Z503,Z503⟩,⟨Z1370,(R (R Z5565 u93 93) u127 127),Z1370,Z1370⟩,⟨Z2418,Z7139,Z2418,Z2418⟩,Z3633⟩,⟨⟨Z695,Z5039,Z695,Z695⟩,⟨Z1652,Z5687,Z1652,Z1652⟩,⟨(R u52 Z2674 52),Z7455,(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z3995 u93 93)⟩,⟨⟨(R u84 Z903 84),(R Z5328 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u52 Z1834 52),Z5860,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z3048 121),(R Z7747 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4467 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R Z5337 u93 93),Z915,Z915⟩,⟨Z1848,(R Z5868 u127 127),Z1848,Z1848⟩,⟨Z3071,(R Z7760 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z291 102),Z4801,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1141 7),Z5449,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z6890,Z2189,Z2189⟩,Z3446⟩,⟨⟨(R u79 Z520 79),Z4939,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1388,(R (R Z5571 u93 93) u127 127),Z1388,Z1388⟩,⟨(R (R Z2448 u103 103) u127 127),Z7197,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3645⟩,⟨⟨(R Z704 u110 110),Z5045,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1657,Z5693,Z1657,Z1657⟩,⟨(R u52 (R Z2689 u20 20) 52),Z7482,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z4039⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4631,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),Z5382,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1954 102),Z6774,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z3303 126),Z7831,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4825 u93 93) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,Z5488,Z1223,Z1223⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6922 u28 28),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3505⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4963,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1431 84),Z5595,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2535 121),Z7262,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3719⟩,⟨⟨Z775,Z5219,Z775,Z775⟩,⟨Z1712,Z5796,Z1712,Z1712⟩,⟨(R Z2848 u53 53),Z7552,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4731 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z5401,Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z6823,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3339⟩,⟨⟨(R u65 Z427 65),(R Z4848 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z5512 u93 93),Z1288,Z1288⟩,⟨(R u108 Z2286 108),(R Z6982 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3566⟩,⟨⟨Z609,Z4984,Z609,Z609⟩,⟨(R u126 Z1544 126),Z5632,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7348,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3799⟩,⟨⟨(R u1 Z814 1),(R Z5257 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1757 102),Z5818,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2928 u118 118),Z7638,(R Z2928 u118 118),(R Z2928 u118 118)⟩,Z4295⟩⟩,⟨⟨⟨Z163,Z4778,Z163,Z163⟩,⟨Z1107,(R Z5426 u93 93),Z1107,Z1107⟩,⟨(R u57 Z2097 57),Z6853,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3385⟩,⟨⟨Z477,Z4886,Z477,Z477⟩,⟨(R Z1339 u122 122),(R Z5552 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7072 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3608⟩,⟨⟨(R u46 Z665 46),Z5024,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5673,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2660 u116 116),Z7428,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3866⟩,⟨⟨Z873,Z5305,Z873,Z873⟩,⟨(R (R Z1816 u67 67) u103 103),Z5841,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u57 Z3020 57),Z7720,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4395 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4491,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),Z5345,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1855 108),Z6741,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u108 Z3116 108),Z7771,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z302 7),Z4808,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),Z5473,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2212 u44 44),Z6894,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3469⟩,⟨⟨(R u79 Z531 79),Z4945,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1392,(R (R Z5576 u93 93) u127 127),Z1392,Z1392⟩,⟨Z2463,(R Z7217 u28 28),Z2463,Z2463⟩,Z3656⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5050 u127 127),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u1 Z1666 1),Z5699,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7501,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4059⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4649,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),Z5387,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6786,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z343 7),Z4831,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R Z5493 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2274 108),Z6931,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3521⟩,⟨⟨(R u108 Z576 108),(R Z4967 u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1437 84),Z5618,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7297 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3747⟩,⟨⟨(R Z780 u15 15),(R Z5229 u93 93),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5801 u127 127),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2878,(R Z7578 u28 28),Z2878,Z2878⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4743,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5406,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2047,Z6833,Z2047,Z2047⟩,Z3353⟩,⟨⟨Z436,Z4871,Z436,Z436⟩,⟨Z1315,(R Z5516 u93 93),Z1315,Z1315⟩,⟨Z2295,Z7003,Z2295,Z2295⟩,Z3572⟩,⟨⟨(R Z625 u15 15),Z4989,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1553,(R Z5637 u127 127),Z1553,Z1553⟩,⟨(R u52 Z2619 52),(R Z7357 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3830⟩,⟨⟨(R u65 Z840 65),Z5282,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z5823,Z1770,Z1770⟩,⟨(R u57 Z2945 57),Z7653,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4783 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1114,Z5434,Z1114,Z1114⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6863,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3413⟩,⟨⟨(R u106 Z482 106),Z4891,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1360,(R Z5557 u93 93),Z1360,Z1360⟩,⟨Z2403,(R Z7097 u28 28),Z2403,Z2403⟩,Z3614⟩,⟨⟨Z681,Z5030,Z681,Z681⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5678,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),Z7439,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3881⟩,⟨⟨(R Z887 u20 20),(R Z5312 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 Z1821 52),(R Z5846 u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z3030 57),(R Z7735 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4503,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,Z5354,Z943,Z943⟩,⟨(R Z1867 u116 116),Z6753,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3231,Z7784,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z309 7),(R Z4813 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1191,Z5478,Z1191,Z1191⟩,⟨(R u108 Z2219 108),Z6900,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3475⟩,⟨⟨(R Z543 u67 67),(R Z4951 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1423,(R Z5584 u93 93),Z1423,Z1423⟩,⟨(R u108 Z2486 108),Z7242,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3666⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5196,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1694 65),(R Z5706 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7517,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4665,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),Z5391,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1981 7),Z6795,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3321⟩,⟨⟨(R u1 Z392 1),Z4836,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5498 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2278 108),Z6945,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3528⟩,⟨⟨Z583,(R Z4973 u93 93),Z583,Z583⟩,⟨Z1461,Z5623,Z1461,Z1461⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7322 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3756⟩,⟨⟨(R u79 Z787 79),Z5239,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1744 102),(R Z5806 u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2897 52),(R Z7591 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4748,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5411 u127 127),Z1082,Z1082⟩,⟨Z2055,(R Z6841 u28 28),Z2055,Z2055⟩,Z3372⟩,⟨⟨Z452,Z4876,Z452,Z452⟩,⟨Z1320,(R Z5523 u93 93),Z1320,Z1320⟩,⟨Z2310,Z7016,Z2310,Z2310⟩,Z3578⟩,⟨⟨(R u79 Z638 79),Z4995,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1558,(R Z5642 u127 127),Z1558,Z1558⟩,⟨Z2632,Z7396,Z2632,Z2632⟩,Z3841⟩,⟨⟨(R u65 Z849 65),Z5289,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z5829,Z1790,Z1790⟩,⟨(R u121 Z2955 121),Z7675,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4341⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4787,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),Z5438,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2123 121),Z6869,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3425⟩,⟨⟨(R u106 Z486 106),Z4896,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1365 u28 28),(R Z5561 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2412,(R Z7132 u28 28),Z2412,Z2412⟩,Z3619⟩,⟨⟨Z689,(R Z5035 u127 127),Z689,Z689⟩,⟨Z1642,Z5684,Z1642,Z1642⟩,⟨(R u52 Z2669 52),(R Z7446 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3886⟩,⟨⟨Z897,Z5321,Z897,Z897⟩,⟨(R u52 Z1828 52),Z5854,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z3034 57),(R Z7741 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4611,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,Z5358,Z958,Z958⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6759,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7818,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4820 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),Z5482,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2224 108),Z6916,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3498⟩,⟨⟨Z551,Z4958,Z551,Z551⟩,⟨Z1427,Z5590,Z1427,Z1427⟩,⟨Z2500,(R Z7250 u28 28),Z2500,Z2500⟩,Z3692⟩,⟨⟨Z758,Z5210,Z758,Z758⟩,⟨(R u65 Z1701 65),Z5791,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2833,Z7533,Z2833,Z2833⟩,Z4113⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4687,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5396 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z6808 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326⟩,⟨⟨(R u65 Z415 65),Z4843,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5506,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6972 u28 28),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3547⟩,⟨⟨(R u108 Z591 108),(R (R Z4978 u93 93) u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5627,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7337,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3763⟩,⟨⟨Z796,Z5250,Z796,Z796⟩,⟨(R u106 Z1752 106),Z5814,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2924,Z7598,Z2924,Z2924⟩,Z4279⟩⟩,⟨⟨⟨Z141,Z4771,Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5422 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2073,Z6848,Z2073,Z2073⟩,Z3378⟩,⟨⟨(R u106 Z470 106),Z4881,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1331,(R Z5529 u93 93),Z1331,Z1331⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7043 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3593⟩,⟨⟨Z654,Z5000,Z654,Z654⟩,⟨Z1566,Z5650,Z1566,Z1566⟩,⟨Z2656,Z7416,Z2656,Z2656⟩,Z3860⟩,⟨⟨(R u65 Z856 65),Z5298,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,(R Z5836 u127 127),Z1805,Z1805⟩,⟨(R u121 Z2962 121),Z7700,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨Z268,Z4796,Z268,Z268⟩,⟨(R u7 Z1132 7),Z5445,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6886,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3437⟩,⟨⟨(R Z514 u15 15),(R Z4903 u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1375,(R Z5566 u93 93),Z1375,Z1375⟩,⟨(R Z2423 u15 15),Z7142,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3635⟩,⟨⟨(R Z700 u110 110),Z5040,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1653,Z5688,Z1653,Z1653⟩,⟨(R u52 Z2677 52),Z7458,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3999⟩,⟨⟨(R u84 Z904 84),(R Z5332 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1837 52),(R Z5861 u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z3058 121),(R Z7749 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4477,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5339 u93 93) u127 127),Z917,Z917⟩,⟨(R u108 Z1849 108),(R Z5872 u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7762 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u102 Z292 102),Z4805,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1143 7),Z5451,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2202,(R Z6891 u28 28),Z2202,Z2202⟩,Z3447⟩,⟨⟨Z522,Z4940,Z522,Z522⟩,⟨Z1389,(R Z5572 u93 93),Z1389,Z1389⟩,⟨Z2454,Z7204,Z2454,Z2454⟩,Z3647⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5046 u127 127),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1658,Z5695,Z1658,Z1658⟩,⟨(R u117 Z2757 117),(R Z7491 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4041⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4639,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1001 84),Z5383,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1957 102),Z6782,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z3304 126),Z7834,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4826,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1226 84),Z5489,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6923,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3506⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4964,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1432,Z5596,Z1432,Z1432⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7275,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3722⟩,⟨⟨Z777,(R Z5223 u93 93),Z777,Z777⟩,⟨(R (R Z1734 u38 38) u42 42),Z5797,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2850,Z7554,Z2850,Z2850⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u53 53),(R Z5402 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),Z6824,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3341⟩,⟨⟨(R u65 Z428 65),Z4868,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5513 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2287 108),Z6987,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3568⟩,⟨⟨(R Z620 u15 15),Z4985,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u126 Z1545 126),Z5633,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7350,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3823⟩,⟨⟨(R u1 Z817 1),Z5277,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1758 106),Z5820,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z7646 u28 28),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩,Z4303⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4779,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5428 u93 93),Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z6856,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3386⟩,⟨⟨Z478,Z4887,Z478,Z478⟩,⟨(R Z1340 u122 122),(R Z5553 u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z7073,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3610⟩,⟨⟨(R Z673 u30 30),Z5026,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1606,Z5674,Z1606,Z1606⟩,⟨(R Z2661 u116 116),Z7431,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3868⟩,⟨⟨Z881,(R Z5306 u127 127),Z881,Z881⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5842 u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u57 Z3021 57),Z7724,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4397 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4493,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),Z5346,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1857,Z6743,Z1857,Z1857⟩,⟨(R (R Z3119 u116 116) u122 122),Z7773,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z303 7),Z4810,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1149 7),Z5474,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2213 u44 44),Z6895,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3470⟩,⟨⟨(R u79 Z532 79),Z4947,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1393,(R Z5578 u93 93),Z1393,Z1393⟩,⟨(R u46 Z2469 46),Z7220,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3661⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5054,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u1 Z1672 1),Z5700,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7503,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),Z5388,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6788,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3318⟩,⟨⟨(R u7 Z344 7),Z4832,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z5494,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2275 108),Z6935,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3522⟩,⟨⟨(R u108 Z579 108),(R Z4970 u93 93),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u84 Z1438 84),Z5619,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2547 121),Z7298,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3752⟩,⟨⟨(R Z781 u15 15),(R Z5230 u93 93),(R Z781 u15 15),(R Z781 u15 15)⟩,⟨(R u102 Z1739 102),Z5802,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2884 52),(R Z7588 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4744,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z5407 u127 127),Z1076,Z1076⟩,⟨(R Z2052 u38 38),Z6834,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3355⟩,⟨⟨Z440,Z4873,Z440,Z440⟩,⟨Z1316,(R Z5518 u93 93),Z1316,Z1316⟩,⟨(R u46 Z2296 46),Z7004,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3574⟩,⟨⟨(R u79 Z626 79),(R Z4990 u127 127),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1554,Z5638,Z1554,Z1554⟩,⟨(R u52 Z2620 52),Z7364,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3833⟩,⟨⟨(R u65 Z843 65),Z5283,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z5825,Z1773,Z1773⟩,⟨(R u57 Z2946 57),Z7655,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4319⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4784,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1116,Z5435,Z1116,Z1116⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6864,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3415⟩,⟨⟨Z483,Z4892,Z483,Z483⟩,⟨(R Z1362 u28 28),(R (R Z5558 u93 93) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2404,(R Z7128 u28 28),Z2404,Z2404⟩,Z3615⟩,⟨⟨Z683,Z5031,Z683,Z683⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5679 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2665,Z7443,Z2665,Z2665⟩,Z3882⟩,⟨⟨(R u84 Z891 84),Z5315,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,Z5850,Z1822,Z1822⟩,⟨(R u57 Z3031 57),(R Z7736 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4511 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),Z5355,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1893 u38 38),(R Z6754 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7788,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4814 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1196,Z5479,Z1196,Z1196⟩,⟨(R u108 Z2220 108),Z6905,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3486⟩,⟨⟨Z546,(R Z4952 u93 93),Z546,Z546⟩,⟨Z1424,(R (R Z5585 u93 93) u127 127),Z1424,Z1424⟩,⟨(R u108 Z2497 108),Z7243,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3689⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5200,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1695 65),(R Z5707 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,(R Z7522 u28 28),Z2825,Z2825⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4667,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5392,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6800,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3322⟩,⟨⟨(R u1 Z396 1),(R Z4837 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1253 57),Z5500,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6961 u28 28),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3531⟩,⟨⟨(R u108 Z585 108),(R Z4974 u93 93),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5624 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,Z7332,Z2560,Z2560⟩,Z3758⟩,⟨⟨(R u79 Z788 79),Z5241,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5808,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2912,(R Z7592 u28 28),Z2912,Z2912⟩,Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4749,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z5415,Z1088,Z1088⟩,⟨(R u102 Z2067 102),(R Z6843 u28 28),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3373⟩,⟨⟨Z454,Z4877,Z454,Z454⟩,⟨Z1322,(R Z5525 u93 93),Z1322,Z1322⟩,⟨(R Z2321 u61 61),Z7021,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3579⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4996,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1560,Z5644,Z1560,Z1560⟩,⟨Z2651,(R Z7401 u28 28),Z2651,Z2651⟩,Z3854⟩,⟨⟨(R u65 Z851 65),Z5290,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1793,Z5830,Z1793,Z1793⟩,⟨(R u121 Z2956 121),Z7679,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4792,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),Z5440,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2125 121),Z6875,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3427⟩,⟨⟨Z487,(R Z4897 u127 127),Z487,Z487⟩,⟨(R Z1366 u28 28),(R Z5563 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2413,(R Z7134 u28 28),Z2413,Z2413⟩,Z3620⟩,⟨⟨Z690,Z5036,Z690,Z690⟩,⟨Z1646,Z5685,Z1646,Z1646⟩,⟨(R u52 Z2671 52),(R Z7448 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3975⟩,⟨⟨(R u84 Z901 84),Z5322,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u52 Z1830 52),Z5855,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z3046 121),(R Z7743 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5360,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6768,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R Z3237 u61 61),Z7820,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4821 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u20 20),Z5485,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2225 108),Z6919,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3500⟩,⟨⟨Z557,Z4959,Z557,Z557⟩,⟨(R u84 Z1428 84),Z5591,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2504 u110 110),(R Z7252 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3696⟩,⟨⟨Z770,Z5214,Z770,Z770⟩,⟨(R u65 Z1703 65),Z5793,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2834,Z7534,Z2834,Z2834⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4703,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5397,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6811,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3328⟩,⟨⟨(R u65 Z418 65),Z4844,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5507 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6973,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3550⟩,⟨⟨(R u108 Z592 108),Z4979,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u126 Z1539 126),Z5629,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7338,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3764⟩,⟨⟨Z797,Z5251,Z797,Z797⟩,⟨(R u106 Z1753 106),(R Z5815 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2925 u116 116) u118 118),Z7615,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩,Z4285⟩⟩,⟨⟨⟨Z156,Z4772,Z156,Z156⟩,⟨Z1103,(R Z5423 u93 93),Z1103,Z1103⟩,⟨(R (R Z2081 u72 72) u103 103),Z6849,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3380⟩,⟨⟨Z472,(R Z4882 u127 127),Z472,Z472⟩,⟨(R Z1336 u122 122),(R Z5530 u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7048,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3594⟩,⟨⟨(R u46 Z656 46),(R Z5001 u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1574 u15 15),(R Z5651 u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2657,Z7422,Z2657,Z2657⟩,Z3861⟩,⟨⟨Z859,Z5301,Z859,Z859⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5837 u127 127),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u121 Z2963 121),Z7706,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4797,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1135 7),Z5446,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6887,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3441⟩,⟨⟨(R Z515 u15 15),Z4935,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1377,(R Z5567 u93 93),Z1377,Z1377⟩,⟨Z2428,Z7155,Z2428,Z2428⟩,Z3641⟩,⟨⟨(R Z701 u110 110),(R Z5041 u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1654,Z5690,Z1654,Z1654⟩,⟨(R u52 Z2678 52),Z7461,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z4001⟩,⟨⟨(R u84 Z905 84),(R Z5333 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1840 u44 44),(R Z5862 u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z3059 121),(R Z7751 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29224 ok29224)
